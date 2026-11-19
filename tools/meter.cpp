// Observational meter: runs input 0 of a transaction (a Tapleaf 0xC2 script-path spend) through the pinned node's
// interpreter and reports what Core computes (weight, varops budget, varops used, result) plus stack peaks, which
// Core does not expose. `build_meter.py` compiles this file together with a copy of the node's interpreter.cpp
// that has two observational hooks added; execution itself is unchanged.
//
//   meter '{"transaction_hex": "...", "spent_output": {"value": 5000000000, "script_pub_key": "5120..."}}'
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

struct Measurements {
    uint64_t sha256_calls = 0, peak_entries = 0, peak_payload = 0, peak_element = 0;
} measurements;

#include "interpreter-instrumented.cpp"

#include <consensus/validation.h>
#include <core_io.h>
#include <policy/policy.h>
#include <script/reusable_macros.h>
#include <univalue.h>
#include <util/strencodings.h>

int main(int argc, char** argv)
{
    UniValue request;
    if (argc != 2 || !request.read(argv[1])) {
        std::cerr << "usage: meter '{\"transaction_hex\": ..., \"spent_output\": {\"value\": ..., \"script_pub_key\": ...}}'\n";
        return 2;
    }
    CMutableTransaction mtx;
    if (!DecodeHexTx(mtx, request["transaction_hex"].get_str())) return 2;
    const CTransaction tx{mtx};
    const auto spk = ParseHex(request["spent_output"]["script_pub_key"].get_str());
    std::vector<CTxOut> spent{CTxOut{request["spent_output"]["value"].getInt<int64_t>(), CScript(spk.begin(), spk.end())}};

    // Script-path spend: witness = items..., script, control block (no annex).
    const auto& witness = tx.vin.at(0).scriptWitness.stack;
    const auto& raw_script = witness.at(witness.size() - 2);
    const auto& control = witness.back();
    const CScript script(raw_script.begin(), raw_script.end());
    ValtypeStack stack(std::vector<valtype>(witness.begin(), witness.end() - 2));
    measurements.peak_entries = stack.size();
    measurements.peak_payload = stack.GetTotalSize();
    measurements.peak_element = stack.GetMaxElementSize();

    const uint64_t weight = GetTransactionWeight(tx);
    const uint64_t budget = GetTransactionVaropsBudget(tx, spent);
    const CAmount amount = spent[0].nValue;
    PrecomputedTransactionData txdata;
    txdata.Init(tx, std::move(spent));
    TransactionSignatureChecker checker(&tx, 0, amount, txdata, MissingDataBehavior::FAIL);
    ScriptExecutionData execution;
    execution.m_annex_present = false;
    execution.m_annex_init = true;
    execution.m_tapleaf_hash = ComputeTapleafHash(TAPROOT_LEAF_0XC2, raw_script);
    execution.m_tapleaf_hash_init = true;
    execution.m_control_block = control;
    execution.m_control_block_init = true;
    execution.m_taptree_root = ComputeTaprootMerkleRoot(control, execution.m_tapleaf_hash);
    execution.m_taptree_root_init = true;

    reusable_macros::Program program{script};
    const bool well_formed = reusable_macros::Decode(program) == reusable_macros::DecodeResult::WELL_FORMED;

    varops::Budget meter(budget);
    ScriptError error = SCRIPT_ERR_UNKNOWN_ERROR;
    bool immediate = false;
    const bool evaluated = EvalTapleaf0xC2(stack, script, STANDARD_SCRIPT_VERIFY_FLAGS | SCRIPT_VERIFY_TAPLEAF_0XC2,
                                           checker, execution, meter, &error, &immediate);
    const bool ok = evaluated && !immediate && CheckTapleaf0xC2ScriptResult(stack, meter, &error);

    UniValue result(UniValue::VOBJ);
    result.pushKV("ok", ok);
    result.pushKV("error", ok ? UniValue{} : UniValue{ScriptErrorString(error)});
    result.pushKV("transaction_weight", weight);
    result.pushKV("varops_budget", budget);
    result.pushKV("varops", budget - meter.Remaining());
    result.pushKV("script_bytes", script.size());
    result.pushKV("unrolled_bytes", well_formed ? program.main_totals.length : 0);
    result.pushKV("macro_references", well_formed ? program.main_totals.references : 0);
    result.pushKV("sha256_calls", measurements.sha256_calls);
    result.pushKV("peak_stack_entries", measurements.peak_entries);
    result.pushKV("peak_stack_bytes", measurements.peak_payload);
    result.pushKV("peak_element_bytes", measurements.peak_element);
    std::cout << result.write(1) << "\n";
    return ok ? 0 : 1;
}
