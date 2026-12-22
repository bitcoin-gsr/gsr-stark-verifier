#!/usr/bin/env python3
"""Write zisk/fixtures/circuit.json: what the verifier needs of a proving key's last stage.

    python3 zisk/tools/extract.py <provingKey>/zisk/vadcop_final_compressed

The stage's starkinfo and verifierinfo hold far more; this keeps its geometry, the map from openings to committed
columns, and the constraint evaluation as straight-line code. The constant tree's root is its verification key.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def source(s: dict) -> list:
    """An operand of the constraint code: ["eval", i], ["tmp", i], ["challenge", i], ["public", i], ["number", n]."""
    kind = s["type"]
    if kind == "number":
        return ["number", int(s["value"])]
    return [kind, s["id"]]


def extract(stage: Path) -> dict:
    base = str(stage / stage.name)
    info, code, key = (json.loads(Path(base + ext).read_text())
                       for ext in (".starkinfo.json", ".verifierinfo.json", ".verkey.json"))
    struct = info["starkStruct"]
    assert struct.get("lowDegreeTest", "FRI") == "FRI" and struct["finalPolCoefs"] and struct["hashCommits"]
    assert info["hashFamily"] == "sha256" and struct["merkleTreeArity"] == 2 and not info["multiproof"]
    assert not (info["airValuesMap"] or info["airgroupValuesMap"] or info["proofValuesMap"])  # the transcript would absorb them
    assert info["nStages"] == 2 and not info["customCommits"] and [b["name"] for b in info["boundaries"]] == ["everyRow"]
    # An opening: the tree (0 constants, then the stages), the column and the width of what it opens, and at which point.
    evals = []
    for ev in info["evMap"]:
        if ev["type"] == "const":
            tree, col, dim = 0, ev["id"], 1
        else:
            pol = info["cmPolsMap"][ev["id"]]
            tree, col, dim = pol["stage"], pol["stagePos"], pol["dim"]
        evals.append([tree, col, dim, ev["openingPos"]])
    assert len(set(map(tuple, evals))) == len(evals)  # the script batches a column once per opening point
    pieces = [pol for pol in info["cmPolsMap"] if pol["stage"] == 3]
    quotient = [evals.index([3, pol["stagePos"], pol["dim"], info["openingPoints"].index(0)]) for pol in pieces]
    assert len(quotient) == info["qDeg"]
    # The code ends by dividing by the zerofier; the verifier multiplies the quotient by it instead.
    *steps, last = code["qVerifier"]["code"]
    assert last["op"] == "mul" and last["src"][0] == steps[-1]["dest"] and last["src"][1]["type"] == "Zi"
    return {
        "verkey": key,
        "n_bits": struct["nBits"], "domains": struct["logDomainSizes"], "last_level": struct["lastLevelVerification"],
        "queries": struct["numQueries"], "pow_bits": struct["grindingBitsQueries"],
        "widths": [info["mapSectionsN"][k] for k in ("const", "cm1", "cm2", "cm3")],
        "publics": info["nPublics"], "opening_points": info["openingPoints"], "evals": evals, "quotient": quotient,
        "constraints": [[s["op"], s["dest"]["id"], *map(source, s["src"])] for s in steps],
    }


if __name__ == "__main__":
    circuit = extract(Path(sys.argv[1]))
    lines = [f' {json.dumps(k)}: {json.dumps(v, separators=(",", ":"))}' for k, v in circuit.items()]
    (ROOT / "fixtures/circuit.json").write_text("{\n" + ",\n".join(lines) + "\n}\n")
