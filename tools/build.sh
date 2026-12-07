#!/usr/bin/env bash
# Build everything the runner needs into build/:
#   build/node/bin/{bitcoind,bitcoin-cli,bitcoin-util}  the pinned GSR node
#   build/node/bin/meter                                 stack-peak meter (tools/build_meter.py)
#   build/tools/bin/gsr                                  gsr-tooling CLI (build, schedule, check, compress, unroll)
#
#   GSR_NODE_REPO     where to clone the node from     (default https://github.com/bitcoin-gsr/bitcoin)
#   GSR_TOOLING_REPO  where to fetch gsr-tooling from  (default https://github.com/bitcoin-gsr/gsr-tooling)
#   GSR_BUILD_JOBS    parallel build jobs              (default 8)
set -euo pipefail
cd "$(dirname "$0")/.."

NODE_COMMIT=de567461d03650535519a2e317a8384650b2ef2a     # bitcoin-gsr/bitcoin, branch gsr
TOOLING_COMMIT=3270914a4f306df5f275cb5aaf9cd3c6559a644d  # bitcoin-gsr/gsr-tooling
NODE_REPO=${GSR_NODE_REPO:-https://github.com/bitcoin-gsr/bitcoin}
TOOLING_REPO=${GSR_TOOLING_REPO:-https://github.com/bitcoin-gsr/gsr-tooling}
SRC=build/node-src
OUT=build/node

[[ -d $SRC/.git ]] || git clone --no-checkout "$NODE_REPO" "$SRC"
git -C "$SRC" cat-file -e "$NODE_COMMIT^{commit}" 2>/dev/null || git -C "$SRC" fetch origin "$NODE_COMMIT"
git -C "$SRC" -c advice.detachedHead=false checkout --quiet "$NODE_COMMIT"

cmake -S "$SRC" -B "$OUT" -DCMAKE_BUILD_TYPE=Release -DBUILD_GUI=OFF -DBUILD_TESTS=OFF -DBUILD_BENCH=OFF \
  -DBUILD_FUZZ_BINARY=OFF -DENABLE_WALLET=OFF -DWITH_ZMQ=OFF -DENABLE_IPC=OFF -DBUILD_UTIL=ON -DBUILD_CLI=ON
cmake --build "$OUT" --target bitcoind bitcoin-cli bitcoin-util --parallel "${GSR_BUILD_JOBS:-8}"
python3 tools/build_meter.py

cargo install --locked --git "$TOOLING_REPO" --rev "$TOOLING_COMMIT" --root build/tools gsr
