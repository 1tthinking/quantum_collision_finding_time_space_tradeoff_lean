#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -x .lake/toolchain/bin/lake ]; then
  export PATH="$PWD/.lake/toolchain/bin:$PATH"
  export LAKE_CACHE_DIR="$PWD/.lake/artifacts"
fi
lake build
lake env lean VerifyCubeRoot.lean
