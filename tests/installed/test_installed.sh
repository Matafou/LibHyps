#!/bin/bash
# Check that the *installed* LibHyps (e.g. by "opam install" or
# "make install") can be loaded with the expected logical names.
#
# The test file is compiled in a fresh temporary directory, with no
# _CoqProject and no -R/-Q option, so that only the installed library
# (user-contrib, or ROCQPATH) is visible.

set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

cp "$HERE/RequireInstalled.v" "$TMP/"
cd "$TMP"

echo "Testing installed LibHyps with $(rocq --version | head -n 1)"
rocq c RequireInstalled.v
echo "Installed LibHyps: OK"
