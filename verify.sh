#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build ThreeMerges
lake env lean -DwarningAsError=true Audit.lean
