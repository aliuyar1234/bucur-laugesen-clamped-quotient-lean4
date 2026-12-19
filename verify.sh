#!/usr/bin/env bash
set -euo pipefail

# Limit parallel module imports during replay on machines with little RAM.
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lake build
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Check.olean Check.lean
lake env leanchecker -v Dipole Check

# Use the portable proof format for checkers built with different .olean headers.
proof=.lake/build/Check.ndjson
trap 'rm -f "$proof"' EXIT
lake env leanexport Check -- Check.result Dipole.Newton.disproof Dipole.Newton.counterexample > "$proof"
lake env lean4lean --import "$proof"
lake env leanchecker-paranoid --from-export "$proof"
lake env nanoda_bin nanoda.json < "$proof"
