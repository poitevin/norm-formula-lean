#!/usr/bin/env bash

set -euo pipefail

project_dir="$(cd "$(dirname "$0")/.." && pwd)"
cd "$project_dir"

sources=(NormFormula NormFormula.lean)
if [[ $# -eq 1 && ${1:-} == --with-miscellanea ]]; then
  sources+=(NormFormulaMiscellanea NormFormulaMiscellanea.lean)
elif [[ $# -gt 0 ]]; then
  echo "Usage: $0 [--with-miscellanea]" >&2
  exit 2
fi

echo "Checking for unfinished proof declarations and custom axioms..."
if rg -n --glob '*.lean' \
    '^[[:space:]]*(sorry|admit|axiom)([[:space:]]|$)|:=[[:space:]]*(sorry|admit)([[:space:]]|$)' \
    "${sources[@]}"; then
  echo "Found an unfinished proof declaration or custom axiom." >&2
  exit 1
elif [[ $? -ne 1 ]]; then
  echo "Could not scan the Lean sources." >&2
  exit 1
fi

echo "Building the paper verification..."
lake build

echo "Auditing kernel dependencies of the public paper claims..."
lake env lean scripts/PaperClaimAxiomAudit.lean

echo "Auditing elementary and whole-paper proof dependencies..."
lake env lean scripts/ElementaryProofAudit.lean

if [[ "${1:-}" == --with-miscellanea ]]; then
  echo "Building and auditing the optional results..."
  lake build NormFormulaMiscellanea
  lake env lean scripts/MiscellaneaAudit.lean
fi

echo "Paper library source totals:"
find NormFormula -name '*.lean' -print0 | xargs -0 wc -l | tail -1

echo "Formalization verification passed."
