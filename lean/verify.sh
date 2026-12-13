#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build > verification-build.txt 2>&1
lake env lean TheoremStatements.lean > verification-statements.txt 2>&1
lake env lean AxiomAudit.lean > verification-axioms.txt 2>&1
python3 check_certificate.py
