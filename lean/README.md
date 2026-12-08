# Dobbertin axis multiplicity — Lean 4 formalization

This directory contains the formal development accompanying Skander Jeddi's preprint [Kaleyski's axis multiplicity conjecture for the Dobbertin APN family](../papers/dobbertin-axis.pdf).

## Verified snapshot

The Lean sources, audit files and Lake configuration are copied byte-for-byte from original snapshot `f5c51367db5a515a5843a675c7eee6b6223ac27b` (5 December 2026). Its original CI run 429 (run ID 47544274803) completed successfully, reporting 3,084 build jobs and an audit of 758 declarations. The public copy is separate from the original private research repository and does not include its history, experiments or unpublished notes.

The exact main theorem is [`ApnRigidity.dobbertinAxisMultiplicity_of_externalWalsh`](ApnRigidity/AxisTheorem.lean). It gives both axis multiplicities as cardinalities of actual unordered graph triples. The APN property, signed Walsh formulas and specified field/character data remain explicit hypotheses. The moment evaluations, auxiliary character constructions and triple-count arguments are internal theorems.

## Reproduce

Install [Elan](https://github.com/leanprover/elan), Git and Python 3, then:

```sh
git clone https://github.com/uberfap/apn-rigidity-public.git
cd apn-rigidity-public/lean
lean --version
lake update
lake exe cache get
lake build
set -o pipefail
lake env lean Audit.lean | tee audit.log
python3 ci/check_axioms.py audit.log
```

Lean and Mathlib are pinned to v4.24.0. The original snapshot did not track a Lake dependency manifest; `lake update` generates one from the pinned Mathlib version. The original source verification is confirmed; a fresh public build is a separate check.

To inspect the theorem directly, use a temporary file containing:

```lean
import ApnRigidity.AxisTheorem

#check ApnRigidity.dobbertinAxisMultiplicity_of_externalWalsh
#print axioms ApnRigidity.dobbertinAxisMultiplicity_of_externalWalsh
```

Run it with `lake env lean <file>`. The original audit permitted only `propext`, `Classical.choice` and `Quot.sound`. This does not certify external hypotheses as internal theorems.

## Scope

This formalization concerns the even-dimensional Dobbertin family and does not resolve the unrestricted APN rigidity conjecture. The preprint discloses substantial AI assistance and has not been peer reviewed. No additional reuse license has been assigned by this publication.
