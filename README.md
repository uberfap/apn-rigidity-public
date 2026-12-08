# APN Rigidity Research

Public academic website of Skander Jeddi, dedicated to almost perfect nonlinear functions and exclude multiplicities.

Website: https://uberfap.github.io/apn-rigidity-public/

## Preprint

**Kaleyski's axis multiplicity conjecture for the Dobbertin APN family** — Skander Jeddi, 5 December 2026.

- PDF: [papers/dobbertin-axis.pdf](papers/dobbertin-axis.pdf)
- [BibTeX](papers/dobbertin-axis.bib)

The manuscript establishes the two unit-axis values for the even-dimensional Dobbertin APN family. Its new mathematical argument was formalized in Lean 4 under explicit external hypotheses. It is a preprint, not a peer-reviewed publication, and discloses substantial AI assistance. The unrestricted APN rigidity conjecture remains open.

## Deployment

This repository is a static website. In **Settings → Pages**, choose **Deploy from a branch**, select `main` and `/ (root)`, and save. No custom domain is configured.

The compiled manuscript is available at `papers/dobbertin-axis.pdf`. Its SHA-256 checksum is:

`9a88909077167512caad328b4712bffd4533881b9f4095dd75dadf8034697440`

Only publication material belongs here. The ongoing research repository and unpublished research notes remain private; the Dobbertin formalization is public in [`lean/`](lean/). No publication license, DOI, or arXiv identifier is asserted.

## Formal verification

- [Lean source and reproduction instructions](lean/README.md)
- [Main theorem](lean/ApnRigidity/AxisTheorem.lean)
- [Axiom audit](lean/Audit.lean)

The 112 selected source and configuration files match the original verified snapshot by Git blob hash. No private research history has been copied.
