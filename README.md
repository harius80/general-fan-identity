# A matching formula for the multidimensional octahedron recurrence

Paper by Hariharan Narayanan, with the accompanying Lean 4 formalization.

**[Read the paper (PDF)](general-fan-identity.pdf)** · **[Download manuscript sources](general-fan-identity-source.zip)** · **[Download the full bundle](general-fan-identity-readable.zip)** · **[Browse the Lean formalization](lean/)**

The paper proves an explicit matching formula for the multidimensional octahedron recurrence on a simplex, with initial data on a two-dimensional fan of triangular panels. This repository contains the current manuscript, its LaTeX sources, and the accompanying Lean certificate.

## Files

- `general-fan-identity.pdf`: the 32-page paper.
- `general-fan-identity.tex` and `assets/`: the manuscript source and its four required figure assets.
- `general-fan-identity-source.zip`: submission package containing only the LaTeX manuscript and required figures, with no Lean files.
- `general-fan-identity-readable.zip`: complete download bundle containing the current manuscript source and PDF, Lean formalization, and numerical experiments.
- `general-fan-identity-README.txt`: manuscript background and reproduction notes.
- `lean/`: complete formalization sources, toolchain and dependency pins, verification scripts, certificate manifest, and recorded verification logs.
- `general-fan-lean-certificate.zip`: the same Lean package as a standalone download.
- `general-fan-lean-certificate.sha256`: checksum of the certificate archive.
- `SHA256SUMS`: SHA-256 checksums of the files in this repository.

## Compile the manuscript

From the repository root, or after extracting the manuscript source ZIP, run:

```sh
pdflatex -interaction=nonstopmode -halt-on-error general-fan-identity.tex
pdflatex -interaction=nonstopmode -halt-on-error general-fan-identity.tex
```

Standard TeX Live packages suffice. The bibliography is included in the main source. The manuscript links to the public Lean certificate, so no Lean files are required to compile it.

## Verify the formalization

Install [Lean using elan](https://github.com/leanprover/elan), then run:

```sh
cd lean
lake exe cache get
sh verify.sh
```

The project pins Lean **4.26.0** and Mathlib **v4.26.0**, with Mathlib commit `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67` and transitive dependencies recorded in `lake-manifest.json`. A first build requires network access to obtain the toolchain, dependencies, and compilation cache.

`verify.sh` builds the library, records the principal theorem statements, audits the transitive axioms of every public theorem in the imported development, and runs `check_certificate.py`. The included certificate records **2,094 theorem audits**, with only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Source hashes and the certificate archive were checked before publication.

To check the included certificate and source hashes without rebuilding:

```sh
cd lean
python3 check_certificate.py
```

This integrity check validates the recorded certificate; run the full verification commands above to independently rebuild the proofs.

## Formalization entry points and scope

- [FanTheorem.lean](lean/FanIdentity/Full/FanTheorem.lean): the fan matching formula, recurrence extension, positive-apex translation, and existence of a matching on the seam-merged graph.
- [MultidimensionalRecurrence.lean](lean/FanIdentity/Full/MultidimensionalRecurrence.lean): all ordered octahedron relations and uniqueness.
- [PathPartition.lean](lean/FanIdentity/Full/PathPartition.lean): positive partition identities.
- [TheoremStatements.lean](lean/TheoremStatements.lean) and [AxiomAudit.lean](lean/AxiomAudit.lean): theorem inspection and axiom auditing.

See [the Lean README](lean/README.txt) for the precise formalized statements and coordinate conventions. The main formalized matching formula covers strictly positive non-apex target coordinates. The paper's raw spectral-edge corollary, sampling and density applications, and numerical experiments are outside this certificate's stated target scope.

## Checksums

From the repository root, on macOS:

```sh
shasum -a 256 -c SHA256SUMS
```

On Linux, use `sha256sum -c SHA256SUMS`.
