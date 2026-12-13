A matching formula for the multidimensional octahedron recurrence on fans

This standalone note develops the result of Appendix C of main.tex.
All definitions and proof ingredients needed from the earlier appendices
are included. The exposition has been rewritten around a complete human
proof, with an initial roadmap, small worked examples, separate proofs of
path ordering and determinant signs, an explicit matching/path bijection,
and a coefficient appendix for the boundary normalization.
The note is independent of main.tex; it inputs only the figure sources listed below.

The introduction and recurrence setup credit Lam--Postnikov, Polypositroids,
Theorem 28.5, for consistency of membrane evolution. The setup explains
the cloud scope of their theorem and why this note retains a direct
determinant construction on the whole simplex for the matching proof.

The introduction explains the common hive geometry of GL_n tensor-product
multiplicities and the randomized Horn problem: integer points count
multiplicities, while appropriately normalized real volumes give the
ordered spectral density for sums of independent Haar-conjugated Hermitian
matrices. It distinguishes the ordinary hive-chain panel count from the
augmented minor-process construction used in the numerical checks.
The introduction also gives the dimension-weighted multiple
Littlewood-Richardson sampling law, exact polynomial-bit-time GT sampling
from Weyl/determinant completion counts. The raw split-graph corollary
for spectral-edge targets is proved beside the unpeeled matching--path
identity. The introduction uses this graph to describe the density of
the sum of the top t eigenvalues of a sum of independent invariant
Hermitian matrices with fixed spectra by finite polytope-volume and
coarea formulas.

Compile from this directory, twice:
  pdflatex -interaction=nonstopmode -halt-on-error general-fan-identity.tex

Required manuscript assets are:
  assets/four-panel-general-kinks.pdf
  assets/small-tetrahedral-example.tex
  assets/determinant-path-cancellation.tex
  assets/determinant-tail-swap.tex
The PDF figure is the original page-10 example, reproduced without alteration.
The TikZ source illustrates the Section 2.5 domain and both legal tilings;
assets/generate-small-tetrahedral-example.py regenerates it using only
the Python standard library.
The determinant TikZ sources illustrate path cancellation and tail swapping.
The Lean certificate is linked from the paper at
  https://github.com/harius80/general-fan-identity
and is not required to compile the manuscript.
Standard TeX Live packages suffice; no bibliography program is needed.

Submission package: general-fan-identity-source.zip contains only the main
TeX source and the four required figure assets, with no Lean files.
The general-fan-identity-readable.zip bundle includes the current manuscript
source and PDF together with the formalization and experiments.

Scope: k is the number of panels, so the containing simplex has dimension
k+1. Speyer's matching theorem treats the ordinary three-dimensional
recurrence. This note imposes the octahedron relation simultaneously for
every ordered quadruple of coordinate directions: k=2 is the ordinary
tetrahedral case, while k>2 is the multidimensional system on the specified
2D initial fan. The theorem covers strictly positive non-apex coordinates, with a
translation corollary for a positive apex coordinate. A separate raw
unpeeled split-graph corollary covers the spectral edge, where all
intermediate non-apex coordinates vanish and the endpoint coordinates
are positive. Other zero-coordinate cases are not claimed.

Fresh GUE-based numerical tests and all their local code dependencies are
in experiments/general-fan-gue/. From that directory, run:
  python3 gue_general_fan_checks.py
See its README.txt and requirements.txt for details. The recorded run
tested 1,548 target cases for k=4,5,6, each at two auxiliary gaps. All
checks passed. The tests compare recurrence and matching on identical
input arrays; they do not assert a pathwise matrix-sum identity.

The existing main.tex, its appendices, and its figure assets are unchanged.

The complete Lean 4 formalization is in general-fan-lean/ (Dropbox copy)
or lean/ (standalone download). The separate general-fan-lean-certificate.zip
contains its source, toolchain/dependency pins, checksums and verification logs.
See its README.txt. The full fan theorem, all ordered recurrence relations,
seed extension and uniqueness, positive-apex translation, and seam-merged
graph matching existence have been checked. The numerical data remain
separate floating-point experiments.

The sampling and density applications are explanatory mathematical
consequences; they are not additional formal statements claimed for
the unchanged Lean certificate.
