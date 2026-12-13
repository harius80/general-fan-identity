GENERAL FAN IDENTITY: COMPLETE LEAN 4 FORMALIZATION

MAIN RESULT
FanIdentity.Full.general_fan_identity_from_seed_data proves the full
half-cap plus maximum matching formula for arbitrary real fan data,
every number k >= 2 of panels, and all strictly positive non-apex target
coordinates whose sum is the panel size n. In the code k = m + 2 and
paper coordinates alpha_1,...,alpha_(k+1) are a(0),...,a(m+2).

No matching-existence, path, determinant, normalization, genericity,
or hive-inequality assumption is present in that theorem. Its conclusion
FanFormula includes an actual maximizing perfect matching.

ENTRY POINTS
FanIdentity/Full/FanTheorem.lean:
  general_fan_identity_from_seed_data
    The matching formula using the ORIGINAL seed heights, with the
    recurrence extension constructed from them.
  fan_extension_and_matching_formula
    Existence of the full multidimensional recurrence extension,
    agreement with every seed, and the matching formula together.
  general_fan_identity
    The formula for any solution of all ordered octahedron relations.
  general_fan_identity_positive_apex
    Translation/restriction for a nonnegative apex coordinate.
  general_fan_merged_graph_nonempty
    Existence of a perfect matching on the paper's seam-merged graph.

FanIdentity/Full/MultidimensionalRecurrence.lean:
  tropicalExtension_allOctahedra
  tropicalExtension_unique_full
    Full ordered-quadruple recurrence and uniqueness, not just the
    subset of updates selected by a sweep.

FanIdentity/Full/PathPartition.lean:
  split_partition_eq_targetPathDeterminant
  fan_path_partition
    The exact positive partition identity, including actual graph,
    chamber minors, path/matching bijections, signs and weights.

MODEL AND SCOPE
The legal tiling set is the literal split graph used to define T_p in the
paper. RetainedMerge.lean additionally constructs a perfect matching on
the concrete seam-merged graph G_p. The formula is deterministic for
arbitrary compatible real heights. The function seed is a common
coordinate representation, so shared-edge compatibility is built in;
only its values on the fan are used. Targets with zero non-apex
coordinates are not claimed, exactly as in the paper. The GUE experiments
are separate floating-point checks, not part of the Lean proof.

TOOLCHAIN
Lean 4.26.0 and Mathlib v4.26.0, commit
2df2f0150c275ad53cb3c90f7c98ec15a56a1a67.
lean-toolchain and lake-manifest.json pin the toolchain and dependencies.

REPRODUCTION
Install Lean using elan. From this directory run:
  lake exe cache get
  sh verify.sh
A new machine needs network access to download the pinned dependencies
and toolchain. No private files or older hive formalization are needed.
The package contains source proof terms and reproducible verification
scripts; it omits the large shared Mathlib compilation cache.

verify.sh rebuilds the library, records the principal theorem statements,
and prints the transitive axioms of EVERY public theorem in the imported
FanIdentity development. check_certificate.py checks all source hashes,
report coverage and the allowed axiom set. For an entirely fresh local
proof build, remove only this project's .lake/build directory first.
Do not remove the dependency cache in .lake/packages.

TRUST
The audit permits only propext, Classical.choice and Quot.sound, the
standard Lean axioms used by Mathlib. There are no sorry/admit proof
holes, custom axioms or native_decide shortcuts in the project sources.
The kernel checks the proofs; source hashes and logs record which exact
revision was checked. No numerical simulation is used as a proof.

The complete source integrity record is certificate-manifest.json.
verification-build.txt, verification-axioms.txt and
verification-statements.txt record the checked revision.
