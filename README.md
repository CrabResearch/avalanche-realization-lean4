# Universal Realization of Avalanche Complexes on Directed Trees

A finite tree can realize a prescribed sequence of firing sets. The Lean proofs
construct the tree, remove auxiliary vertices by simplicial collapses, and show
that the retractions respect the filtration.

[Read the paper](https://doi.org/10.5281/zenodo.22670007)

## The topological example

Example 4.2 uses ten triangles. The signed edge computation gives a cyclic
group of order two. The file [Integral homology in degree one](Proofs/AvalancheRealization/AV_B2_SimplicialSingularHomologyIso.lean)
identifies simplicial and singular homology for the realizations used here.
The theorem `example_4_2` transports the order-two class through the collapse
and rules out a homotopy equivalence with any finite wedge of spheres.
The [geometric constructions](Proofs/AvalancheRealization/AV_B1_RP2AndWedgeHomotopy.lean)
include the identification with the real projective plane and the sphere models.

## Verification

Use Lean `v4.34.1` and the Mathlib revision pinned in `lake-manifest.json`.
Run these commands from the repository root.

```sh
lake exe cache get
lake build AvalancheRealization.VerifyRoot
lake env lean --trust=0 AvalancheRealization/AxiomAudit.lean
lake env leanchecker --fresh AvalancheRealization.VerifyRoot
```

[The audit file](AvalancheRealization/AxiomAudit.lean) lists the declarations to check.
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
The Lean files here use Mathlib and this project's modules. The accompanying
NOTICE records upstream credits for the broader research workspace.
