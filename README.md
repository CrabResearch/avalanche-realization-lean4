# avalanche-realization-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization for *Filtered Homotopy Realization of Simplicial Complexes by Sandpile Avalanches* (Concept DOI `10.5281/zenodo.22670007`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only.
- **Verify root**: `AvalancheRealization.VerifyRoot`
- **Audited endpoints** (`AvalancheRealization/AxiomAudit.lean`):
  - `Proofs.AvalancheRealization.AV_ASM.av_thm_filtered`
  - `Proofs.AvalancheRealization.AV_ASM.av_cor_filtration`
  - `Proofs.AvalancheRealization.AV_ASM.av_cor_spheres`
  - `Proofs.AvalancheRealization.AV_ASM.av_ex_torsion`
  - `Proofs.AvalancheRealization.AV_ASM.av_prop_order`
  - `Proofs.AvalancheRealization.AV_ASM.av_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
