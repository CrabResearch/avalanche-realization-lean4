import Proofs.AvalancheRealization.AV_ASM_FiltrationsTorsionAndMain

/-!
# Homotopy types of the avalanche examples

We identify the six-vertex realization with real lines in three-space and
the realizations of the finite wedge complexes with quotients of disjoint sums
of Euclidean unit spheres. A local additive cocycle modulo two lifts integrally
on every such wedge, while the parity cocycle on the projective plane does
not. This lifting property passes to homotopy retracts with compact domain.

The separation uses the signed-chain computation to obstruct an integral
edge lift. The integral group calculations in `av_main_topological` use
signed simplicial chains. Separately, `singularEquiv` and `singularTorsionEquiv`
transport Mathlib's singular homology and its torsion under a homotopy
equivalence. We do not identify the two chain theories.
-/

noncomputable section

open Finset Filter
open scoped Classical Topology ContinuousMap
namespace Proofs.AvalancheRealization.AV_B1

open AV_A1 AV_ASM

universe u

section Geometry
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {L K : Faces V} {q : V → V}

/-- The relative straight-line deformation with its codomain restricted to the space. -/
def collapseEquiv (h : StrongDeformation L K q) :
    ContinuousMap.HomotopyEquiv (realization L) (realization K) where
  toFun := ⟨fun x => ⟨push q x.val, h.retract x.property⟩,
    (h.continuous_q.comp continuous_subtype_val).subtype_mk _⟩
  invFun := ⟨fun x => ⟨x.val, h.included x.property⟩, continuous_subtype_val.subtype_mk _⟩
  left_inv := by
    apply ContinuousMap.Homotopic.symm
    refine ⟨⟨⟨fun z => ⟨deform q z.1 z.2.val, h.stays z.1 z.2.property⟩, ?_⟩,
      fun x => Subtype.ext (h.start x.val), fun x => Subtype.ext (h.finish x.val)⟩⟩
    exact (h.continuous_H.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  right_inv := by
    apply (show ∀ {a b : C(realization K, realization K)}, a = b → a.Homotopic b from
      fun {a b} h => h ▸ ContinuousMap.Homotopic.refl a)
    ext x : 1
    exact Subtype.ext ((h.finish x.val).symm.trans (h.relative 1 x.val x.property))

/-- Removing unused ambient coordinates is a homeomorphism, even for an empty space. -/
def uncopy (f : V → W) (hf : Function.Injective f) (K : Faces V) :
    realization (copyFaces f K) ≃ₜ realization K where
  toFun x := ⟨fun i => x.val (f i), by
    obtain ⟨σ, hσ, he⟩ := x.property.2.2
    obtain ⟨τ, hτ, rfl⟩ := mem_copyFaces.mp hσ
    refine ⟨fun i => x.property.1 _, ?_, τ, hτ, fun i hi => he _ ?_⟩
    · rw [← sum_image hf.injOn]
      exact (sum_subset (subset_univ _) fun i _ hi =>
        he i (fun h => hi (image_mono f (subset_univ _) h))).trans x.property.2.1
    · simpa [hf.eq_iff] using hi⟩
  invFun x := ⟨fun j => ∑ i, if f i = j then x.val i else 0, by
    obtain ⟨τ, hτ, hs⟩ := x.property.2.2
    refine ⟨fun j => sum_nonneg fun i _ => ite_nonneg (x.property.1 i) le_rfl, ?_,
      τ.image f, mem_copyFaces.mpr ⟨τ, hτ, rfl⟩, ?_⟩
    · rw [sum_comm]
      simpa using x.property.2.1
    · intro j hj
      apply sum_eq_zero
      intro i _
      split
      · rename_i h
        exact hs i (fun hi => hj (mem_image.mpr ⟨i, hi, h⟩))
      · rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    change (∑ i, if f i = j then x.val (f i) else 0) = x.val j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      simp [hf.eq_iff]
    · obtain ⟨σ, hσ, he⟩ := x.property.2.2
      obtain ⟨τ, _, rfl⟩ := mem_copyFaces.mp hσ
      rw [he j (fun h => hj (by obtain ⟨i, _, hi⟩ := mem_image.mp h; exact ⟨i, hi⟩))]
      exact sum_eq_zero fun i _ => ite_eq_right (fun h => hj ⟨i, h⟩)
  right_inv x := by
    apply Subtype.ext
    funext i
    change (∑ j, if f j = f i then x.val j else 0) = x.val i
    simp [hf.eq_iff]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (f i)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    apply continuous_finsetSum
    intro i _
    by_cases h : f i = j
    · simp only [ite_eq_left h]
      exact (continuous_apply i).comp continuous_subtype_val
    · simp only [ite_eq_right h]
      exact continuous_const

def prefixEquiv {U : Finset W} {A : Faces W} {r : W → W} {f : V → W}
    (hf : Function.Injective f) (h : PrefixResult A (copyFaces f K) U r) :
    realization A ≃ₕ realization K :=
  (collapseEquiv h.deformation).trans (uncopy f hf K).toHomotopyEquiv

/-- Use the same ambient vertex instances for every ordered family. -/
abbrev FullSpace {m : ℕ} (F : Fin m → Finset V) :=
  ↥(realization ((tree F).avalanche (initial F)))

theorem realizes_equiv {m : ℕ} {F : Fin m → Finset V} (h : Realizes K F) :
    Nonempty (FullSpace F ≃ₕ realization K) := by
  obtain ⟨_, hp⟩ := h.relative
  exact ⟨prefixEquiv h.embedding hp⟩

theorem filtered_equiv {m : ℕ} {F : Fin m → Finset V} (h : OrderedRealization F)
    (r : ℕ) (hr : r < m) :
    Nonempty (realization ((tree F).avalanchePrefix (initial F) r) ≃ₕ
      realization (generated F r)) := by
  obtain ⟨_, _, _, hp⟩ := h.filtered
  have e := hp r hr
  rw [h.identification] at e
  exact ⟨prefixEquiv (base_injective F) e⟩

end Geometry

/-! ## A lifting invariant on topological spaces -/

section Local
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {G : Type*} [AddCommGroup G]

/-- Additivity on sufficiently small triples. Values far from the diagonal
play no role. Neither the weights nor the vertex potentials need be continuous. -/
def LocalCocycle (c : X → X → G) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, c a b + c b d = c a d

theorem LocalCocycle.pull {c : Y → Y → G} (hc : LocalCocycle c)
    {f : X → Y} (hf : Continuous f) : LocalCocycle (fun a b => c (f a) (f b)) := by
  intro x
  obtain ⟨U, ho, hx, h⟩ := hc (f x)
  exact ⟨f ⁻¹' U, ho.preimage hf, hx, fun a ha b hb d hd => h _ ha _ hb _ hd⟩

theorem LocalCocycle.adjust {c : X → X → G} (hc : LocalCocycle c) (p : X → G) :
    LocalCocycle (fun a b => c a b + (p b - p a)) := by
  intro x
  obtain ⟨U, ho, hx, h⟩ := hc x
  refine ⟨U, ho, hx, ?_⟩
  intro a ha b hb d hd
  dsimp only
  rw [← h a ha b hb d hd]
  abel

/-- Every local mod-two cocycle has an integral lift near each point. -/
def Lifts (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ c : X → X → ZMod 2, LocalCocycle c →
    ∃ d : X → X → ℤ, LocalCocycle d ∧ ∀ x, ∀ᶠ y in 𝓝 x, (d x y : ZMod 2) = c x y

private theorem interval_induction {P : unitInterval → Prop} (h0 : P 0)
    (h : ∀ s, ∀ᶠ t in 𝓝 s, P s ↔ P t) : P 1 := by
  have hc : IsClopen {s | P s} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      exact fun s hs => (h s).mono fun _ e => mt e.mpr hs
    · rw [isOpen_iff_mem_nhds]
      exact fun s hs => (h s).mono fun _ e => e.mp hs
  have h1 : (1 : unitInterval) ∈ {s | P s} := by
    rw [hc.eq_univ ⟨0, h0⟩]
    trivial
  exact h1

/-- A homotopy changes a local weight by the difference of endpoint potentials.
Compactness gives a common time neighborhood, via the tube lemma. -/
theorem homotopy_potential [CompactSpace X] {c : Y → Y → G} (hc : LocalCocycle c)
    {H : unitInterval × X → Y} (hH : Continuous H) :
    ∃ p : X → G, ∀ x, ∀ᶠ y in 𝓝 x,
      c (H (1,x)) (H (1,y)) = c (H (0,x)) (H (0,y)) + (p y - p x) := by
  let w (s : unitInterval) (x y : X) := c (H (s,x)) (H (s,y))
  let P (s : unitInterval) := ∃ p : X → G, ∀ x, ∀ᶠ y in 𝓝 x,
    w s x y = w 0 x y + (p y - p x)
  apply interval_induction (P := P) ⟨fun _ => 0, fun x => by simp⟩
  intro s
  let good : Set (unitInterval × X) := {z | ∀ᶠ y in 𝓝 z.2,
    w z.1 z.2 y = w s z.2 y + (c (H (s,y)) (H (z.1,y)) - c (H (s,z.2)) (H z))}
  have sub : ({s} : Set unitInterval) ×ˢ (Set.univ : Set X) ⊆ interior good := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain rfl : t = s := ht
    obtain ⟨U, ho, hx, ha⟩ := hc (H (t,x))
    have hfix : Continuous (fun z : unitInterval × X => H (t,z.2)) :=
      hH.comp (continuous_const.prodMk continuous_snd)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(ho.preimage hH).mem_nhds hx, (ho.preimage hfix).mem_nhds hx]
      with ⟨r,a⟩ hr ht
    change H (r,a) ∈ U at hr
    change H (t,a) ∈ U at ht
    change ∀ᶠ b in 𝓝 a, _
    have hslice (u : unitInterval) : Continuous (fun b : X => H (u,b)) :=
      hH.comp (continuous_const.prodMk continuous_id)
    filter_upwards [(ho.preimage (hslice t)).mem_nhds ht,
      (ho.preimage (hslice r)).mem_nhds hr] with b hb hd
    change H (t,b) ∈ U at hb
    change H (r,b) ∈ U at hd
    dsimp [w]
    have e := (ha _ ht _ hr _ hd).trans (ha _ ht _ hb _ hd).symm
    exact (eq_sub_of_add_eq' e).trans (by abel)
  obtain ⟨T, _, hT, _, hs, hu, ht⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ isOpen_interior sub
  filter_upwards [hT.mem_nhds (hs (Set.mem_singleton s))] with t htt
  let v (x : X) := c (H (s,x)) (H (t,x))
  have hv (x : X) : ∀ᶠ y in 𝓝 x, w t x y = w s x y + (v y - v x) := by
    exact show (t,x) ∈ good from interior_subset (ht ⟨htt, hu (Set.mem_univ x)⟩)
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨fun x => p x + v x, fun x => ?_⟩
    filter_upwards [hv x, hp x] with y hy he
    rw [hy, he]
    abel
  · rintro ⟨p,hp⟩
    refine ⟨fun x => p x - v x, fun x => ?_⟩
    filter_upwards [hv x, hp x] with y hy he
    rw [hy] at he
    rw [eq_sub_of_add_eq he]
    abel

theorem Lifts.of_dominated [CompactSpace X] (h : Lifts Y) (f : C(X, Y)) (g : C(Y, X))
    (e : (g.comp f).Homotopic (ContinuousMap.id X)) : Lifts X := by
  intro c hc
  obtain ⟨d, hd, he⟩ := h _ (hc.pull g.continuous)
  obtain ⟨H⟩ := e
  obtain ⟨p, hp⟩ := homotopy_potential hc H.continuous
  refine ⟨_, (hd.pull f.continuous).adjust (fun x => (p x).val), fun x => ?_⟩
  filter_upwards [hp x, (f.continuous.tendsto x).eventually (he (f x))] with y hy hy'
  simp only [H.apply_one, H.apply_zero, ContinuousMap.id_apply, ContinuousMap.comp_apply] at hy
  rw [hy, Int.cast_add, Int.cast_sub, hy']
  simp

theorem lifts_iff [CompactSpace X] [CompactSpace Y] (e : X ≃ₕ Y) : Lifts X ↔ Lifts Y :=
  ⟨fun h => h.of_dominated e.invFun e.toFun e.right_inv,
   fun h => h.of_dominated e.toFun e.invFun e.left_inv⟩

end Local

/-! ## Coordinates, closed stars and segments -/

section Stars
variable {V : Type*} [Fintype V] [DecidableEq V] {K : Faces V}

omit [Fintype V] [DecidableEq V] in
private theorem closed_support (σ : Finset V) : IsClosed {x : V → ℝ | Supported x σ} := by
  simp only [Supported, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

omit [DecidableEq V] in
theorem compact_realization (K : Faces V) : IsCompact (realization K) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => 1))
  · have hs : IsClosed {x : V → ℝ | ∃ σ ∈ K, Supported x σ} := by
      rw [show {x : V → ℝ | ∃ σ ∈ K, Supported x σ} =
        ⋃ σ ∈ (K : Set (Finset V)), {x | Supported x σ} by ext; simp]
      exact K.finite_toSet.isClosed_biUnion (fun σ _ => closed_support σ)
    exact (isClosed_Ici (a := (0 : V → ℝ))).inter
      ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const).inter hs)
  · intro x hx
    refine ⟨hx.1, fun i => ?_⟩
    exact (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2.1

def vertex (h : FullSupport K) (i : V) : realization K :=
  ⟨fun j => if j = i then 1 else 0, by
    refine ⟨fun j => ite_nonneg zero_le_one le_rfl, by simp, {i}, h i, ?_⟩
    intro j hj
    simp_all⟩

theorem vertex_on (h : FullSupport K) {i : V} {σ : Finset V} (hi : i ∈ σ) :
    Supported (vertex h i).val σ := by
  intro j hj
  exact ite_eq_right (show j ≠ i from fun e => hj (e.symm ▸ hi))

def closedStar (K : Faces V) (i : V) : Set (realization K) :=
  {x | ∃ σ ∈ K, i ∈ σ ∧ Supported x.val σ}

theorem star_compact (K : Faces V) (i : V) : IsCompact (closedStar K i) := by
  let _ := isCompact_iff_compactSpace.mp (compact_realization K)
  have he : closedStar K i = ⋃ σ ∈ ((K.filter (i ∈ ·)) : Set (Finset V)),
      (Subtype.val : realization K → (V → ℝ)) ⁻¹' {x | Supported x σ} := by
    ext x
    simp [closedStar, and_assoc]
  rw [he]
  exact ((K.filter (i ∈ ·)).finite_toSet.isClosed_biUnion fun σ _ =>
    (closed_support σ).preimage continuous_subtype_val).isCompact

private def mix (t : unitInterval) (x y : V → ℝ) : V → ℝ :=
  fun i => (1 - (t : ℝ)) * x i + (t : ℝ) * y i

omit [Fintype V] [DecidableEq V] in
private theorem mix_on {σ : Finset V} {x y : V → ℝ}
    (hx : Supported x σ) (hy : Supported y σ) (t : unitInterval) :
    Supported (mix t x y) σ := by
  intro j hj
  simp [mix, hx j hj, hy j hj]

omit [DecidableEq V] in
private theorem mix_mem {x y : realization K} {σ : Finset V} (hσ : σ ∈ K)
    (hx : Supported x.val σ) (hy : Supported y.val σ) (t : unitInterval) :
    mix t x.val y.val ∈ realization K := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (x.property.1 i))
    (mul_nonneg t.property.1 (y.property.1 i)), ?_, σ, hσ, mix_on hx hy t⟩
  simp only [mix, sum_add_distrib, ← mul_sum, x.property.2.1, y.property.2.1]
  ring

private def cone (h : FullSupport K) (i : V)
    (z : unitInterval × closedStar K i) : realization K :=
  ⟨mix z.1 (vertex h i).val z.2.val.val, by
    obtain ⟨σ, hσ, hi, hx⟩ := z.2.property
    exact mix_mem (x := vertex h i) (y := z.2.val) hσ (vertex_on h hi) hx z.1⟩

private theorem continuous_cone (h : FullSupport K) (i : V) : Continuous (cone h i) := by
  unfold cone mix
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have ht : Continuous (fun z : unitInterval × closedStar K i => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun z : unitInterval × closedStar K i => z.2.val.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul hx)

/- Select a maximal coordinate. Near a fixed point every selection belongs
to its support, including at ties. -/
omit [DecidableEq V] in
private theorem exists_pick (x : realization K) :
    ∃ i, 0 < x.val i ∧ ∀ j, x.val j ≤ x.val i := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < x.val j := by
    by_contra! he
    have hz := sum_nonpos (s := univ) (fun j _ => he j)
    rw [x.property.2.1] at hz
    norm_num at hz
  obtain ⟨i, _, hi⟩ := univ.exists_max_image x.val ⟨j, mem_univ _⟩
  exact ⟨i, hj.trans_le (hi j (mem_univ _)), fun k => hi k (mem_univ _)⟩

def pick (x : realization K) : V := (exists_pick x).choose

omit [DecidableEq V] in
theorem pick_pos (x : realization K) : 0 < x.val (pick x) := (exists_pick x).choose_spec.1

omit [DecidableEq V] in
theorem pick_mem {x : realization K} {σ : Finset V} (h : Supported x.val σ) : pick x ∈ σ :=
  by_contra fun he => (pick_pos x).ne' (h _ he)

@[simp] theorem pick_vertex (h : FullSupport K) (i : V) : pick (vertex h i) = i :=
  mem_singleton.mp (pick_mem (vertex_on h (mem_singleton_self i)))

private theorem pick_near (x : realization K) {σ : Finset V} (hx : Supported x.val σ) :
    ∀ᶠ y in 𝓝 x, pick y ∈ σ := by
  have he : ∀ᶠ y : realization K in 𝓝 x, ∀ j, j ∉ σ → y.val j < y.val (pick x) := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∈ σ
    · simp [hj]
    · have hc (i : V) : Continuous (fun y : realization K => y.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      have lt : x.val j < x.val (pick x) := by rw [hx _ hj]; exact pick_pos x
      exact ((isOpen_lt (hc j) (hc (pick x))).eventually_mem lt).mono fun _ h _ => h
  exact he.mono fun y hy => by_contra fun h =>
    (hy _ h).not_ge ((exists_pick y).choose_spec.2 (pick x))

/-- Edge weights with the triangle law, including degenerate triangles. -/
def EdgeCocycle {G : Type*} [AddCommGroup G] (K : Faces V) (d : V → V → G) : Prop :=
  ∀ i j k, {i,j,k} ∈ K → d i j + d j k = d i k

variable {G : Type*} [AddCommGroup G]

theorem EdgeCocycle.localize (hK : IsComplex K) {d : V → V → G} (hd : EdgeCocycle K d) :
    LocalCocycle (fun x y : realization K => d (pick x) (pick y)) := by
  intro x
  obtain ⟨σ,hσ,hx⟩ := x.property.2.2
  obtain ⟨U, hu, ho, hm⟩ := mem_nhds_iff.mp (pick_near (x := x) hx)
  refine ⟨U, ho, hm, fun a ha b hb c hc => hd _ _ _ (hK.2 ?_ hσ)⟩
  exact insert_subset_iff.mpr ⟨hu ha,
    insert_subset_iff.mpr ⟨hu hb, singleton_subset_iff.mpr (hu hc)⟩⟩

end Stars

/-! ## Passage between local weights and edge weights -/

section Comparison
variable {V : Type*} [Fintype V] [DecidableEq V] {K : Faces V}
  {G : Type*} [AddCommGroup G] {c : realization K → realization K → G}

/-- Normalize a primitive separately at each star center. -/
private def Primitives (h : FullSupport K) (c : realization K → realization K → G)
    (p : V → realization K → G) : Prop :=
  ∀ i, p i (vertex h i) = 0 ∧ ∀ x ∈ closedStar K i, ∀ᶠ y in 𝓝 x,
    y ∈ closedStar K i → c x y = p i y - p i x

private theorem primitives (h : FullSupport K) (hc : LocalCocycle c) :
    ∃ p, Primitives h c p := by
  suffices ∀ i, ∃ p : realization K → G, p (vertex h i) = 0 ∧
      ∀ x ∈ closedStar K i, ∀ᶠ y in 𝓝 x, y ∈ closedStar K i → c x y = p y - p x by
    choose p hp using this
    exact ⟨p, hp⟩
  intro i
  let _ := isCompact_iff_compactSpace.mp (star_compact K i)
  obtain ⟨r, hr⟩ := homotopy_potential hc (continuous_cone h i)
  let R (x : realization K) : G := if hx : x ∈ closedStar K i then r ⟨x,hx⟩ else 0
  have hR (x : closedStar K i) : R x.val = r x := dite_eq_left x.property
  obtain ⟨_,_,hi,ha⟩ := hc (vertex h i)
  have hz : c (vertex h i) (vertex h i) = 0 := by
    simpa only [add_eq_left] using ha _ hi _ hi _ hi
  have h0 (x : closedStar K i) : cone h i (0,x) = vertex h i := by
    apply Subtype.ext
    funext j
    simp [cone, mix]
  have h1 (x : closedStar K i) : cone h i (1,x) = x.val := by
    apply Subtype.ext
    funext j
    simp [cone, mix]
  refine ⟨fun x => R x - R (vertex h i), sub_self _, ?_⟩
  intro x hx
  apply eventually_nhdsWithin_iff.mp
  apply (eventually_nhds_subtype_iff (closedStar K i) ⟨x,hx⟩ _).mp
  filter_upwards [hr ⟨x,hx⟩] with y hy
  rw [h0, h0, hz, zero_add, h1, h1] at hy
  rw [sub_sub_sub_cancel_right, hR y, show R x = r ⟨x,hx⟩ from hR ⟨x,hx⟩]
  exact hy

omit [DecidableEq V] [AddCommGroup G] in
/-- A function constant near each point of a simplex has equal values at
its endpoints. The segment stays in the chosen simplex throughout. -/
private theorem face_constant {σ : Finset V} (hσ : σ ∈ K)
    {x y : realization K} (hx : Supported x.val σ) (hy : Supported y.val σ)
    (f : realization K → G)
    (hf : ∀ a : realization K, Supported a.val σ →
      ∀ᶠ b in 𝓝 a, Supported b.val σ → f b = f a) : f y = f x := by
  let γ (t : unitInterval) : realization K :=
    ⟨mix t x.val y.val, mix_mem (x := x) (y := y) hσ hx hy t⟩
  have hg : Continuous γ := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have h0 : γ 0 = x := by apply Subtype.ext; funext j; simp [γ, mix]
  have h1 : γ 1 = y := by apply Subtype.ext; funext j; simp [γ, mix]
  rw [← h1, ← h0]
  apply interval_induction (P := fun t => f (γ t) = f (γ 0)) rfl
  intro s
  filter_upwards [(hg.tendsto s).eventually (hf (γ s) (mix_on hx hy s))] with t ht
  rw [ht (mix_on hx hy t)]

private theorem switch_sub {a b d e : G} (h : a - b = d - e) : a - d = b - e := by
  rw [sub_eq_iff_eq_add.mp h]
  abel

private theorem Primitives.transition {h : FullSupport K} {p : V → realization K → G}
    (hp : Primitives h c p) {σ : Finset V} (hσ : σ ∈ K) {i j : V}
    (hi : i ∈ σ) (hj : j ∈ σ) {x : realization K} (hx : Supported x.val σ) :
    p i x = p i (vertex h j) + p j x := by
  have e := face_constant (x := vertex h j) (y := x) hσ (vertex_on h hj) hx
    (fun z => p i z - p j z) (by
      intro a ha
      filter_upwards [(hp i).2 a ⟨σ,hσ,hi,ha⟩, (hp j).2 a ⟨σ,hσ,hj,ha⟩] with b hb hd
      intro hbw
      have he := (hb ⟨σ,hσ,hi,hbw⟩).symm.trans (hd ⟨σ,hσ,hj,hbw⟩)
      exact switch_sub he)
  rw [(hp j).1, sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

private theorem Primitives.edges {h : FullSupport K} {p : V → realization K → G}
    (hp : Primitives h c p) : EdgeCocycle K (fun i j => p i (vertex h j)) := by
  intro i j k ht
  exact (hp.transition (x := vertex h k) ht (by simp : i ∈ _) (by simp : j ∈ _)
    (vertex_on h (by simp))).symm

/-- The mod-two lift problem can be solved on edges. -/
def EdgeLifts (K : Faces V) : Prop :=
  ∀ c : V → V → ZMod 2, EdgeCocycle K c →
    ∃ d : V → V → ℤ, EdgeCocycle K d ∧ ∀ i j, {i,j} ∈ K → (d i j : ZMod 2) = c i j

theorem lifts_of_edges (hK : IsComplex K) (h : FullSupport K) (hL : EdgeLifts K) :
    Lifts (realization K) := by
  intro c hc
  obtain ⟨p, hp⟩ := primitives h hc
  obtain ⟨d, hd, he⟩ := hL _ hp.edges
  refine ⟨_, (hd.localize hK).adjust (fun x => (p (pick x) x).val), fun x => ?_⟩
  let i := pick x
  obtain ⟨τ,hτ,hx⟩ := x.property.2.2
  have hi : x ∈ closedStar K i := ⟨τ,hτ,pick_mem hx,hx⟩
  have ho : ∀ᶠ y : realization K in 𝓝 x, 0 < y.val i :=
    (isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)).eventually_mem
      (pick_pos x)
  filter_upwards [ho, (hp i).2 x hi] with y hy hy'
  obtain ⟨σ,hσ,hs⟩ := y.property.2.2
  have hiy : i ∈ σ := by_contra fun hn => hy.ne' (hs i hn)
  have hj : pick y ∈ σ := pick_mem hs
  have he' := he i (pick y) (hK.2
    (insert_subset_iff.mpr ⟨hiy, singleton_subset_iff.mpr hj⟩) hσ)
  change ((d i (pick y) + ((p (pick y) y).val - (p i x).val : ℤ) : ℤ) : ZMod 2) = _
  rw [Int.cast_add, Int.cast_sub, he', hy' ⟨σ,hσ,hiy,hs⟩,
    hp.transition (x := y) hσ hiy hj hs]
  simp [add_sub_assoc]

/-- Conversely a local lift restricts to an integral edge lift. Along the
edge from i to j the original weight is the difference of the potentials
`c i (pick x)`, so the two primitives agree after normalization. -/
theorem edges_of_lifts (hK : IsComplex K) (h : FullSupport K)
    (hL : Lifts (realization K)) : EdgeLifts K := by
  intro d hd
  obtain ⟨c, hc, he⟩ := hL _ (hd.localize hK)
  obtain ⟨p, hp⟩ := primitives h hc
  refine ⟨_, hp.edges, fun i j hij => ?_⟩
  have hdiag : d i i = 0 := by
    simpa only [add_eq_left] using hd i i i (by simpa using h i)
  have e := face_constant (x := vertex h i) (y := vertex h j) hij
    (vertex_on h (by simp)) (vertex_on h (by simp))
    (fun z => (p i z : ZMod 2) - d i (pick z)) (by
      intro a ha
      filter_upwards [he a, (hp i).2 a ⟨_,hij,by simp,ha⟩] with b hb hb'
      intro hs
      have ht := hd i (pick a) (pick b) (hK.2 (insert_subset_iff.mpr
        ⟨by simp, insert_subset_iff.mpr ⟨pick_mem ha, singleton_subset_iff.mpr (pick_mem hs)⟩⟩) hij)
      rw [hb' ⟨_,hij,by simp,hs⟩, Int.cast_sub] at hb
      exact switch_sub (hb.trans (eq_sub_of_add_eq' ht)))
  simpa only [pick_vertex, (hp i).1, Int.cast_zero, hdiag, sub_zero, sub_eq_zero] using e

theorem lifts_iff_edges (hK : IsComplex K) (h : FullSupport K) :
    Lifts (realization K) ↔ EdgeLifts K :=
  ⟨edges_of_lifts hK h, lifts_of_edges hK h⟩

end Comparison

/-! ## The wedge and projective plane give opposite answers -/

section Wedges
variable {V : Type*} [Fintype V]

/-- Choose signed integer representatives once per unoriented pair. -/
private def signed (c : V → V → ZMod 2) (i j : V) : ℤ :=
  if rankVertex i < rankVertex j then (c i j).val
  else if rankVertex j < rankVertex i then -(c j i).val else 0

private theorem signed_skew (c : V → V → ZMod 2) (i j : V) :
    signed c i j = -signed c j i := by
  rcases lt_trichotomy (rankVertex i) (rankVertex j) with h | h | h
  · simp [signed, h, h.not_gt]
  · simp [signed, h]
  · simp [signed, h, h.not_gt]

private theorem signed_cast (c : V → V → ZMod 2) (i j : V)
    (hd : c i i = 0) (hs : c i j = -c j i) : (signed c i j : ZMod 2) = c i j := by
  rcases lt_trichotomy (rankVertex i) (rankVertex j) with h | h | h
  · simp [signed, h]
  · obtain rfl := (Fintype.equivFin V).injective h
    simp [signed, hd]
  · simpa [signed, h, h.not_gt] using hs.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)

/-- Subtracting the basepoint potential makes every edge in a filled
triangle vanish. The remaining edges can be lifted independently. -/
theorem wedge_edge_lifts : EdgeLifts (Wedge.complex d) := by
  intro c hc
  let o : Wedge.Point d := none
  let r (i j : Wedge.Point d) := c o i + c i j - c o j
  let p (i : Wedge.Point d) : ℤ := (c o i).val
  have diag (i) : c i i = 0 := by
    simpa only [add_eq_left] using hc i i i (by simpa using Wedge.fullSupport d i)
  have zero (i j) (h : {o,i,j} ∈ Wedge.complex d) : signed r i j = 0 := by
    have h' : {o,j,i} ∈ Wedge.complex d := by
      rwa [show ({o,j,i} : Finset _) = {o,i,j} by ext; simp [or_comm]]
    have h1 : r i j = 0 := sub_eq_zero.mpr (hc _ _ _ h)
    have h2 : r j i = 0 := sub_eq_zero.mpr (hc _ _ _ h')
    simp [signed, h1, h2]
  have hr : EdgeCocycle (Wedge.complex d) (signed r) := by
    intro i j k ht
    by_cases hij : i = j
    · subst j
      simp [signed]
    by_cases hik : i = k
    · subst k
      rw [signed_skew r i j, neg_add_cancel]
      simp [signed]
    by_cases hjk : j = k
    · subst k
      simp [signed]
    obtain ⟨a,b,e⟩ := Wedge.triangle_star d ht hij hik hjk
    rw [zero i j e, zero j k a, zero i k b, add_zero]
  refine ⟨fun i j => signed r i j + (p j - p i), ?_, ?_⟩
  · intro i j k ht
    dsimp only
    rw [← hr i j k ht]
    abel
  · intro i j hij
    have hs : c i j = -c j i := eq_neg_of_add_eq_zero_left
      ((hc i j i (by
        rw [show ({i,j,i} : Finset _) = {i,j} by ext; simp; tauto]
        exact hij)).trans (diag i))
    have hs' : r i j = -r j i := by unfold r; rw [hs]; abel
    rw [Int.cast_add, Int.cast_sub, signed_cast r i j (by simp [r, diag]) hs']
    simp [r,p]

theorem wedge_lifts : Lifts (realization (Wedge.complex d)) :=
  lifts_of_edges (Wedge.isComplex d) (Wedge.fullSupport d) (wedge_edge_lifts d)

end Wedges

section Plane
open RP RP.V

theorem plane_support : FullSupport B := by
  intro i
  simpa using all_edges i i

theorem parity_cocycle : EdgeCocycle B parity := by
  intro x y z h
  have he := LinearMap.mem_ker.mp (detector_kills (triangle_boundary h))
  rw [D_triangle, map_add, map_sub] at he
  simp only [detector, edgeLift_edge] at he
  exact (sub_eq_zero.mp (show parity x y + parity y z - parity x z = 0 by
    rw [← he]; abel))

/-- An integral lift would give a homomorphism on the computed signed-chain
group taking its element of order two to an odd integer. -/
theorem parity_no_integral_lift (d : V → V → ℤ) (hd : EdgeCocycle B d)
    (he : ∀ i j, {i,j} ∈ B → (d i j : ZMod 2) = parity i j) : False := by
  have diag (i) : d i i = 0 := by
    simpa only [add_eq_left] using hd i i i (by simpa using all_edges i i)
  have skew (i j) : d i j = -d j i := eq_neg_of_add_eq_zero_left
    ((hd i j i (by simpa using all_edges j i)).trans (diag i))
  let ψ := edgeLift d diag skew
  have kill : boundaries ℤ B 1 ≤ LinearMap.ker ψ := by
    apply kills_boundaries
    intro i j k h
    simp only [ψ, edgeLift_edge]
    rw [← hd i j k h]
    abel
  have hz := congrArg (onH ψ kill) order_two
  rw [map_add, map_zero, E, onH_mk, e_formula, map_sub, map_add] at hz
  simp only [ψ, edgeLift_edge] at hz
  have hzero : d v1 v2 + d v2 v6 - d v1 v6 = 0 := by omega
  have hf := congrArg (fun n : ℤ => (n : ZMod 2)) hzero
  simp only [Int.cast_add, Int.cast_sub, Int.cast_zero, he _ _ (all_edges _ _)] at hf
  exact (by decide : parity v1 v2 + parity v2 v6 - parity v1 v6 ≠ 0) hf

theorem plane_not_lifts : ¬Lifts (realization B) := by
  intro h
  obtain ⟨d,hd,he⟩ := edges_of_lifts complex_B plane_support h _ parity_cocycle
  exact parity_no_integral_lift d hd he

end Plane

/-! ## Realization and obstructions -/

private theorem free_record {X : Type*} [Fintype X] [DecidableEq X] {K : Faces X} {o : X}
    (hk : boundaries ℤ K 1 ≤ LinearMap.ker (recordMap K o)) : Module.Free ℤ (H ℤ K 1) := by
  let f (a : X × X) := word ℤ [a.1,a.2]
  let S := Submodule.span ℤ (Set.range f)
  have hS (i j : X) : word ℤ [i,j] ∈ S := Submodule.subset_span (Set.mem_range_self (f := f) (i,j))
  have hm : C ℤ K 1 ≤ S.comap (recordMap K o) := by
    apply edge_test
    intro i j _
    rw [Submodule.mem_comap, recordMap_edge, recordEdge]
    split
    · exact S.zero_mem
    split
    · exact hS i j
    split
    · exact S.neg_mem (hS j i)
    · exact S.zero_mem
  have hr (z : H ℤ K 1) : onH _ hk z ∈ S := by
    obtain ⟨c,rfl⟩ := (Bsub ℤ K 1).mkQ_surjective z
    exact hm c.property.1
  let ψ := (onH _ hk).codRestrict S hr
  have hi : Function.Injective ψ := fun _ _ e => record_injective K o hk (congrArg Subtype.val e)
  have : Module.Finite ℤ S := Module.Finite.span_of_finite ℤ (Set.finite_range f)
  exact Module.Free.of_equiv (LinearEquiv.ofInjective ψ hi).symm

/-- This is freeness of the integral signed-word homology in the assembly. -/
theorem wedge_H₁_free {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    Module.Free ℤ (H ℤ (Wedge.complex d) 1) :=
  free_record (Wedge.record_kills d)

abbrev FullH₁ {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (F : Fin m → Finset V) :=
  H ℤ ((tree F).avalanche (initial F)) 1

/-- The signed-chain isomorphism uses the simplicial comparison of the retraction. -/
def realizesH₁ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {K : Faces V}
    {m : ℕ} {F : Fin m → Finset V} (hK : IsComplex K) (h : Realizes K F) :
    FullH₁ F ≃ₗ[ℤ] H ℤ K 1 :=
  (compare_copy h.embedding hK h.relative.choose_spec).iso ℤ 1

section RealizedWedges
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
  {m : ℕ} {F : Fin m → Finset (Wedge.Point d)}

theorem realized_wedge_H₁_free (h : Realizes (Wedge.complex d) F) :
    Module.Free ℤ (FullH₁ F) := by
  let _ := wedge_H₁_free d
  exact Module.Free.of_equiv (realizesH₁ (Wedge.isComplex d) h).symm

theorem avalanche_H₁_non_wedge_realized (h : Realizes (Wedge.complex d) F) :
    ¬Nonempty (RP.A₁ ≃+ FullH₁ F) := by
  rintro ⟨e⟩
  exact RP.non_wedge d ⟨e.trans (realizesH₁ (Wedge.isComplex d) h).toAddEquiv⟩

end RealizedWedges

/-- The geometric projective plane model, with exactly the ten indicated faces. -/
abbrev Plane := ↥(realization RP.B)

/-- A finite one-point union of simplex boundaries. The empty union is a point. -/
abbrev Bouquet {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :=
  ↥(realization (Wedge.complex d))

abbrev Avalanche := ↥(realization RP.A)

def avalancheToPlane : Avalanche ≃ₕ Plane :=
  prefixEquiv (base_injective RP.triangles) RP.identified.choose_spec

theorem avalanche_plane : Nonempty (Avalanche ≃ₕ Plane) := ⟨avalancheToPlane⟩

section Main
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)

/-- Even a homotopy left inverse is impossible. No simpliciality is imposed
on either map or on the homotopy. -/
theorem plane_not_dominated (f : C(Plane, Bouquet d)) (g : C(Bouquet d, Plane)) :
    ¬ (g.comp f).Homotopic (ContinuousMap.id Plane) := by
  let _ := isCompact_iff_compactSpace.mp (compact_realization RP.B)
  exact fun e => plane_not_lifts ((wedge_lifts d).of_dominated f g e)

theorem plane_non_wedge : ¬Nonempty (Plane ≃ₕ Bouquet d) := by
  rintro ⟨e⟩
  exact plane_not_dominated d e.toFun e.invFun e.left_inv

theorem avalanche_non_wedge : ¬Nonempty (Avalanche ≃ₕ Bouquet d) := by
  rintro ⟨e⟩
  obtain ⟨p⟩ := avalanche_plane
  exact plane_non_wedge d ⟨p.symm.trans e⟩

private theorem exclude_equiv {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (hn : ¬Nonempty (X ≃ₕ Z)) (h : Nonempty (Y ≃ₕ Z)) :
    ¬Nonempty (X ≃ₕ Y) := by
  rintro ⟨e⟩
  obtain ⟨p⟩ := h
  exact hn ⟨e.trans p⟩

theorem avalanche_non_wedge_realized {m : ℕ} {F : Fin m → Finset (Wedge.Point d)}
    (h : Realizes (Wedge.complex d) F) :
    ¬Nonempty (Avalanche ≃ₕ FullSpace F) := by
  exact exclude_equiv (avalanche_non_wedge d) (realizes_equiv (F := F) h)

theorem av_cor_spheres_topological :
    ∃ F : Fin (facets (Wedge.complex d)).card → Finset (Wedge.Point d),
      Realizes (Wedge.complex d) F ∧
      Nonempty (FullSpace F ≃ₕ Bouquet d) ∧
      ¬Nonempty (Avalanche ≃ₕ FullSpace F) := by
  obtain ⟨F,hF⟩ := av_cor_spheres d
  refine ⟨F,hF,?_,?_⟩
  · exact realizes_equiv (F := F) hF
  · exact avalanche_non_wedge_realized d (F := F) hF

end Main

/-- Extension of the torsion clause of the assembly, retaining the two
separate conclusions about the signed chain groups and the spaces. -/
theorem av_ex_torsion_topological :
    RP.Example.{u} ∧ Nonempty (Avalanche ≃ₕ Plane) ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ι → ℕ),
      Module.Free ℤ (H ℤ (Wedge.complex d) 1) ∧
      ¬Nonempty (RP.A₁ ≃+ H ℤ (Wedge.complex d) 1) ∧
      ¬Nonempty (Avalanche ≃ₕ Bouquet d) :=
  ⟨av_ex_torsion, avalanche_plane, fun d => ⟨wedge_H₁_free d, RP.non_wedge d,
    avalanche_non_wedge d⟩⟩

/-! ## Identifying the triangulation with the real projective plane

Use the six opposite vertex pairs of a centrally symmetric icosahedron.
For each of the ten face pairs we choose one signed lift. The integer
tables below give face normals and barycentric coordinate forms, scaled
so the supporting plane has height 72. All incidence, duality and
adjacency checks use exact integer arithmetic.
-/

namespace Icosahedron
open RP RP.V

abbrev E := Fin 3 → ℝ
private abbrev Row := Fin 3 → ℤ

private def pole : V → Row
  | v1 => ![0, 1, 2]
  | v2 => ![0, -1, 2]
  | v3 => ![2, 0, 1]
  | v4 => ![-2, 0, 1]
  | v5 => ![1, 2, 0]
  | v6 => ![-1, 2, 0]

private def corner (t : Fin 10) (i : V) : Row :=
  if (5 ≤ t.val ∧ t.val ≤ 7 ∧ (i = v5 ∨ i = v6)) ∨
    (8 ≤ t.val ∧ (i = v4 ∨ i = v6)) then -pole i else pole i

private def normal : Fin 10 → Row :=
  ![![18, 0, 36],
    ![-18, 0, 36],
    ![24, 24, 24],
    ![-24, 24, 24],
    ![0, 36, 18],
    ![24, -24, 24],
    ![-24, -24, 24],
    ![0, -36, 18],
    ![36, 18, 0],
    ![36, -18, 0]]

private def dual : Fin 10 → V → Row
  | 0, v1 => ![-9, 36, 18]
  | 0, v2 => ![-9, -36, 18]
  | 0, v3 => ![36, 0, 0]
  | 1, v1 => ![9, 36, 18]
  | 1, v2 => ![9, -36, 18]
  | 1, v4 => ![-36, 0, 0]
  | 2, v1 => ![-16, 8, 32]
  | 2, v3 => ![32, -16, 8]
  | 2, v5 => ![8, 32, -16]
  | 3, v1 => ![16, 8, 32]
  | 3, v4 => ![-32, -16, 8]
  | 3, v6 => ![-8, 32, -16]
  | 4, v1 => ![0, 0, 36]
  | 4, v5 => ![36, 18, -9]
  | 4, v6 => ![-36, 18, -9]
  | 5, v2 => ![-16, -8, 32]
  | 5, v3 => ![32, 16, 8]
  | 5, v6 => ![8, -32, -16]
  | 6, v2 => ![16, -8, 32]
  | 6, v4 => ![-32, 16, 8]
  | 6, v5 => ![-8, -32, -16]
  | 7, v2 => ![0, 0, 36]
  | 7, v5 => ![-36, -18, -9]
  | 7, v6 => ![36, -18, -9]
  | 8, v3 => ![18, -9, 36]
  | 8, v4 => ![18, -9, -36]
  | 8, v5 => ![0, 36, 0]
  | 9, v3 => ![18, 9, 36]
  | 9, v4 => ![18, 9, -36]
  | 9, v6 => ![0, -36, 0]
  | _, _ => 0

/-- Neighbor across the opposite edge, orientation, and two positive
multipliers for the difference of the supporting forms. -/
private def neighbor : Fin 10 → V → Fin 10 × ℤ × ℤ × ℤ
  | 0, v1 => (5, 1, 2, 3)
  | 0, v2 => (2, 1, 2, 3)
  | 0, v3 => (1, 1, 1, 1)
  | 1, v1 => (6, 1, 2, 3)
  | 1, v2 => (3, 1, 2, 3)
  | 1, v4 => (0, 1, 1, 1)
  | 2, v1 => (8, 1, 3, 4)
  | 2, v3 => (4, 1, 3, 4)
  | 2, v5 => (0, 1, 3, 4)
  | 3, v1 => (9, -1, 3, 4)
  | 3, v4 => (4, 1, 3, 4)
  | 3, v6 => (1, 1, 3, 4)
  | 4, v1 => (7, -1, 1, 1)
  | 4, v5 => (3, 1, 2, 3)
  | 4, v6 => (2, 1, 2, 3)
  | 5, v2 => (9, 1, 3, 4)
  | 5, v3 => (7, 1, 3, 4)
  | 5, v6 => (0, 1, 3, 4)
  | 6, v2 => (8, -1, 3, 4)
  | 6, v4 => (7, 1, 3, 4)
  | 6, v5 => (1, 1, 3, 4)
  | 7, v2 => (4, -1, 1, 1)
  | 7, v5 => (5, 1, 2, 3)
  | 7, v6 => (6, 1, 2, 3)
  | 8, v3 => (6, -1, 2, 3)
  | 8, v4 => (2, 1, 2, 3)
  | 8, v5 => (9, 1, 1, 1)
  | 9, v3 => (3, -1, 2, 3)
  | 9, v4 => (5, 1, 2, 3)
  | 9, v6 => (8, 1, 1, 1)
  | t, _ => (t, 1, 1, 1)

private def eval (n : Row) (x : E) : ℝ := (fun k => (n k : ℝ)) ⬝ᵥ x

private def vec (v : Row) : E := fun i => (v i : ℝ)

private theorem eval_vec (n v : Row) : eval n (vec v) = ((n ⬝ᵥ v : ℤ) : ℝ) := by
  simp [eval, vec, dotProduct]

private theorem eval_smul (n : Row) (r : ℝ) (v : E) :
    eval n (r • v) = r * eval n v := dotProduct_smul _ _ _

private def ray (t : Fin 10) (w : Plane) : E :=
  ∑ i, w.val i • vec (corner t i)

private theorem eval_ray (n : Row) (t : Fin 10) (w : Plane) :
    eval n (ray t w) = ∑ i, w.val i * ((n ⬝ᵥ corner t i : ℤ) : ℝ) := by
  unfold ray eval
  rw [dotProduct_sum]
  exact sum_congr rfl fun i _ => (eval_smul n _ _).trans (by rw [eval_vec])

private def OnFace (t : Fin 10) (w : Plane) := Supported w.val (triangles t)

private theorem covers (w : Plane) : ∃ t, OnFace t w := by
  obtain ⟨σ,hσ,hs⟩ := w.property.2.2
  obtain ⟨t,_,ht⟩ := mem_generated.mp hσ
  exact ⟨t, fun i hi => hs _ (fun h => hi (ht h))⟩

set_option maxHeartbeats 2000000 in
private theorem face_test : ∀ t i,
    |normal t ⬝ᵥ pole i| ≤ 72 ∧
    (|normal t ⬝ᵥ pole i| = 72 → i ∈ triangles t) ∧
    (i ∈ triangles t → normal t ⬝ᵥ corner t i = 72) := by decide

private theorem height {t : Fin 10} {w : Plane} (hw : OnFace t w) :
    eval (normal t) (ray t w) = 72 := by
  rw [eval_ray]
  have he : ∑ i, w.val i * (72 : ℝ) = 72 := by rw [← sum_mul, w.property.2.1, one_mul]
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  by_cases hi : i ∈ triangles t
  · rw [(face_test t i).2.2 hi]; norm_num
  · simp [hw i hi]

private theorem ray_ne {t : Fin 10} {w : Plane} (hw : OnFace t w) : ray t w ≠ 0 := by
  intro h
  have e := height hw
  rw [h] at e
  norm_num [eval] at e

private theorem supporting (s t : Fin 10) (w : Plane) :
    |eval (normal s) (ray t w)| ≤ 72 ∧
    (|eval (normal s) (ray t w)| = 72 → OnFace s w) := by
  let b (i : V) := w.val i * ((normal s ⬝ᵥ corner t i : ℤ) : ℝ)
  have hval (i : V) : |b i| = w.val i * (↑|normal s ⬝ᵥ pole i| : ℝ) := by
    unfold b corner
    split <;> simp [abs_mul, abs_of_nonneg (w.property.1 i)]
  have hle (i : V) (_ : i ∈ univ) : |b i| ≤ w.val i * 72 := by
    rw [hval]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (face_test s i).1) (w.property.1 i)
  have htotal : ∑ i, w.val i * (72 : ℝ) = 72 := by rw [← sum_mul, w.property.2.1, one_mul]
  rw [eval_ray]
  have h1 := abs_sum_le_sum_abs b univ
  have h2 := sum_le_sum hle
  refine ⟨h1.trans (h2.trans_eq htotal), ?_⟩
  intro he i hi
  have heq := (sum_eq_sum_iff_of_le hle).mp
    (le_antisymm h2 (htotal.trans he.symm ▸ h1)) i (mem_univ _)
  rw [hval] at heq
  by_contra hn
  exact hi ((face_test s i).2.1 (by exact_mod_cast (mul_left_cancel₀ hn heq)))

set_option maxHeartbeats 3000000 in
private theorem dual_test : ∀ t i, ∀ j ∈ triangles t,
    dual t i ⬝ᵥ corner t j = if j = i then 72 else 0 := by decide

private theorem read_weight {t : Fin 10} {w : Plane} (hw : OnFace t w) (i : V) :
    eval (dual t i) (ray t w) = w.val i * 72 := by
  rw [eval_ray, sum_eq_single i]
  · by_cases hi : i ∈ triangles t
    · simp [dual_test t i i hi]
    · simp [hw i hi]
  · intro j _ hji
    by_cases hj : j ∈ triangles t
    · simp [dual_test t i j hj, hji]
    · simp [hw j hj]
  · simp

set_option maxHeartbeats 4000000 in
private theorem compatible : ∀ t s : Fin 10,
    (∀ i ∈ triangles t, i ∈ triangles s → corner t i = corner s i) ∨
    (∀ i ∈ triangles t, i ∈ triangles s → corner t i = -corner s i) := by decide

private theorem ray_compatible {t s : Fin 10} {w : Plane} (ht : OnFace t w) (hs : OnFace s w) :
    ray t w = ray s w ∨ ray t w = -ray s w := by
  rcases compatible t s with h | h
  · left
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ triangles t
    · by_cases hj : i ∈ triangles s
      · rw [h i hi hj]
      · simp [hs i hj]
    · simp [ht i hi]
  · right
    unfold ray
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ triangles t
    · by_cases hj : i ∈ triangles s
      · rw [h i hi hj, show vec (-corner s i) = -vec (corner s i) by
          funext j; simp [vec], smul_neg]
      · simp [hs i hj]
    · simp [ht i hi]

/-! The maximal supporting form supplies nonnegative barycentric coordinates. -/

set_option maxHeartbeats 3000000 in
private theorem adjacent_test : ∀ t i,
    let p := neighbor t i
    |p.2.1| = 1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
      ∀ k, p.2.2.1 * dual t i k = p.2.2.2 * (normal t k - p.2.1 * normal p.1 k) := by
  decide

private theorem nonneg {t : Fin 10} {x : E}
    (h : ∀ s, |eval (normal s) x| ≤ eval (normal t) x) (i : V) : 0 ≤ eval (dual t i) x := by
  let p := neighbor t i
  let a : ℝ := p.2.2.1
  let b : ℝ := p.2.2.2
  let r : ℝ := p.2.1
  obtain ⟨hr,ha,hb,he⟩ := adjacent_test t i
  have ha' : 0 < a := by unfold a p; exact_mod_cast ha
  have hb' : 0 < b := by unfold b p; exact_mod_cast hb
  have hr' : |r| = 1 := by unfold r p; exact_mod_cast hr
  have hid : a * eval (dual t i) x =
      b * (eval (normal t) x - r * eval (normal p.1) x) := by
    simp only [eval, dotProduct, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    have hk : a * (dual t i k : ℝ) = b * ((normal t k : ℝ) - r * normal p.1 k) := by
      unfold a b r p
      exact_mod_cast he k
    rw [← mul_assoc, hk]
    ring
  have hl : r * eval (normal p.1) x ≤ eval (normal t) x := by
    apply (le_abs_self _).trans
    rw [abs_mul, hr', one_mul]
    exact h _
  exact nonneg_of_mul_nonneg_right (hid.symm ▸ mul_nonneg hb'.le (sub_nonneg.mpr hl)) ha'

set_option maxHeartbeats 3000000 in
private theorem frame_test : ∀ t k, (∑ i, dual t i k) = normal t k ∧
    ∀ j, (∑ i, dual t i k * corner t i j) = if k = j then 72 else 0 := by decide

private theorem total (t : Fin 10) (x : E) : ∑ i, eval (dual t i) x = eval (normal t) x := by
  simp only [eval, dotProduct]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul, ← Int.cast_sum, (frame_test t k).1]

private theorem reconstruct (t : Fin 10) (x : E) :
    ∑ i, eval (dual t i) x • vec (corner t i) = (72 : ℝ) • x := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vec, eval, dotProduct, sum_mul]
  rw [sum_comm]
  have h (k : Fin 3) : ∑ i, ((dual t i k : ℝ) * x k * (corner t i j : ℝ)) =
      (if k = j then (72 : ℝ) else 0) * x k := by
    simp_rw [show ∀ i, (dual t i k : ℝ) * x k * (corner t i j : ℝ) =
      (dual t i k : ℝ) * (corner t i j : ℝ) * x k from fun _ => mul_right_comm ..]
    rw [← sum_mul]
    congr 1
    have hj := (frame_test t k).2 j
    by_cases he : k = j <;> simp only [he, ↓reduceIte] at hj ⊢ <;> exact_mod_cast hj
  simp_rw [h]
  simp

private theorem onto_ray {x : E} (hx : x ≠ 0) {t : Fin 10}
    (h : ∀ s, |eval (normal s) x| ≤ eval (normal t) x) :
    ∃ w : Plane, OnFace t w ∧ ∃ a : ℝ, a • x = ray t w := by
  let z := eval (normal t) x
  have hz : 0 < z := by
    have hz' : 0 ≤ z := (abs_nonneg _).trans (h t)
    by_contra! hle
    have he : ∑ i, eval (dual t i) x = 0 := (total t x).trans (le_antisymm hle hz')
    have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => nonneg h i).mp he
    have hr := reconstruct t x
    simp only [fun i => h0 i (mem_univ i), zero_smul, sum_const_zero] at hr
    exact hx ((smul_eq_zero.mp hr.symm).resolve_left (by norm_num))
  let w (i : V) := eval (dual t i) x / z
  have hs : Supported w (triangles t) := by
    have test : ∀ u i, i ∉ triangles u → dual u i = 0 := by decide
    intro i hi
    simp [w, test t i hi, eval]
  have hw : w ∈ realization B := by
    refine ⟨fun i => div_nonneg (nonneg h i) hz.le, ?_,
      triangles t, mem_generated.mpr ⟨t, by omega, Subset.rfl⟩, hs⟩
    exact (sum_div ..).symm.trans ((congrArg (· / z) (total t x)).trans (div_self hz.ne'))
  refine ⟨⟨w,hw⟩, hs, z⁻¹ * 72, ?_⟩
  rw [mul_smul, ← reconstruct t, smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul, mul_comm, ← div_eq_mul_inv]

/-- Real lines in three-space with the quotient topology from nonzero vectors. -/
def RP2 := Projectivization ℝ E

private abbrev Punctured := {x : E // x ≠ 0}

private def project : Punctured → RP2 := Projectivization.mk' ℝ

instance : TopologicalSpace RP2 := TopologicalSpace.coinduced project inferInstance

private theorem project_open : IsOpenQuotientMap project := by
  refine ⟨fun p => ⟨⟨_, Projectivization.rep_nonzero p⟩, Projectivization.mk_rep p⟩,
    continuous_coinduced_rng, ?_⟩
  intro U hU
  change IsOpen (project ⁻¹' (project '' U))
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y,hy,e⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ y.property x.property).mp e
  have hn : a ≠ 0 := by intro h; exact y.property (ha.symm.trans (by rw [h, zero_smul]))
  let f (z : Punctured) : Punctured := ⟨a • z.val, smul_ne_zero hn z.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (continuous_const (y := a)).smul continuous_subtype_val
  have hxy : f x = y := Subtype.ext ha
  apply Filter.mem_of_superset ((hU.preimage hf).mem_nhds (show f x ∈ U by rwa [hxy]))
  exact fun z hz => ⟨f z, hz, (Projectivization.mk_eq_mk_iff' ℝ _ _
    (f z).property z.property).mpr ⟨a, rfl⟩⟩

instance : T2Space RP2 := by
  rw [t2Space_iff_of_isOpenQuotientMap project_open]
  have he : {p : Punctured × Punctured | project p.1 = project p.2} =
      {p | crossProduct p.1.val p.2.val = 0} := by
    ext p
    exact Projectivization.mk_eq_mk_iff_crossProduct_eq_zero p.1.property p.2.property
  rw [he]
  apply isClosed_eq _ continuous_const
  apply continuous_pi
  intro j
  have h1 (k : Fin 3) : Continuous (fun p : Punctured × Punctured => p.1.val k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  have h2 (k : Fin 3) : Continuous (fun p : Punctured × Punctured => p.2.val k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  fin_cases j
  · exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
  · exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
  · exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))

/-- Send a barycentric point to the line through its lift. -/
def line (w : Plane) : RP2 :=
  project ⟨_, ray_ne (covers w).choose_spec⟩

private theorem line_eq {w : Plane} {t : Fin 10} (ht : OnFace t w) :
    line w = Projectivization.mk ℝ (ray t w) (ray_ne ht) := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ (ray_ne (covers w).choose_spec) (ray_ne ht)).mpr
  rcases ray_compatible (covers w).choose_spec ht with he | he
  · exact ⟨1, by rw [one_smul, he]⟩
  · exact ⟨-1, by rw [neg_one_smul, he]⟩

theorem continuous_line : Continuous line := by
  let F (t : Fin 10) := {w : Plane | OnFace t w}
  apply (locallyFinite_of_finite F).continuous
  · exact Set.eq_univ_of_forall fun w => Set.mem_iUnion.mpr (covers w)
  · intro t
    exact (closed_support (triangles t)).preimage continuous_subtype_val
  · intro t
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : Continuous (fun w : F t => ray t w.val) := by
      unfold ray
      apply continuous_finsetSum
      intro i _
      exact ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_subtype_val)).smul continuous_const
    have hg : Continuous (fun w : F t => project ⟨ray t w.val, ray_ne w.property⟩) :=
      project_open.continuous.comp (hr.subtype_mk _)
    exact hg.congr fun w => (line_eq (t := t) w.property).symm

theorem line_injective : Function.Injective line := by
  intro x y he
  obtain ⟨t,ht⟩ := covers x
  obtain ⟨s,hs⟩ := covers y
  rw [line_eq ht, line_eq hs] at he
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp he
  have hle := (supporting s t x).1
  rw [← ha, eval_smul, height hs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 72)] at hle
  have htop : |eval (normal t) (ray s y)| = 72 := by
    have h1 := congrArg (fun v => |eval (normal t) v|) ha
    rw [eval_smul, height ht, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 72)] at h1
    have h2 : |a| ≤ 1 := by linarith
    apply le_antisymm (supporting t s y).1
    nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (eval (normal t) (ray s y)))]
  have hy := (supporting t s y).2 htop
  have hxy := he.trans ((line_eq hs).symm.trans (line_eq hy))
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp hxy
  have hb1 := congrArg (eval (normal t)) hb
  rw [eval_smul, height ht, height hy] at hb1
  rw [show b = 1 by linarith, one_smul] at hb
  apply Subtype.ext
  funext i
  have h := congrArg (eval (dual t i)) hb
  rw [read_weight ht, read_weight hy] at h
  linarith

theorem line_surjective : Function.Surjective line := by
  intro p
  let x := Projectivization.rep (p : Projectivization ℝ E)
  have hx : x ≠ 0 := Projectivization.rep_nonzero p
  obtain ⟨t,_,ht⟩ := univ.exists_max_image (fun s => |eval (normal s) x|) univ_nonempty
  have hm (s) : |eval (normal s) x| ≤ |eval (normal t) x| := ht s (mem_univ s)
  suffices ∃ w : Plane, OnFace t w ∧ ∃ a : ℝ, a • x = ray t w by
    obtain ⟨w,hw,h⟩ := this
    exact ⟨w, (line_eq hw).trans (((Projectivization.mk_eq_mk_iff' ℝ _ _ (ray_ne hw) hx).mpr
      h).trans (Projectivization.mk_rep p))⟩
  by_cases h : 0 ≤ eval (normal t) x
  · exact onto_ray hx (t := t) (fun s => (hm s).trans_eq (abs_of_nonneg h))
  · have he (s) : eval (normal s) (-x) = -eval (normal s) x := by simp [eval]
    obtain ⟨w,hw,a,ha⟩ := onto_ray (neg_ne_zero.mpr hx) (t := t) (fun s => by
      rw [he, he, abs_neg, ← abs_of_neg (lt_of_not_ge h)]
      exact hm s)
    exact ⟨w, hw, -a, by rw [neg_smul, ← smul_neg, ha]⟩

/-- The assembly's ten triangles realize the quotient of punctured real
three-space by nonzero scalar multiplication. -/
def planeHomeomorph : Plane ≃ₜ RP2 := by
  let _ := isCompact_iff_compactSpace.mp (compact_realization B)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective line
    ⟨line_injective, line_surjective⟩) continuous_line

end Icosahedron

/-! ## Simplex boundaries are Euclidean spheres -/

namespace Spheres

abbrev Index (n : ℕ) := Option (Fin (n+1))
def boundary (n : ℕ) : Faces (Index n) := univ.filter (· ≠ univ)
abbrev Boundary (n : ℕ) := ↥(realization (boundary n))
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : Space n) 1)

variable {n : ℕ}

private theorem zero_coord (x : Boundary n) : ∃ i, x.val i = 0 := by
  obtain ⟨σ,hσ,hs⟩ := x.property.2.2
  by_contra! he
  apply (mem_filter.mp hσ).2
  exact eq_univ_iff_forall.mpr fun i => by_contra fun hi => he i (hs i hi)

private theorem belongs (w : Index n → ℝ) (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hz : ∃ i, w i = 0) : w ∈ realization (boundary n) := by
  obtain ⟨i, hi⟩ := hz
  refine ⟨hn, ht, univ.erase i, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · intro he
    exact notMem_erase i univ (he.symm ▸ mem_univ i)
  · intro j hj
    obtain rfl : j = i := by simpa using hj
    exact hi

/-- Difference coordinates quotient out the constant functions. -/
private def dir (x : Boundary n) : Space n :=
  WithLp.toLp 2 fun i => x.val (some i) - x.val none

private theorem dir_ne (x : Boundary n) : dir x ≠ 0 := by
  intro h
  have e (i : Index n) : x.val i = x.val none := by
    cases i with
    | none => rfl
    | some j => exact sub_eq_zero.mp (congrArg (fun y : Space n => y j) h)
  obtain ⟨i,hi⟩ := zero_coord x
  have ht := x.property.2.1
  have hz (j) : x.val j = 0 := (e j).trans ((e i).symm.trans hi)
  simp [hz] at ht

/-- Radial projection after subtracting the coordinate at the common vertex. -/
def radial (x : Boundary n) : Sphere n :=
  ⟨NormedSpace.normalize (dir x), by
    rw [Metric.mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize (dir_ne x)⟩

private theorem radial_continuous (n : ℕ) : Continuous (@radial n) := by
  have hd : Continuous (@dir n) := by
    unfold dir
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
    apply continuous_pi
    intro j
    exact ((continuous_apply (some j)).comp continuous_subtype_val).sub
      ((continuous_apply none).comp continuous_subtype_val)
  exact (hd.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (dir_ne x)) |>.smul hd).subtype_mk _

private theorem radial_injective (n : ℕ) : Function.Injective (@radial n) := by
  intro x y he
  let a := ‖dir x‖⁻¹
  let b := ‖dir y‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr (dir_ne x))
  have hb : 0 < b := inv_pos.mpr (norm_pos_iff.mpr (dir_ne y))
  have e (i : Index n) :
      a * x.val i - b * y.val i = a * x.val none - b * y.val none := by
    cases i with
    | none => rfl
    | some j =>
      have h : a * (x.val (some j) - x.val none) = b * (y.val (some j) - y.val none) :=
        congrArg (fun u : Sphere n => u.val j) he
      linarith
  obtain ⟨i,hi⟩ := zero_coord x
  obtain ⟨j,hj⟩ := zero_coord y
  have hzero : a * x.val none - b * y.val none = 0 := by
    have ei := e i
    have ej := e j
    rw [hi, mul_zero] at ei
    rw [hj, mul_zero] at ej
    linarith [mul_nonneg ha.le (x.property.1 j), mul_nonneg hb.le (y.property.1 i)]
  have eq (k) := sub_eq_zero.mp ((e k).trans hzero)
  have hab := sum_congr (s₁ := univ) rfl (fun k _ => eq k)
  rw [← mul_sum, ← mul_sum, x.property.2.1, y.property.2.1, mul_one, mul_one] at hab
  exact Subtype.ext (funext fun k => mul_left_cancel₀ ha.ne' ((eq k).trans (by rw [hab])))

private theorem radial_surjective (n : ℕ) : Function.Surjective (@radial n) := by
  intro y
  have hy : ‖y.val‖ = 1 := by simp
  let v : Index n → ℝ := fun i => i.elim 0 (fun j => y.val j)
  obtain ⟨i,_,hi⟩ := univ.exists_min_image v univ_nonempty
  let w (j : Index n) := v j - v i
  have hw (j) : 0 ≤ w j := sub_nonneg.mpr (hi j (mem_univ _))
  have ht : 0 < ∑ j, w j := by
    by_contra! h
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (f := w) (fun j _ => hw j)).mp
      (le_antisymm h (sum_nonneg fun j _ => hw j))
    have he (j) := sub_eq_zero.mp (show v j - v i = 0 from hz j (mem_univ j))
    have he' : y.val = 0 := by
      ext j
      exact (he (some j)).trans (he none).symm
    simp [he'] at hy
  let r := (∑ j, w j)⁻¹
  have hr := inv_pos.mpr ht
  let x : Boundary n := ⟨_, belongs (fun j => r * w j) (fun j => mul_nonneg hr.le (hw j))
    (by rw [← mul_sum]; exact inv_mul_cancel₀ ht.ne') ⟨i, by simp [w]⟩⟩
  have he : dir x = r • y.val := by
    ext j
    change r * (y.val j - v i) - r * (0 - v i) = r * y.val j
    ring
  refine ⟨x, Subtype.ext ?_⟩
  change NormedSpace.normalize (dir x) = y.val
  rw [he, NormedSpace.normalize_smul_of_pos hr, NormedSpace.normalize_eq_self_of_norm_eq_one hy]

def boundarySphere (n : ℕ) : Boundary n ≃ₜ Sphere n := by
  let _ := isCompact_iff_compactSpace.mp (compact_realization (boundary n))
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective radial
    ⟨radial_injective n, radial_surjective n⟩) (radial_continuous n)

/-- The distinguished point is the radial image of the vertex labelled `none`. -/
def tip (n : ℕ) : Boundary n :=
  ⟨fun i => if i = none then 1 else 0, belongs _
    (fun _ => ite_nonneg zero_le_one le_rfl) (by simp) ⟨some 0, by simp⟩⟩

def pole (n : ℕ) : Sphere n := boundarySphere n (tip n)

variable {ι : Type*} (d : ι → ℕ)

/-- Include one basepoint so the empty wedge is a singleton. -/
abbrev Pieces := Unit ⊕ (Σ i, Sphere (d i))

/-- The only identification in the disjoint sum is at the chosen points. -/
def tag : Pieces d → Option (Σ i, Sphere (d i))
  | .inl _ => none
  | .inr ⟨i,x⟩ => if x = pole (d i) then none else some ⟨i,x⟩

abbrev WedgeSpace := Quotient (Setoid.ker (tag d))

variable [Fintype ι] [DecidableEq ι]

private def label (i : ι) : Index (d i) → Wedge.Point d
  | none => none
  | some j => some ⟨i,j⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem label_inj (i : ι) : Function.Injective (label d i) := by
  rintro (_|j) (_|k) <;> simp [label]

omit [Fintype ι] in
private theorem label_image (i : ι) : univ.image (label d i) = Wedge.block d i := by
  ext x
  constructor
  · intro hx
    obtain ⟨_|j,_,rfl⟩ := mem_image.mp hx
    · simp [label, Wedge.block]
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
  · intro hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨some j,mem_univ _,rfl⟩

private abbrev blockCopy (i : ι) := copyFaces (label d i) (boundary (d i))

omit [Fintype ι] in
private theorem block_iff (i : ι) (σ : Finset (Wedge.Point d)) :
    σ ∈ blockCopy d i ↔ σ ⊂ Wedge.block d i := by
  rw [blockCopy, mem_copyFaces, ← label_image]
  constructor
  · rintro ⟨τ,hτ,rfl⟩
    exact (image_ssubset_image (label_inj d i)).mpr
      ⟨subset_univ _, fun h => (mem_filter.mp hτ).2 (Subset.antisymm (subset_univ _) h)⟩
  · intro h
    obtain ⟨τ, ht, rfl⟩ := subset_image_iff.mp h.1
    exact ⟨τ, mem_filter.mpr ⟨mem_univ _, fun he =>
      h.2 (image_mono _ (he ▸ Subset.rfl))⟩, rfl⟩

private theorem block_subset (i : ι) :
    realization (blockCopy d i) ⊆ realization (Wedge.complex d) := by
  rintro w ⟨hn,ht,σ,hσ,hs⟩
  exact ⟨hn,ht,σ,(Wedge.mem d).mpr (.inr ⟨i,(block_iff d i σ).mp hσ⟩),hs⟩

private def insertBlock (i : ι) : C(realization (blockCopy d i), Bouquet d) :=
  ⟨fun x => ⟨x.val, block_subset d i x.property⟩, continuous_subtype_val.subtype_mk _⟩

private def chart (i : ι) : Sphere (d i) ≃ₜ realization (blockCopy d i) :=
  (boundarySphere (d i)).symm.trans (uncopy _ (label_inj d i) _).symm

private def attach (i : ι) (x : Sphere (d i)) : Bouquet d := insertBlock d i (chart d i x)

private theorem attach_inj (i : ι) : Function.Injective (attach d i) :=
  fun _ _ h => (chart d i).injective (Subtype.ext (congrArg (fun z : Bouquet d => z.val) h))

private def basepoint : Bouquet d := vertex (Wedge.fullSupport d) none

private theorem attach_pole (i : ι) : attach d i (pole (d i)) = basepoint d := by
  apply Subtype.ext
  funext j
  change ((uncopy (label d i) (label_inj d i) (boundary (d i))).symm
    ((boundarySphere (d i)).symm (boundarySphere (d i) (tip (d i))))).val j = _
  rw [Homeomorph.symm_apply_apply]
  change (∑ k : Index (d i), if label d i k = j then (tip (d i)).val k else 0) =
    if j = none then 1 else 0
  rw [sum_eq_single none]
  · simp [label, tip, eq_comm]
  · intro k _ hk
    simp [tip, hk]
  · simp

private theorem at_base {x : Bouquet d} (h : Supported x.val {none}) :
    x = basepoint d := by
  have he : x.val none = 1 := by
    have ht := x.property.2.1
    rw [sum_eq_single none] at ht
    · exact ht
    · exact fun i _ hi => h _ (by simpa using hi)
    · simp
  apply Subtype.ext
  funext i
  change x.val i = if i = none then 1 else 0
  split
  · subst i; exact he
  · rename_i hi
    exact h _ (by simpa using hi)

private theorem attach_supported (i : ι) (x : Sphere (d i)) :
    Supported (attach d i x).val (Wedge.block d i) := by
  obtain ⟨σ,hσ,hs⟩ := (chart d i x).property.2.2
  exact fun j hj => hs j fun he => hj (((block_iff d i σ).mp hσ).1 he)

private theorem meet {i j : ι} (hij : i ≠ j) {x : Sphere (d i)} {y : Sphere (d j)}
    (he : attach d i x = attach d j y) : attach d i x = basepoint d := by
  apply at_base
  rintro (_|⟨k,a⟩) hk
  · simp at hk
  by_cases h : i = k
  · rw [he]
    apply attach_supported
    subst k
    simp [Wedge.block,hij.symm]
  · apply attach_supported
    simp [Wedge.block,h]

private def glue : Pieces d → Bouquet d
  | .inl _ => basepoint d
  | .inr ⟨i,x⟩ => attach d i x

private theorem glue_quotient : Topology.IsQuotientMap (glue d) := by
  apply Topology.IsQuotientMap.of_surjective_continuous
  · intro x
    obtain ⟨σ,hσ,hs⟩ := x.property.2.2
    rcases (Wedge.mem d).mp hσ with h | ⟨i,hi⟩
    · exact ⟨.inl (), (at_base d fun k hk => hs k fun he => hk (h he)).symm⟩
    · let y : realization (blockCopy d i) := ⟨x.val,x.property.1,x.property.2.1,σ,
        (block_iff d i σ).mpr hi,hs⟩
      refine ⟨.inr ⟨i,(chart d i).symm y⟩, ?_⟩
      change insertBlock d i (chart d i ((chart d i).symm y)) = _
      rw [Homeomorph.apply_symm_apply]
      rfl
  · exact continuous_sum_dom.mpr ⟨continuous_const, continuous_sigma fun i =>
      (insertBlock d i).continuous.comp (chart d i).continuous⟩

private theorem glue_base (i : ι) (x : Sphere (d i)) :
    attach d i x = basepoint d ↔ x = pole (d i) :=
  ⟨fun h => attach_inj d i (h.trans (attach_pole d i).symm),
   fun h => h.symm ▸ attach_pole d i⟩

private theorem ker_eq : Setoid.ker (tag d) = Setoid.ker (glue d) := by
  ext a b
  simp only [Setoid.ker_def]
  rcases a with _ | ⟨i,x⟩ <;> rcases b with _ | ⟨j,y⟩
  · exact iff_of_true rfl rfl
  · simp [tag,glue,eq_comm,glue_base]
  · simp [tag,glue,glue_base]
  · by_cases hx : x = pole (d i)
    · subst x
      simp [tag,glue,attach_pole,eq_comm,glue_base]
    by_cases hy : y = pole (d j)
    · subst y
      simp [tag,glue,attach_pole,glue_base,hx]
    by_cases hij : i = j
    · subst j
      simp [tag,glue,hx,hy,(attach_inj d i).eq_iff]
    · have he : attach d i x ≠ attach d j y :=
        fun e => hx ((glue_base d i x).mp (meet d hij e))
      simp [tag,glue,hx,hy,hij,he]

/-- The geometric wedge really is the quotient of a disjoint sum of
Euclidean spheres by identification of their distinguished points. -/
def wedgeHomeomorph : WedgeSpace d ≃ₜ Bouquet d := by
  unfold WedgeSpace
  rw [ker_eq d]
  exact Topology.IsQuotientMap.homeomorph (f := ⟨glue d, (glue_quotient d).continuous⟩)
    (glue_quotient d)

end Spheres

/-! ## Singular homology under homotopy equivalence

Here we use Mathlib's singular homology of spaces. This gives transport
in every degree, independently of the signed simplicial computation above.
-/

section Singular
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The two maps of a homotopy equivalence induce inverse maps on singular homology. -/
def singularHomologyIso {A : Type*} [Category A] [Preadditive A] [HasCoproducts.{u} A]
    [CategoryWithHomology A] (e : X ≃ₕ Y) (R : A) (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of X) ≅
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of Y) where
  hom := ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    obtain ⟨H⟩ := e.left_inv
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (g := 𝟙 (TopCat.of X)) H R n
  inv_hom_id := by
    obtain ⟨H⟩ := e.right_inv
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (g := 𝟙 (TopCat.of Y)) H R n

/-- Integral singular homology, with the integers lifted to the space's universe. -/
abbrev SingularH (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  ↥(((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))

def singularEquiv (e : X ≃ₕ Y) (n : ℕ) : SingularH X n ≃ₗ[ℤ] SingularH Y n :=
  (singularHomologyIso e (ModuleCat.of ℤ (ULift.{u} ℤ)) n).toLinearEquiv

/-- In particular, nonzero classes killed by a given natural number
exist on one side exactly when they exist on the other. -/
theorem singular_torsion_iff (e : X ≃ₕ Y) (n k : ℕ) :
    (∃ z : SingularH X n, z ≠ 0 ∧ k • z = 0) ↔
    (∃ z : SingularH Y n, z ≠ 0 ∧ k • z = 0) := by
  let f := singularEquiv e n
  constructor
  · rintro ⟨z, hz, hk⟩
    exact ⟨f z, (map_ne_zero_iff f f.injective).mpr hz, by rw [← map_nsmul, hk, map_zero]⟩
  · rintro ⟨z, hz, hk⟩
    exact ⟨f.symm z, (map_ne_zero_iff f.symm f.symm.injective).mpr hz,
      by rw [← map_nsmul, hk, map_zero]⟩

/-- The restriction to torsion subgroups is again an isomorphism. -/
def singularTorsionEquiv (e : X ≃ₕ Y) (n : ℕ) :
    AddCommGroup.torsion (SingularH X n) ≃+ AddCommGroup.torsion (SingularH Y n) :=
  let f := (singularEquiv e n).toAddEquiv
  (f.addSubgroupMap _).trans (AddEquiv.addSubgroupCongr f.map_torsion)

end Singular

/-! ## The standard spaces and the main realization results -/

open Icosahedron Spheres

/-- An actual equivalence induces a group isomorphism at every basepoint.
This transports the fundamental group without computing a presentation. -/
def piOneEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

/-- The map on loops is the one induced by the forward continuous map. -/
theorem piOneEquiv_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) (p : FundamentalGroup X x) :
    piOneEquiv e x p = FundamentalGroup.map e.toFun x p := rfl

/-- The 142-vertex avalanche realizes the real projective plane. -/
def avalancheRP2 : Avalanche ≃ₕ RP2 :=
  avalancheToPlane.trans planeHomeomorph.toHomotopyEquiv

def avalanchePiOne (x : Avalanche) :
    FundamentalGroup Avalanche x ≃* FundamentalGroup RP2 (avalancheRP2 x) :=
  piOneEquiv avalancheRP2 x

/-- The same homotopy equivalence transports integral singular homology and
its torsion, without computing either group from a triangulation. -/
theorem avalanche_singular (n : ℕ) :
    Nonempty (SingularH Avalanche n ≃ₗ[ℤ] SingularH RP2 n) ∧
    Nonempty (AddCommGroup.torsion (SingularH Avalanche n) ≃+
      AddCommGroup.torsion (SingularH RP2 n)) :=
  ⟨⟨singularEquiv avalancheRP2 n⟩, ⟨singularTorsionEquiv avalancheRP2 n⟩⟩

section Standard
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)

/-- No homotopy equivalence to the quotient wedge of Euclidean spheres. -/
theorem rp2_non_wedge : ¬Nonempty (RP2 ≃ₕ WedgeSpace d) := by
  rintro ⟨e⟩
  exact plane_non_wedge d ⟨(planeHomeomorph.toHomotopyEquiv.trans e).trans
    (wedgeHomeomorph d).toHomotopyEquiv⟩

theorem avalanche_non_sphere_wedge : ¬Nonempty (Avalanche ≃ₕ WedgeSpace d) := by
  rintro ⟨e⟩
  exact rp2_non_wedge d ⟨avalancheRP2.symm.trans e⟩

theorem realizes_sphere_wedge {m : ℕ} {F : Fin m → Finset (Wedge.Point d)}
    (h : Realizes (Wedge.complex d) F) : Nonempty (FullSpace F ≃ₕ WedgeSpace d) := by
  obtain ⟨e⟩ := realizes_equiv (F := F) h
  exact ⟨e.trans (wedgeHomeomorph d).symm.toHomotopyEquiv⟩

end Standard

/-- The timing, sphere and torsion clauses of `av_main`, with their
topological conclusions. The integral groups in this statement use the
assembly's signed simplicial chains. The non-equivalences use local
cocycles and are statements about arbitrary continuous maps. -/
theorem av_main_topological :
    TimingAndCollapse.{u} ∧ RP.Example.{u} ∧
    Nonempty (RP.H₁ ≃+ ZMod 2) ∧ Nonempty (RP.A₁ ≃+ ZMod 2) ∧
    Nonempty (Avalanche ≃ₕ RP2) ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ι → ℕ),
      Module.Free ℤ (H ℤ (Wedge.complex d) 1) ∧
      ¬Nonempty (RP.A₁ ≃+ H ℤ (Wedge.complex d) 1) ∧
      ¬Nonempty (RP2 ≃ₕ WedgeSpace d) ∧ ¬Nonempty (Avalanche ≃ₕ WedgeSpace d) ∧
      ∃ F : Fin (facets (Wedge.complex d)).card → Finset (Wedge.Point d),
        Realizes (Wedge.complex d) F ∧
        Module.Free ℤ (FullH₁ F) ∧ ¬Nonempty (RP.A₁ ≃+ FullH₁ F) ∧
        Nonempty (FullSpace F ≃ₕ WedgeSpace d) ∧
        ¬Nonempty (Avalanche ≃ₕ FullSpace F) := by
  obtain ⟨ht, _, _, hw, hp, _⟩ := av_main.{u,0}
  refine ⟨ht, hp, ⟨RP.integralH1⟩, RP.avalancheH1, ⟨avalancheRP2⟩, ?_⟩
  intro ι _ _ d
  obtain ⟨F,hF⟩ := hw d
  exact ⟨wedge_H₁_free d, RP.non_wedge d, rp2_non_wedge d, avalanche_non_sphere_wedge d,
    F, hF, realized_wedge_H₁_free d hF, avalanche_H₁_non_wedge_realized d hF,
    realizes_sphere_wedge d hF, avalanche_non_wedge_realized d hF⟩

end Proofs.AvalancheRealization.AV_B1
