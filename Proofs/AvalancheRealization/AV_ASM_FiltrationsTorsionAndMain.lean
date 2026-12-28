import Proofs.AvalancheRealization.AV_A1_TimingAndCollapse

/-!
# Filtered avalanche realization and integral torsion

We use signed words modulo adjacent transpositions and repeated vertices.
The ambient module includes the empty word for the cone identity. The
ordinary chain complex cuts off the differential in degree zero.
-/

noncomputable section
open Finset
open scoped Classical
namespace Proofs.AvalancheRealization.AV_ASM
open AV_A1

universe u v
variable {X Y Z : Type*} {m : ℕ}

section Words
variable (R : Type v) [CommRing R]

abbrev Raw (X : Type*) := List X →₀ R

def word (l : List X) : Raw R X := Finsupp.single l 1

def extendWord {M : Type*} [AddCommGroup M] [Module R M] (f : List X → M) :
    Raw R X →ₗ[R] M := Finsupp.linearCombination R f

@[simp] theorem extend_word {M : Type*} [AddCommGroup M] [Module R M]
    (f : List X → M) (l : List X) : extendWord R f (word R l) = f l := by
  simp [extendWord, word]

def prepend (x : X) : Raw R X →ₗ[R] Raw R X :=
  extendWord R fun l => word R (x :: l)

@[simp] theorem prepend_word (x : X) (l : List X) :
    prepend R x (word R l) = word R (x :: l) := extend_word R _ _

/-- Orientation relations, also in the middle of a word. -/
inductive Rel (X : Type*) : Raw R X → Prop
  | double (x : X) (l : List X) : Rel X (word R (x :: x :: l))
  | swap (x y : X) (l : List X) : Rel X (word R (x :: y :: l) + word R (y :: x :: l))
  | left (x : X) {c : Raw R X} : Rel X c → Rel X (prepend R x c)

def relations (X : Type*) := Submodule.span R {c | Rel R X c}
abbrev Ambient (X : Type*) := Raw R X ⧸ relations R X

def simplex (l : List X) : Ambient R X := (relations R X).mkQ (word R l)

theorem rel_mem {c : Raw R X} (h : Rel R X c) : c ∈ relations R X :=
  Submodule.subset_span h

theorem rel_lift {M : Type*} [AddCommGroup M] [Module R M] (S : Submodule R M)
    (f : Raw R X →ₗ[R] M) (h : ∀ c, Rel R X c → f c ∈ S) :
    relations R X ≤ S.comap f := Submodule.span_le.mpr h

theorem prepend_mem (x : X) {c : Raw R X} (h : c ∈ relations R X) :
    prepend R x c ∈ relations R X :=
  rel_lift R _ (prepend R x) (fun _ e => rel_mem R (.left x e)) h

def cone (x : X) : Ambient R X →ₗ[R] Ambient R X :=
  (relations R X).mapQ _ (prepend R x) (fun _ => prepend_mem R x)

@[simp] theorem cone_simplex (x : X) (l : List X) :
    cone R x (simplex R l) = simplex R (x :: l) :=
  congrArg (relations R X).mkQ (prepend_word R x l)

theorem simplex_double (x : X) (l : List X) : simplex R (x :: x :: l) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (rel_mem R (.double x l))

theorem simplex_swap (x y : X) (l : List X) :
    simplex R (x :: y :: l) = -simplex R (y :: x :: l) := by
  apply eq_neg_of_add_eq_zero_left
  unfold simplex
  rw [← map_add]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (rel_mem R (.swap x y l))

theorem raw_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : Raw R X →ₗ[R] M}
    (h : ∀ l, f (word R l) = g (word R l)) : f = g := by
  ext l
  exact h l

theorem ambient_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : Ambient R X →ₗ[R] M}
    (h : ∀ l, f (simplex R l) = g (simplex R l)) : f = g := by
  have e : f.comp (relations R X).mkQ = g.comp (relations R X).mkQ := raw_ext R h
  exact LinearMap.ext fun z => by
    obtain ⟨c, rfl⟩ := (relations R X).mkQ_surjective z
    exact LinearMap.congr_fun e c

def deleteWord : List X → Raw R X
  | [] => 0
  | x :: l => word R l - prepend R x (deleteWord l)

def rawD : Raw R X →ₗ[R] Raw R X := extendWord R (deleteWord R)

@[simp] theorem rawD_cons (x : X) (c : Raw R X) :
    rawD R (prepend R x c) = c - prepend R x (rawD R c) := by
  have he : (rawD R).comp (prepend R x) =
      LinearMap.id - (prepend R x).comp (rawD R) := by
    apply raw_ext
    intro l
    simp [rawD, deleteWord]
  exact LinearMap.congr_fun he c

theorem rel_of_words (f : Raw R X →ₗ[R] Raw R X)
    (h : ∀ l, Rel R X (f (word R l))) (c : Raw R X) : f c ∈ relations R X := by
  have he : (relations R X).mkQ.comp f = 0 := by
    apply raw_ext
    intro l
    exact (Submodule.Quotient.mk_eq_zero _).mpr (rel_mem R (h l))
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun he c)

theorem rawD_rel (c : Raw R X) (h : Rel R X c) : rawD R c ∈ relations R X := by
  induction h with
  | double x l =>
    simp only [rawD, extend_word, deleteWord, map_sub, prepend_word, sub_sub_cancel]
    exact rel_of_words R ((prepend R x).comp (prepend R x))
      (fun k => by simp only [LinearMap.comp_apply, prepend_word]; exact .double x k) _
  | swap x y l =>
    simp only [rawD, map_add, extend_word, deleteWord, map_sub, prepend_word]
    have hr := rel_of_words R ((prepend R x).comp (prepend R y) +
      (prepend R y).comp (prepend R x)) (fun k => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, prepend_word]
        exact .swap x y k) (deleteWord R l)
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hr
    convert hr using 1
    abel
  | left x h ih =>
    rw [rawD_cons]
    exact Submodule.sub_mem _ (rel_mem R h) (prepend_mem R x ih)

def D : Ambient R X →ₗ[R] Ambient R X :=
  (relations R X).mapQ _ (rawD R) (rel_lift R _ _ (rawD_rel R))

@[simp] theorem D_nil : D R (simplex R ([] : List X)) = 0 := by
  change (relations R X).mkQ (rawD R (word R [])) = 0
  simp [rawD, deleteWord]

@[simp] theorem D_cons (x : X) (l : List X) :
    D R (simplex R (x :: l)) = simplex R l - cone R x (D R (simplex R l)) := by
  change (relations R X).mkQ (rawD R (word R (x :: l))) = _
  rw [show rawD R (word R (x :: l)) = word R l - prepend R x (rawD R (word R l)) by
    simp [rawD, deleteWord], map_sub]
  rfl

theorem D_cone (x : X) (c : Ambient R X) : D R (cone R x c) = c - cone R x (D R c) := by
  have e : (D R).comp (cone R x) = LinearMap.id - (cone R x).comp (D R) := by
    apply ambient_ext
    intro l
    simp
  exact LinearMap.congr_fun e c

@[simp] theorem D_sq (c : Ambient R X) : D R (D R c) = 0 := by
  have e : (D R).comp (D R) = (0 : Ambient R X →ₗ[R] Ambient R X) := by
    apply ambient_ext
    intro l
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    induction l with
    | nil => simp
    | cons x l ih => rw [D_cons, map_sub, D_cone, ih, map_zero, sub_zero, sub_self]
  exact LinearMap.congr_fun e c

def rawMap (f : X → Y) : Raw R X →ₗ[R] Raw R Y :=
  extendWord R fun l => word R (l.map f)

@[simp] theorem rawMap_prepend (f : X → Y) (x : X) (c : Raw R X) :
    rawMap R f (prepend R x c) = prepend R (f x) (rawMap R f c) := by
  have e : (rawMap R f).comp (prepend R x) = (prepend R (f x)).comp (rawMap R f) := by
    apply raw_ext
    intro l
    simp [rawMap]
  exact LinearMap.congr_fun e c

def chainMap (f : X → Y) : Ambient R X →ₗ[R] Ambient R Y :=
  (relations R X).mapQ _ (rawMap R f) (by
    apply rel_lift
    intro c h
    induction h with
    | double x l =>
      simp only [rawMap, extend_word, List.map_cons]
      exact rel_mem R (.double _ _)
    | swap x y l =>
      simp only [rawMap, map_add, extend_word, List.map_cons]
      exact rel_mem R (.swap _ _ _)
    | left x h ih => rw [rawMap_prepend]; exact prepend_mem R _ ih)

@[simp] theorem chainMap_simplex (f : X → Y) (l : List X) :
    chainMap R f (simplex R l) = simplex R (l.map f) :=
  congrArg (relations R Y).mkQ (extend_word R (fun k => word R (k.map f)) l)

@[simp] theorem chainMap_cone (f : X → Y) (x : X) (c : Ambient R X) :
    chainMap R f (cone R x c) = cone R (f x) (chainMap R f c) := by
  have e : (chainMap R f).comp (cone R x) = (cone R (f x)).comp (chainMap R f) := by
    apply ambient_ext
    intro l
    simp
  exact LinearMap.congr_fun e c

theorem D_map (f : X → Y) (c : Ambient R X) :
    D R (chainMap R f c) = chainMap R f (D R c) := by
  have e : (D R).comp (chainMap R f) = (chainMap R f).comp (D R) := by
    apply ambient_ext
    intro l
    simp only [LinearMap.comp_apply]
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [chainMap_simplex, List.map_cons, D_cons, D_cons, map_sub, chainMap_cone, ← ih,
        chainMap_simplex]
  exact LinearMap.congr_fun e c

@[simp] theorem chainMap_id (c : Ambient R X) : chainMap R id c = c := by
  have e : chainMap R (@id X) = LinearMap.id := by
    apply ambient_ext
    intro l
    simp
  rw [e]; rfl

theorem chainMap_comp (g : Y → Z) (f : X → Y) (c : Ambient R X) :
    chainMap R (g ∘ f) c = chainMap R g (chainMap R f c) := by
  have e : chainMap R (g ∘ f) = (chainMap R g).comp (chainMap R f) := by
    apply ambient_ext
    intro l
    simp
  exact LinearMap.congr_fun e c

end Words

section Chains
variable (R : Type v) [CommRing R] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  {K : Faces X} {L : Faces Y} {M : Faces Z}

/-- Number of letters, so that the empty word has grade zero. -/
def grade (K : Faces X) (n : ℕ) : Submodule R (Ambient R X) :=
  Submodule.span R {c | ∃ l : List X, l.length = n ∧ l.toFinset ∈ K ∧ simplex R l = c}

theorem simplex_mem {n : ℕ} {l : List X} (hl : l.length = n) (h : l.toFinset ∈ K) :
    simplex R l ∈ grade R K n := Submodule.subset_span ⟨l, hl, h, rfl⟩

theorem grade_le {n : ℕ} {S : Submodule R (Ambient R X)}
    (h : ∀ l : List X, l.length = n → l.toFinset ∈ K → simplex R l ∈ S) :
    grade R K n ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, hl, hk, rfl⟩
  exact h l hl hk

theorem D_word_mem {l : List X} (hk : IsComplex K) (h : l.toFinset ∈ K) :
    D R (simplex R l) ∈ grade R K (l.length - 1) := by
  induction l generalizing K with
  | nil => simp
  | cons x l ih =>
    rw [D_cons, List.length_cons, Nat.add_sub_cancel]
    rw [List.toFinset_cons] at h
    refine Submodule.sub_mem _ (simplex_mem R rfl (hk.2 (subset_insert _ _) h)) ?_
    by_cases he : l = []
    · subst l; simp
    let S : Faces X := K.filter fun τ => insert x τ ∈ K
    have hs : IsComplex S := by
      refine ⟨mem_filter.mpr ⟨hk.1, hk.2 (insert_subset_insert x (empty_subset _)) h⟩, ?_⟩
      intro τ σ ha hb
      exact mem_filter.mpr ⟨hk.2 ha (mem_filter.mp hb).1,
        hk.2 (insert_subset_insert x ha) (mem_filter.mp hb).2⟩
    have e : grade R S (l.length - 1) ≤ (grade R K l.length).comap (cone R x) := by
      apply grade_le
      intro k hl hf
      rw [Submodule.mem_comap, cone_simplex]
      exact simplex_mem R (by simp; have := List.length_pos_iff.mpr he; omega)
        (by rw [List.toFinset_cons]; exact (mem_filter.mp hf).2)
    exact e (ih hs (mem_filter.mpr ⟨hk.2 (subset_insert _ _) h, h⟩))

abbrev C (K : Faces X) (j : ℕ) := grade R K (j + 1)

def boundary (j : ℕ) : Ambient R X →ₗ[R] Ambient R X :=
  if j = 0 then 0 else D R

omit [DecidableEq X] in
@[simp] theorem boundary_succ (j : ℕ) :
    boundary R (X := X) (j+1) = D R := by simp [boundary]

theorem boundary_mem (hk : IsComplex K) (j : ℕ) {c : Ambient R X}
    (hc : c ∈ C R K (j+1)) : boundary R (j+1) c ∈ C R K j := by
  rw [boundary_succ]
  suffices C R K (j+1) ≤ (C R K j).comap (D R) from this hc
  apply grade_le
  intro l hl hf
  simpa only [Submodule.mem_comap, hl, Nat.add_sub_cancel] using D_word_mem R hk hf

omit [DecidableEq X] in
theorem boundary_sq (j : ℕ) (c : Ambient R X) :
    boundary R j (boundary R (j+1) c) = 0 := by
  cases j <;> simp [boundary, D_sq]

def cycles (K : Faces X) (j : ℕ) := C R K j ⊓ LinearMap.ker (boundary R j)
def boundaries (K : Faces X) (j : ℕ) := (C R K (j+1)).map (D R)

theorem boundaries_le (hk : IsComplex K) (j : ℕ) : boundaries R K j ≤ cycles R K j := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨by change D R c ∈ C R K j; simpa only [boundary_succ] using boundary_mem R hk j hc,
    LinearMap.mem_ker.mpr (by simpa only [boundary_succ] using boundary_sq R j c)⟩

def Bsub (K : Faces X) (j : ℕ) :=
  (boundaries R K j).comap (cycles R K j).subtype

abbrev H (K : Faces X) (j : ℕ) := ↥(cycles R K j) ⧸ Bsub R K j

/-- The ordinary differential restricted to the simplex spans. At j = 0
this is the zero map (the target index is truncated at zero). -/
def d (hk : IsComplex K) (j : ℕ) : C R K j →ₗ[R] C R K (j-1) :=
  ((boundary R j).comp (C R K j).subtype).codRestrict _ (by
    intro c
    cases j with
    | zero => simp [boundary]
    | succ j => exact boundary_mem R hk j c.property)

theorem d_sq (hk : IsComplex K) (j : ℕ) (c : C R K (j+1)) :
    d R hk j (d R hk (j+1) c) = 0 := Subtype.ext (boundary_sq R j c.val)

theorem cycles_eq_ker (hk : IsComplex K) (j : ℕ) :
    cycles R K j = (LinearMap.ker (d R hk j)).map (C R K j).subtype := by
  ext c
  constructor
  · rintro ⟨hc, he⟩
    exact ⟨⟨c, hc⟩, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp he)), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hz))⟩

theorem boundaries_eq_range (hk : IsComplex K) (j : ℕ) :
    boundaries R K j = (LinearMap.range (d R hk (j+1))).map (C R K j).subtype := by
  ext c
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨⟨z, hz⟩, rfl⟩, ?_⟩
    change boundary R (j+1) z = D R z
    rw [boundary_succ]
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨z.val, z.property, ?_⟩
    change D R z.val = boundary R (j+1) z.val
    rw [boundary_succ]

def Simplicial (K : Faces X) (L : Faces Y) (f : X → Y) :=
  ∀ τ ∈ K, τ.image f ∈ L

theorem inclusion {K' : Faces X} (h : K ⊆ K') : Simplicial K K' id := by
  intro τ ht
  simpa using h ht

omit [DecidableEq X] in
theorem Simplicial.comp {f : X → Y} {g : Y → Z} (hg : Simplicial L M g)
    (hf : Simplicial K L f) : Simplicial K M (g ∘ f) := by
  intro τ ht
  rw [← image_image]
  exact hg _ (hf _ ht)

theorem support_map (f : X → Y) (l : List X) :
    (l.map f).toFinset = l.toFinset.image f := by ext; simp

theorem map_grade {f : X → Y} (h : Simplicial K L f) (n : ℕ) :
    grade R K n ≤ (grade R L n).comap (chainMap R f) := by
  apply grade_le
  intro l hl hf
  rw [Submodule.mem_comap, chainMap_simplex]
  exact simplex_mem R (by simpa) (by rw [support_map]; exact h _ hf)

def simplicialChainMap {f : X → Y} (hf : Simplicial K L f) (j : ℕ) :
    C R K j →ₗ[R] C R L j :=
  ((chainMap R f).comp (C R K j).subtype).codRestrict _ (fun c => map_grade R hf _ c.property)

theorem d_natural {f : X → Y} (hf : Simplicial K L f) (hk : IsComplex K) (hl : IsComplex L)
    (j : ℕ) (c : C R K j) :
    d R hl j (simplicialChainMap R hf j c) =
      simplicialChainMap R hf (j-1) (d R hk j c) := by
  apply Subtype.ext
  change boundary R j (chainMap R f c.val) = chainMap R f (boundary R j c.val)
  cases j with
  | zero => simp [boundary]
  | succ j => rw [boundary_succ, boundary_succ, D_map]

theorem map_cycles {f : X → Y} (h : Simplicial K L f) (j : ℕ) :
    cycles R K j ≤ (cycles R L j).comap (chainMap R f) := by
  rintro c ⟨hc, he⟩
  refine ⟨map_grade R h _ hc, LinearMap.mem_ker.mpr ?_⟩
  replace he := LinearMap.mem_ker.mp he
  cases j with
  | zero => simp [boundary]
  | succ j => rw [boundary_succ] at he ⊢; rw [D_map, he, map_zero]

def cycleMap {f : X → Y} (h : Simplicial K L f) (j : ℕ) :
    cycles R K j →ₗ[R] cycles R L j :=
  ((chainMap R f).comp (cycles R K j).subtype).codRestrict _ (fun x => map_cycles R h j x.2)

def hMap {f : X → Y} (h : Simplicial K L f) (j : ℕ) : H R K j →ₗ[R] H R L j :=
  (Bsub R K j).mapQ _ (cycleMap R h j) (by
    intro c hc
    change c.val ∈ boundaries R K j at hc
    change chainMap R f c.val ∈ boundaries R L j
    obtain ⟨z, hz, e⟩ := hc
    exact ⟨_, map_grade R h _ hz, (D_map R f z).trans (congrArg (chainMap R f) e)⟩)

@[simp] theorem hMap_mk {f : X → Y} (h : Simplicial K L f) (j : ℕ) (z : cycles R K j) :
    hMap R h j ((Bsub R K j).mkQ z) = (Bsub R L j).mkQ (cycleMap R h j z) := rfl

theorem hMap_comp {f : X → Y} {g : Y → Z} (hg : Simplicial L M g)
    (hf : Simplicial K L f) (j : ℕ) (z : H R K j) :
    hMap R (hg.comp hf) j z = hMap R hg j (hMap R hf j z) := by
  obtain ⟨a, rfl⟩ := (Bsub R K j).mkQ_surjective z
  simp only [hMap_mk]
  exact congrArg (Bsub R M j).mkQ (Subtype.ext (chainMap_comp R g f a.val))

theorem hMap_id (K : Faces X) (j : ℕ) (z : H R K j) :
    hMap R (inclusion (Subset.refl K)) j z = z := by
  obtain ⟨a, rfl⟩ := (Bsub R K j).mkQ_surjective z
  rw [hMap_mk]
  exact congrArg (Bsub R K j).mkQ (Subtype.ext (chainMap_id R a.val))

end Chains

/-! ## Contiguity

Change one vertex at a time. If only x changes, cone the difference
of the two images to g(x). On faces missing x the difference vanishes.
This construction respects the orientation quotient even for maps
which identify vertices.
-/

section Homotopy
variable (R : Type v) [CommRing R] [DecidableEq X] [DecidableEq Y]
  {K : Faces X} {L : Faces Y} {f g : X → Y}

def Contiguous (K : Faces X) (L : Faces Y) (f g : X → Y) : Prop :=
  ∀ τ ∈ K, τ.image f ∪ τ.image g ∈ L

def ChainHomotopic (K : Faces X) (L : Faces Y) (f g : X → Y) : Prop :=
  ∃ P : Ambient R X →ₗ[R] Ambient R Y,
    (∀ j, C R K j ≤ (C R L (j+1)).comap P) ∧
    ∀ j, ∀ c ∈ C R K j, D R (P c) + P (boundary R j c) = chainMap R f c - chainMap R g c

theorem single_change (hl : IsComplex L) (h : Contiguous K L f g)
    (x : X) (he : ∀ a, a ≠ x → f a = g a) : ChainHomotopic R K L f g := by
  let P := (cone R (g x)).comp (chainMap R f - chainMap R g)
  have hp (c : Ambient R X) : P c = cone R (g x) (chainMap R f c - chainMap R g c) := rfl
  refine ⟨P, ?_, ?_⟩
  · intro j
    apply grade_le
    intro l hn hs
    rw [Submodule.mem_comap, hp, chainMap_simplex, chainMap_simplex]
    by_cases hx : x ∈ l.toFinset
    · rw [map_sub, cone_simplex, cone_simplex]
      have hm := mem_image_of_mem g hx
      refine Submodule.sub_mem _ (simplex_mem R (by simp [hn]) ?_)
        (simplex_mem R (by simp [hn]) ?_)
      · rw [List.toFinset_cons, support_map]
        exact hl.2 (insert_subset_iff.mpr ⟨mem_union_right _ hm, subset_union_left⟩) (h _ hs)
      · rw [List.toFinset_cons, support_map]
        exact hl.2 (insert_subset_iff.mpr ⟨mem_union_right _ hm, subset_union_right⟩) (h _ hs)
    · have e : l.map f = l.map g :=
        List.map_congr_left fun a ha => he a (by rintro rfl; exact hx (List.mem_toFinset.mpr ha))
      rw [e, sub_self, map_zero]
      exact Submodule.zero_mem _
  · intro j c hc
    have eq : P (boundary R j c) = P (D R c) := by
      cases j with
      | succ j => rw [boundary_succ]
      | zero =>
        have hz : C R K 0 ≤ LinearMap.ker (P.comp (D R)) := by
          apply grade_le
          intro l hn _
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hn
          rw [LinearMap.mem_ker, LinearMap.comp_apply, hp]
          simp
        have h0 := LinearMap.mem_ker.mp (hz hc)
        simp only [LinearMap.comp_apply] at h0
        simp [boundary, h0]
    rw [eq, hp, hp, D_cone, map_sub, D_map, D_map, sub_add_cancel]

omit [DecidableEq Y] in
theorem agree_on_vertices (he : ∀ x ∈ vertices K, f x = g x) (j : ℕ)
    {c : Ambient R X} (hc : c ∈ C R K j) : chainMap R f c = chainMap R g c := by
  have hz : C R K j ≤ LinearMap.ker (chainMap R f - chainMap R g) := by
    apply grade_le
    intro l _ hl
    have e : l.map f = l.map g := List.map_congr_left fun a ha =>
      he a (mem_biUnion.mpr ⟨_, hl, List.mem_toFinset.mpr ha⟩)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, chainMap_simplex, chainMap_simplex, e, sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hz hc))

theorem contiguous_chainHomotopic (hl : IsComplex L)
    (h : Contiguous K L f g) : ChainHomotopic R K L f g := by
  suffices ∀ S : Finset X, (∀ x ∈ vertices K, x ∉ S → f x = g x) → ChainHomotopic R K L f g from
    this (vertices K) (fun _ hx hn => (hn hx).elim)
  intro S
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro he
    have e : ∀ x ∈ vertices K, f x = g x := fun x hx => he x hx (notMem_empty _)
    refine ⟨0, ?_, fun j c hc => by simp [agree_on_vertices R e j hc]⟩
    intro j c _
    rw [Submodule.mem_comap, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | @insert x S hx ih =>
    intro he
    let k (a : X) := if a = x then g a else f a
    have hsub (τ : Finset X) : τ.image k ⊆ τ.image f ∪ τ.image g := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      unfold k
      split
      · exact mem_union_right _ (mem_image_of_mem g ha)
      · exact mem_union_left _ (mem_image_of_mem f ha)
    have h₁ : Contiguous K L f k :=
      fun τ ht => hl.2 (union_subset subset_union_left (hsub τ)) (h τ ht)
    have h₂ : Contiguous K L k g :=
      fun τ ht => hl.2 (union_subset (hsub τ) subset_union_right) (h τ ht)
    obtain ⟨P, hP, eP⟩ := single_change R hl h₁ x (by intro a ha; simp [k, ha])
    obtain ⟨Q, hQ, eQ⟩ := ih h₂ (by
      intro a hav ha
      by_cases e : a = x
      · simp [k, e]
      · simpa only [k, ite_eq_right e] using he a hav (by simp [ha, e]))
    refine ⟨P + Q, fun j c hc => (C R L (j+1)).add_mem (hP j hc) (hQ j hc), ?_⟩
    intro j c hc
    simp only [LinearMap.add_apply, map_add]
    rw [add_add_add_comm, eP j c hc, eQ j c hc]
    abel

theorem hMap_eq_of_homotopic (hf : Simplicial K L f) (hg : Simplicial K L g)
    (h : ChainHomotopic R K L f g) (j : ℕ) : hMap R hf j = hMap R hg j := by
  obtain ⟨P, hP, eP⟩ := h
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := (Bsub R K j).mkQ_surjective z
  rw [hMap_mk, hMap_mk]
  apply (Submodule.Quotient.eq _).mpr
  change chainMap R f c.val - chainMap R g c.val ∈ boundaries R L j
  have e := eP j c.val c.property.1
  rw [LinearMap.mem_ker.mp c.property.2, map_zero, add_zero] at e
  exact ⟨_, hP j c.property.1, e⟩

theorem hMap_contiguous (hl : IsComplex L)
    (hf : Simplicial K L f) (hg : Simplicial K L g) (h : Contiguous K L f g)
    (j : ℕ) : hMap R hf j = hMap R hg j :=
  hMap_eq_of_homotopic R hf hg (contiguous_chainHomotopic R hl h) j

end Homotopy

/-! ## Retractions and their naturality -/

section Comparison
variable [DecidableEq X] [DecidableEq Y]
  {L : Faces X} {K : Faces Y} {i : Y → X} {p : X → Y}

/-- The target may have its own vertex type. -/
structure Comparison (L : Faces X) (K : Faces Y) (i : Y → X) (p : X → Y) : Prop where
  source : IsComplex L
  target : IsComplex K
  inc : Simplicial K L i
  proj : Simplicial L K p
  section_eq : ∀ τ ∈ K, ∀ x ∈ τ, p (i x) = x
  homotopy : Contiguous L L id (i ∘ p)

variable (R : Type v) [CommRing R]

def Comparison.iso (h : Comparison L K i p) (j : ℕ) : H R L j ≃ₗ[R] H R K j :=
  LinearEquiv.ofLinearMap (hMap R h.proj j) (hMap R h.inc j) (by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, ← hMap_comp]
    have hc : Contiguous K K id (p ∘ i) := by
      intro τ ht
      have e : τ.image (p ∘ i) = τ.image id := image_congr (fun x hx => h.section_eq τ ht x hx)
      simpa only [e, image_id, union_idempotent] using ht
    rw [← hMap_contiguous R h.target (inclusion (Subset.refl K))
      (h.proj.comp h.inc) hc j]
    exact hMap_id R _ _ _) (by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, ← hMap_comp, ← hMap_contiguous R h.source
      (inclusion (Subset.refl L)) (h.inc.comp h.proj) h.homotopy j]
    exact hMap_id R _ _ _)

theorem retraction_iso [Fintype X] {K' : Faces X} (hl : IsComplex L) (hk : IsComplex K')
    {q : X → X} (h : Retraction L K' q) (j : ℕ) :
    ∃ e : H R L j ≃ₗ[R] H R K' j, e.toLinearMap = hMap R (show Simplicial L K' q from
      h.simplicial) j ∧ e.symm.toLinearMap = hMap R (inclusion h.inclusion) j := by
  have hc : Comparison L K' id q :=
    ⟨hl, hk, inclusion h.inclusion, h.simplicial, h.fixes, by
      intro τ ht
      simpa only [image_id, Function.id_comp] using h.contiguous τ ht⟩
  exact ⟨hc.iso R j, rfl, rfl⟩

theorem natural_square {L' : Faces X} {K' : Faces Y}
    (a : L ⊆ L') (b : K ⊆ K') (h : Simplicial L K p) (h' : Simplicial L' K' p)
    (j : ℕ) (z : H R L j) :
    hMap R h' j (hMap R (inclusion a) j z) = hMap R (inclusion b) j (hMap R h j z) := by
  rw [← hMap_comp, ← hMap_comp]

variable {I : Type*} [Preorder I]

/-- Both directions are the maps induced by the same two vertex functions
at every stage. The last two fields cover every pair of comparable indices. -/
def NaturalIso (A : I → Faces X) (K : I → Faces Y) (i : Y → X) (p : X → Y)
    (h : ∀ t, Comparison (A t) (K t) i p) (j : ℕ) : Prop :=
  ∃ e : ∀ t, H R (A t) j ≃ₗ[R] H R (K t) j,
    (∀ t, (e t).toLinearMap = hMap R (h t).proj j) ∧
    (∀ t, (e t).symm.toLinearMap = hMap R (h t).inc j) ∧
    ∀ r s, r ≤ s → ∀ (a : A r ⊆ A s) (b : K r ⊆ K s),
      (∀ z, e s (hMap R (inclusion a) j z) = hMap R (inclusion b) j (e r z)) ∧
      (∀ z, (e s).symm (hMap R (inclusion b) j z) = hMap R (inclusion a) j ((e r).symm z))

theorem comparisons_natural (A : I → Faces X) (K : I → Faces Y)
    (h : ∀ t, Comparison (A t) (K t) i p) (j : ℕ) : NaturalIso R A K i p h j := by
  refine ⟨fun t => (h t).iso R j, fun _ => rfl, fun _ => rfl, ?_⟩
  intro r s _ a b
  exact ⟨natural_square R a b (h r).proj (h s).proj j,
    natural_square R b a (h r).inc (h s).inc j⟩

variable [Fintype X]

theorem compare_copy [Nonempty Y] {q : X → X} {U : Finset X}
    (hi : Function.Injective i) (hk : IsComplex K)
    (h : PrefixResult L (copyFaces i K) U q) :
    Comparison L K i (Function.invFun i ∘ q) := by
  have left := Function.leftInverse_invFun hi
  have right (τ : Finset X) (ht : τ ∈ L) :
      τ.image (i ∘ Function.invFun i ∘ q) = τ.image q := by
    rw [← image_image, ← image_image]
    obtain ⟨σ, _, e⟩ := mem_copyFaces.mp (h.retraction.simplicial τ ht)
    have ei : (σ.image i).image (Function.invFun i) = σ := by rw [image_image, left.id, image_id]
    rw [← e, ei]
  refine ⟨h.complex, hk, fun τ ht => h.retraction.inclusion
    (mem_copyFaces.mpr ⟨τ, ht, rfl⟩), ?_, ?_, ?_⟩
  · intro τ ht
    obtain ⟨σ, hs, e⟩ := mem_copyFaces.mp (h.retraction.simplicial τ ht)
    rw [← image_image, ← e, image_image, left.id, image_id]
    exact hs
  · intro τ ht x hx
    have e := h.retraction.fixes _ (mem_copyFaces.mpr ⟨τ, ht, rfl⟩) _ (mem_image_of_mem i hx)
    exact (congrArg (Function.invFun i) e).trans (left x)
  · intro τ ht
    rw [image_id, right τ ht]
    exact h.retraction.contiguous τ ht

/-- A single ambient retraction and relative homotopy restrict to all
stages. The comparisons and isomorphisms use the original targets. -/
structure Diagram (A : I → Faces X) (K : I → Faces Y) (i : Y → X) (U : Finset X) : Prop where
  monoA : Monotone A
  monoK : Monotone K
  embedding : Function.Injective i
  simultaneous : ∃ (q : X → X) (p : X → Y),
    (∀ t, PrefixResult (A t) (copyFaces i (K t)) U q) ∧
    (∀ t, ∀ x ∈ vertices (A t), i (p x) = q x) ∧
    ∃ h : ∀ t, Comparison (A t) (K t) i p,
      ∀ (S : Type v) [CommRing S] (j : ℕ), NaturalIso S A K i p h j

theorem diagram_of_prefix [Nonempty Y] {A : I → Faces X} {K : I → Faces Y}
    {U : Finset X} {q : X → X} (ha : Monotone A) (hb : Monotone K)
    (hi : Function.Injective i) (hk : ∀ t, IsComplex (K t))
    (h : ∀ t, PrefixResult (A t) (copyFaces i (K t)) U q) :
    Diagram.{v} A K i U := by
  let hc := fun t => compare_copy hi (hk t) (h t)
  refine ⟨ha, hb, hi, q, _, h, ?_, hc, fun S _ j => comparisons_natural S A K hc j⟩
  intro t x hx
  obtain ⟨τ, ht, hx⟩ := mem_biUnion.mp hx
  obtain ⟨σ, _, e⟩ := mem_copyFaces.mp ((h t).retraction.simplicial τ ht)
  have hx' : q x ∈ σ.image i := e.symm ▸ mem_image_of_mem q hx
  obtain ⟨y, _, hy⟩ := mem_image.mp hx'
  change i (Function.invFun i (q x)) = q x
  rw [← hy, Function.leftInverse_invFun hi y]

end Comparison

/-! ## Theorem 3.1 and Corollary 3.2 -/

section Filtered
variable [Fintype X] [DecidableEq X] {ℓ : ℕ}

abbrev stage (F : Fin m → Finset X) (r : ℕ) :=
  (tree F).avalanchePrefix (initial F) r

def Filtered (F : Fin m → Finset X) : Prop :=
  OrderedRealization F ∧
  Diagram.{v} (fun r : Fin m => stage F r) (fun r => generated F r.val)
    (base F) (distinguished F)

theorem av_thm_filtered (F : Fin m → Finset X) (hm : 0 < m)
    (hn : ∀ t, (F t).Nonempty) : Filtered.{v} F := by
  have ho := ordered_realization F hm hn
  obtain ⟨_, q, _, hp⟩ := ho.filtered
  obtain ⟨x, _⟩ := hn ⟨0, hm⟩
  let : Nonempty X := ⟨x⟩
  refine ⟨ho, diagram_of_prefix (q := q) (fun _ _ h => Digraph.prefix_mono _ _ h)
    (fun _ _ h => generated_mono F h) (base_injective F) (fun _ => generated_complex F hm _) ?_⟩
  intro t
  rw [← copy_generated]
  exact hp _ t.isLt

omit [Fintype X] in
/-- The block ending at t_i contains precisely the allowed nonempty
faces of stage i, with repetitions. Using a common block length also
handles stages introducing no new face. -/
theorem sample_blocks (K : Fin (ℓ+1) → Faces X) (hm : Monotone K)
    (hk : ∀ i, IsComplex (K i)) (hv : (vertices (K 0)).Nonempty) :
    ∃ (n : ℕ) (F : Fin n → Finset X) (t : Fin (ℓ+1) → Fin n),
      0 < n ∧ (∀ r, (F r).Nonempty) ∧ StrictMono t ∧
      ∀ i σ, σ ∈ K i ↔ ∃ r ≤ t i, σ ⊆ F r := by
  obtain ⟨x, hx⟩ := hv
  obtain ⟨σ, hs, hx⟩ := mem_biUnion.mp hx
  have hbase (i : Fin (ℓ+1)) : {x} ∈ K i :=
    hm (Fin.zero_le i) ((hk 0).2 (singleton_subset_iff.mpr hx) hs)
  let U := K (Fin.last ℓ)
  let b := U.card
  have hb : 0 < b := card_pos.mpr ⟨_, hbase _⟩
  let e := U.equivFin.symm
  let f (i : Fin (ℓ+1)) (j : Fin b) : Finset X :=
    if (e j).val ∈ K i ∧ (e j).val.Nonempty then (e j).val else {x}
  let F (r : Fin ((ℓ+1)*b)) := f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  let last : Fin b := ⟨b-1, by omega⟩
  let t (i : Fin (ℓ+1)) := finProdFinEquiv (i, last)
  have block (i k : Fin (ℓ+1)) (j : Fin b) :
      finProdFinEquiv (k, j) ≤ t i ↔ k ≤ i := by
    simp only [t, Fin.le_def, finProdFinEquiv_apply_val, last]
    constructor
    · intro h
      by_contra! hki
      have he := Nat.mul_le_mul_left b hki
      rw [Nat.mul_succ] at he
      omega
    · intro hki
      have := Nat.mul_le_mul_left b hki
      omega
  refine ⟨_, F, t, Nat.mul_pos (Nat.succ_pos _) hb, ?_, ?_, ?_⟩
  · intro r
    unfold F f
    split
    · exact ‹_ ∧ _›.2
    · exact singleton_nonempty _
  · intro i k hik
    exact lt_of_not_ge fun h => hik.not_ge ((block i k last).mp h)
  · intro i τ
    constructor
    · intro hτ
      have hu : τ ∈ U := hm (Fin.le_last i) hτ
      obtain ⟨j, hj⟩ := e.surjective ⟨τ, hu⟩
      refine ⟨finProdFinEquiv (i, j), (block i i j).mpr le_rfl, ?_⟩
      simp only [F, Equiv.symm_apply_apply, f, hj, hτ, true_and]
      split
      · exact Subset.rfl
      · rename_i he
        rw [not_nonempty_iff_eq_empty.mp he]
        exact empty_subset _
    · rintro ⟨r, hr, hτ⟩
      obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective r
      refine (hk i).2 hτ (hm ((block i k j).mp hr) ?_)
      simp only [F, Equiv.symm_apply_apply, f]
      split
      · exact ‹_ ∧ _›.1
      · exact hbase k

def Sampled (K : Fin (ℓ+1) → Faces X) : Prop :=
  ∃ (n : ℕ) (F : Fin n → Finset X) (t : Fin (ℓ+1) → Fin n),
    StrictMono t ∧ OrderedRealization F ∧ (∀ i, generated F (t i) = K i) ∧
    Diagram.{v} (fun i => stage F (t i)) K (base F) (distinguished F)

theorem av_cor_filtration (K : Fin (ℓ+1) → Faces X) (hm : Monotone K)
    (hk : ∀ i, IsComplex (K i)) (hv : (vertices (K 0)).Nonempty) : Sampled.{v} K := by
  obtain ⟨n, F, t, hn, hf, ht, he⟩ := sample_blocks K hm hk hv
  have eq (i) : generated F (t i) = K i := by
    ext τ
    rw [mem_generated, he]
    rfl
  obtain ⟨x, _⟩ := hf ⟨0, hn⟩
  let : Nonempty X := ⟨x⟩
  have ho := ordered_realization F hn hf
  obtain ⟨_, q, _, hp⟩ := ho.filtered
  refine ⟨n, F, t, ht, ho, eq, diagram_of_prefix (q := q)
    (fun _ _ h => Digraph.prefix_mono _ _ (ht.monotone h)) hm (base_injective F) hk ?_⟩
  intro i
  rw [← eq i, ← copy_generated]
  exact hp _ (t i).isLt

end Filtered

/-! ## Cost and optimal facet order -/

section Cost
variable [Fintype X] [DecidableEq X] (F : Fin m → Finset X)

def SizeBound (d : ℕ) : Prop :=
  Fintype.card (Node F) ≤ 1 + Fintype.card X + (d+1) * m * (m-1) / 2 ∧
  (tree F).underlying.edgeFinset.card = Fintype.card (Node F) - 1 ∧
  (∑ x, (tree F).outdeg x) = Fintype.card (Node F) - 1

omit [DecidableEq X] in
theorem size_bound (d : ℕ) (hs : ∀ t, (F t).card ≤ d+1) : SizeBound F d := by
  constructor
  · rw [vertex_count]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ t : Fin m, (d+1) * t.val := by
        apply sum_le_sum
        intro t _
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (hs t)
      _ = _ := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun t => t),
          mul_assoc (d+1) m, ← sum_range_id_mul_two, ← mul_assoc, Nat.mul_div_cancel]
        decide
  · refine ⟨Nat.eq_sub_of_add_eq (tree_directed F).tree.card_edgeFinset, ?_⟩
    have deg (x : Node F) : (tree F).outdeg x = if x ≠ none then 1 else 0 := by
      split
      · exact (tree_directed F).unit x ‹_›
      · rename_i h
        rw [not_ne_iff.mp h, (tree_directed F).root]
    simp only [deg, ← card_filter]
    rw [show univ.filter (fun x : Node F => x ≠ none) = univ.erase none by ext; simp,
      card_erase_of_mem (mem_univ _), card_univ]

theorem stable_iff (hn : ∀ t, (F t).Nonempty) (r : ℕ) :
    (tree F).Stable ((tree F).config (initial F) r) ↔ m ≤ r := by
  refine ⟨fun h => ?_, stable_from F⟩
  by_contra! hr
  let t : Fin m := ⟨r, hr⟩
  obtain ⟨x,hx⟩ := hn t
  exact (show ((tree F).sigma (initial F) r).Nonempty from
    ⟨base F x, (base_fires F t x).mpr hx⟩).ne_empty h

def Descending : Prop := Antitone fun t => (F t).card

def Optimal : Prop :=
  ∀ σ : Equiv.Perm (Fin m),
    Fintype.card (Node F) ≤ Fintype.card (Node (F ∘ σ)) ∧
    (∑ x, initial F x) = ∑ x, initial (F ∘ σ) x ∧
    OrderedRealization (F ∘ σ)

theorem optimal_of_descending (hm : 0 < m) (hn : ∀ t, (F t).Nonempty)
    (hd : Descending F) : Optimal F := by
  intro σ
  refine ⟨?_, ?_, ordered_realization _ hm (fun t => hn (σ t))⟩
  · rw [vertex_count, vertex_count]
    exact Nat.add_le_add_left ((show Monotone (fun i : Fin m => i.val) from
      fun _ _ h => h).antivary hd |>.sum_mul_le_sum_mul_comp_perm (σ := σ)) _
  · rw [grain_count, grain_count]
    exact (Equiv.sum_comp σ (fun t => (F t).card)).symm

/-- Explicitly compare any two permutations of the original indexing. -/
theorem compare_orders (hm : 0 < m) (hn : ∀ t, (F t).Nonempty) (σ τ : Equiv.Perm (Fin m))
    (hd : Descending (F ∘ σ)) :
    Fintype.card (Node (F ∘ σ)) ≤ Fintype.card (Node (F ∘ τ)) := by
  have he : (F ∘ σ) ∘ (τ.trans σ.symm) = F ∘ τ := by funext t; simp
  have h := (optimal_of_descending (F ∘ σ) hm (fun t => hn (σ t)) hd (τ.trans σ.symm)).1
  rw [he] at h
  exact h

def OrderingResult : Prop :=
  OrderedRealization F ∧ (∀ d, (∀ t, (F t).card ≤ d+1) → SizeBound F d) ∧
  (∀ σ : Equiv.Perm (Fin m),
    (∑ x, initial (F ∘ σ) x) = ∑ x, initial F x) ∧
  (∀ (σ : Equiv.Perm (Fin m)) (r : ℕ),
    (tree (F ∘ σ)).Stable ((tree (F ∘ σ)).config (initial (F ∘ σ)) r) ↔ m ≤ r) ∧
  (∀ σ τ : Equiv.Perm (Fin m), Descending (F ∘ σ) →
    Fintype.card (Node (F ∘ σ)) ≤ Fintype.card (Node (F ∘ τ))) ∧
  ∃ σ : Equiv.Perm (Fin m), Descending (F ∘ σ) ∧ Optimal (F ∘ σ)

theorem av_prop_order (hm : 0 < m) (hn : ∀ t, (F t).Nonempty) : OrderingResult F := by
  let a (t : Fin m) : ℕᵒᵈ := OrderDual.toDual (F t).card
  have hd : Descending (F ∘ Tuple.sort a) := fun _ _ h => Tuple.monotone_sort a h
  exact ⟨ordered_realization F hm hn, size_bound F,
    fun σ => by rw [grain_count, grain_count]; exact Equiv.sum_comp σ (fun t => (F t).card),
    fun σ => stable_iff _ (fun t => hn (σ t)), compare_orders F hm hn,
    Tuple.sort a, hd, optimal_of_descending _ hm (fun t => hn _) hd⟩

end Cost

/-! ## Integral edge calculus

A skew edge weight extends over the orientation quotient. The same
construction below is used for integer coordinates and for parity.
-/

section Edge
variable {M : Type*} [AddCommGroup M]

def evalEdge (f : X → X → M) : List X → M
  | [x,y] => f x y
  | _ => 0

theorem eval_rel (f : X → X → M) (hd : ∀ x, f x x = 0) (hs : ∀ x y, f x y = -f y x)
    {c : Raw ℤ X} (h : Rel ℤ X c) (p : List X) :
    extendWord ℤ (fun l => evalEdge f (p ++ l)) c = 0 := by
  induction h generalizing p with
  | double x l =>
    rw [extend_word]
    cases p with
    | nil => cases l <;> simp [evalEdge, hd]
    | cons a p => cases p with
      | nil => rfl
      | cons b p => cases p <;> rfl
  | swap x y l =>
    rw [map_add, extend_word, extend_word]
    have he : evalEdge f (p ++ x :: y :: l) = -evalEdge f (p ++ y :: x :: l) := by
      cases p with
      | nil =>
        cases l with
        | nil => exact hs x y
        | cons => simp [evalEdge]
      | cons a p => cases p with
        | nil => simp [evalEdge]
        | cons b p => cases p <;> simp [evalEdge]
    rw [he, neg_add_cancel]
  | left x h ih =>
    have e : (extendWord ℤ (fun l => evalEdge f (p ++ l))).comp (prepend ℤ x) =
        extendWord ℤ (fun l => evalEdge f ((p ++ [x]) ++ l)) := by
      apply raw_ext
      intro l
      simp
    exact (LinearMap.congr_fun e _).trans (ih _)

def edgeLift (f : X → X → M) (hd : ∀ x, f x x = 0) (hs : ∀ x y, f x y = -f y x) :
    Ambient ℤ X →ₗ[ℤ] M :=
  (relations ℤ X).liftQ (extendWord ℤ (evalEdge f)) (by
    apply Submodule.span_le.mpr
    intro c h
    exact LinearMap.mem_ker.mpr (eval_rel f hd hs h []))

abbrev edge (x y : X) := simplex ℤ [x,y]

@[simp] theorem edgeLift_edge (f : X → X → M) (hd hs) (x y : X) :
    edgeLift f hd hs (edge x y) = f x y := extend_word ℤ (evalEdge f) [x,y]

theorem D_edge (x y : X) : D ℤ (edge x y) = simplex ℤ [y] - simplex ℤ [x] := by
  simp [edge]

theorem D_triangle (x y z : X) :
    D ℤ (simplex ℤ [x,y,z]) = edge y z - edge x z + edge x y := by
  simp [edge]
  abel

def star (o : X) : Ambient ℤ X →ₗ[ℤ] Ambient ℤ X :=
  LinearMap.id - (cone ℤ o).comp (D ℤ)

theorem star_edge (o x y : X) : star o (edge x y) = D ℤ (simplex ℤ [o,x,y]) := by
  rw [D_cons]
  rfl

theorem star_formula (o x y : X) : star o (edge x y) = edge o x + edge x y - edge o y := by
  rw [star_edge, D_triangle]
  abel

theorem star_skew (o x y : X) : star o (edge x y) = -star o (edge y x) := by
  rw [show edge x y = -edge y x from simplex_swap ℤ x y [], map_neg]

variable [DecidableEq X] {K : Faces X}

theorem star_cycle (o : X) (c : cycles ℤ K 1) : star o c.val = c.val := by
  have h : D ℤ c.val = 0 := by
    simpa only [boundary_succ] using LinearMap.mem_ker.mp c.property.2
  simp [star, h]

theorem edge_mem {x y : X} (h : {x,y} ∈ K) : edge x y ∈ C ℤ K 1 :=
  simplex_mem ℤ rfl (by simpa using h)

theorem triangle_boundary {x y z : X} (h : {x,y,z} ∈ K) :
    D ℤ (simplex ℤ [x,y,z]) ∈ boundaries ℤ K 1 :=
  ⟨_, simplex_mem ℤ (l := [x,y,z]) rfl (by simpa using h), rfl⟩

theorem edge_test {S : Submodule ℤ (Ambient ℤ X)}
    (h : ∀ x y, {x,y} ∈ K → edge x y ∈ S) : C ℤ K 1 ≤ S := by
  apply grade_le
  intro l hl hf
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hl
  exact h x y (by simpa using hf)

theorem kills_boundaries (ψ : Ambient ℤ X →ₗ[ℤ] M)
    (h : ∀ x y z, {x,y,z} ∈ K → ψ (edge y z) - ψ (edge x z) + ψ (edge x y) = 0) :
    boundaries ℤ K 1 ≤ LinearMap.ker ψ := by
  have ha : C ℤ K 2 ≤ LinearMap.ker (ψ.comp (D ℤ)) := by
    apply grade_le
    intro l hl hf
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hl
    rw [LinearMap.mem_ker, LinearMap.comp_apply, D_triangle, map_add, map_sub]
    exact h x y z (by simpa using hf)
  rintro _ ⟨c, hc, rfl⟩
  exact ha hc

def onH (ψ : Ambient ℤ X →ₗ[ℤ] M) (h : boundaries ℤ K 1 ≤ LinearMap.ker ψ) :
    H ℤ K 1 →ₗ[ℤ] M :=
  (Bsub ℤ K 1).liftQ (ψ.comp (cycles ℤ K 1).subtype) (fun _ hc => h hc)

@[simp] theorem onH_mk (ψ : Ambient ℤ X →ₗ[ℤ] M) (h : boundaries ℤ K 1 ≤ LinearMap.ker ψ)
    (z : cycles ℤ K 1) : onH ψ h ((Bsub ℤ K 1).mkQ z) = ψ z.val := rfl

end Edge

/-! ## Wedges. The vertex none is the only identification. Each block
has d+1 private vertices, so its proper subsets form the specified
boundary even in dimension zero. -/

namespace Wedge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
abbrev Point := Option (Σ i, Fin (d i + 1))

def block (i : ι) : Finset (Point d) :=
  insert none (univ.image fun j : Fin (d i + 1) => some ⟨i,j⟩)

omit [Fintype ι] in
theorem block_card (i : ι) : (block d i).card = d i + 2 := by
  have hi : Function.Injective (fun j : Fin (d i + 1) => (some ⟨i,j⟩ : Point d)) := by
    intro j k h
    simpa using h
  rw [block, card_insert_of_notMem (by simp), card_image_of_injective _ hi, card_univ,
    Fintype.card_fin]

def complex : Faces (Point d) :=
  univ.filter fun τ => τ ⊆ {none} ∨ ∃ i, τ ⊂ block d i

@[simp] theorem mem {τ : Finset (Point d)} :
    τ ∈ complex d ↔ τ ⊆ {none} ∨ ∃ i, τ ⊂ block d i := by simp [complex]

theorem isComplex : IsComplex (complex d) := by
  refine ⟨(mem d).mpr (Or.inl (empty_subset _)), ?_⟩
  intro τ σ h hs
  rcases (mem d).mp hs with ha | ⟨i, hi⟩
  · exact (mem d).mpr (Or.inl (h.trans ha))
  · exact (mem d).mpr (Or.inr ⟨i, h.trans_ssubset hi⟩)

theorem fullSupport : FullSupport (complex d) := by
  rintro (_ | ⟨i,j⟩)
  · exact (mem d).mpr (.inl Subset.rfl)
  · refine (mem d).mpr (.inr ⟨i, ?_, ?_⟩)
    · exact singleton_subset_iff.mpr (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
    · exact fun h => by simpa using h (show none ∈ block d i by simp [block])

theorem empty_wedge [IsEmpty ι] (τ : Finset (Point d)) :
    τ ∈ complex d ↔ τ ⊆ {none} := by simp

omit [Fintype ι] in
theorem zero_sphere (i : ι) (hi : d i = 0) (τ : Finset (Point d)) :
    τ ⊂ block d i ↔ τ ⊆ block d i ∧ τ.card ≤ 1 := by
  have he := block_card d i
  constructor
  · intro h
    have := card_lt_card h
    exact ⟨h.1, by omega⟩
  · rintro ⟨hs, hc⟩
    exact ⟨hs, fun h => by have := card_le_card h; omega⟩

end Wedge

theorem av_cor_spheres {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    ∃ F : Fin (facets (Wedge.complex d)).card → Finset (Wedge.Point d),
      Realizes (Wedge.complex d) F :=
  universal _ (Wedge.isComplex d) (Wedge.fullSupport d)

/-! A torsion obstruction for the sphere models. Record the signed
coordinates of edges that do not bound a triangle with the basepoint.
They vanish on boundaries, and recover every cycle modulo boundaries. -/

section Obstruction
variable [Fintype X] [DecidableEq X] (K : Faces X) (o : X)

def rankVertex (x : X) := Fintype.equivFin X x

def recordEdge (x y : X) : Raw ℤ X :=
  if {o,x,y} ∈ K then 0
  else if rankVertex x < rankVertex y then word ℤ [x,y]
  else if rankVertex y < rankVertex x then -word ℤ [y,x] else 0

theorem record_diag (x : X) : recordEdge K o x x = 0 := by simp [recordEdge]

theorem record_skew (x y : X) : recordEdge K o x y = -recordEdge K o y x := by
  unfold recordEdge
  rw [show ({o,y,x} : Finset X) = {o,x,y} by ext; simp [or_comm]]
  rcases lt_trichotomy (rankVertex x) (rankVertex y) with h | h | h
  · simp [h, h.not_gt]; split <;> simp
  · simp [h]
  · simp [h, h.not_gt]; split <;> simp

def recordMap := edgeLift (recordEdge K o) (record_diag K o) (record_skew K o)

@[simp] theorem recordMap_edge (x y : X) :
    recordMap K o (edge x y) = recordEdge K o x y := edgeLift_edge _ _ _ _ _

theorem recover_mod :
    C ℤ K 1 ≤ (boundaries ℤ K 1).comap
      (star o - (star o).comp ((relations ℤ X).mkQ.comp (recordMap K o))) := by
  apply edge_test
  intro x y _
  rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    recordMap_edge, recordEdge]
  split
  · rename_i h
    rw [map_zero, map_zero, sub_zero, star_edge]
    exact triangle_boundary h
  · rcases lt_trichotomy (rankVertex x) (rankVertex y) with h | h | h
    · rw [ite_eq_left h]
      change star o (edge x y) - star o (edge x y) ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _
    · have he := (Fintype.equivFin X).injective h
      subst y
      simp [edge, simplex_double]
    · rw [ite_eq_right h.not_gt, ite_eq_left h, map_neg, map_neg]
      change star o (edge x y) - -star o (edge y x) ∈ _
      rw [star_skew, sub_self]
      exact Submodule.zero_mem _

theorem record_injective (h : boundaries ℤ K 1 ≤ LinearMap.ker (recordMap K o)) :
    Function.Injective (onH (recordMap K o) h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨c, rfl⟩ := (Bsub ℤ K 1).mkQ_surjective z
  rw [onH_mk] at hz
  have e := recover_mod K o c.property.1
  rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hz, map_zero, map_zero, sub_zero, star_cycle] at e
  exact (Submodule.Quotient.mk_eq_zero _).mpr e

end Obstruction

namespace Wedge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)

theorem triangle_star {x y z : Point d} (h : {x,y,z} ∈ complex d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    {none,y,z} ∈ complex d ∧ {none,x,z} ∈ complex d ∧ {none,x,y} ∈ complex d := by
  have hc : ({x,y,z} : Finset (Point d)).card = 3 := by simp [hxy,hxz,hyz]
  rcases (mem d).mp h with ha | ⟨i, hi⟩
  · have := card_le_card ha
    rw [hc, card_singleton] at this
    omega
  have ht := card_lt_card hi
  have aux (a b : Point d) (ha : a ∈ block d i) (hb : b ∈ block d i) :
      {none,a,b} ∈ complex d := by
    refine (mem d).mpr (.inr ⟨i, insert_subset_iff.mpr ⟨by simp [block],
      insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩⟩, ?_⟩)
    intro he
    have h₁ := card_le_card he
    have h₂ := card_insert_le (none : Point d) {a,b}
    have h₃ := card_insert_le a {b}
    rw [card_singleton] at h₃
    omega
  have hx := hi.1 (mem_insert_self x _)
  have hy := hi.1 (show y ∈ ({x,y,z} : Finset (Point d)) by simp)
  have hz := hi.1 (show z ∈ ({x,y,z} : Finset (Point d)) by simp)
  exact ⟨aux y z hy hz, aux x z hx hz, aux x y hx hy⟩

theorem record_kills :
    boundaries ℤ (complex d) 1 ≤ LinearMap.ker (recordMap (complex d) none) := by
  apply kills_boundaries
  intro x y z h
  simp only [recordMap_edge]
  by_cases hxy : x = y
  · subst y; simp [record_diag]
  by_cases hxz : x = z
  · subst z; rw [record_diag, sub_zero, record_skew, neg_add_cancel]
  by_cases hyz : y = z
  · subst z; simp [record_diag]
  obtain ⟨h₁,h₂,h₃⟩ := triangle_star d h hxy hxz hyz
  simp [recordEdge,h₁,h₂,h₃]

theorem torsionFree : IsAddTorsionFree (H ℤ (complex d) 1) := by
  constructor
  intro n hn a b he
  let ψ := onH _ (record_kills d)
  apply record_injective _ _ (record_kills d)
  apply IsAddTorsionFree.nsmul_right_injective hn
  simpa only [map_nsmul, ψ] using congrArg ψ he

end Wedge

/-! ## Example 4.2. A spanning-tree presentation and a detecting cocycle -/

namespace RP

inductive V where
  | v1 | v2 | v3 | v4 | v5 | v6
  deriving DecidableEq

open V

instance : Fintype V := ⟨{v1,v2,v3,v4,v5,v6}, by intro x; cases x <;> simp⟩
instance : Nonempty V := ⟨v1⟩

def triangles : Fin 10 → Finset V :=
  ![{v1,v2,v3}, {v1,v2,v4}, {v1,v3,v5}, {v1,v4,v6}, {v1,v5,v6},
    {v2,v3,v6}, {v2,v4,v5}, {v2,v5,v6}, {v3,v4,v5}, {v3,v4,v6}]

def B := generated triangles 9

theorem complex_B : IsComplex B := generated_complex triangles (by decide) _

theorem all_edges (x y : V) : {x,y} ∈ B := by
  have h : ∀ a b : V, ∃ t : Fin 10, ({a,b} : Finset V) ⊆ triangles t := by decide
  obtain ⟨t, ht⟩ := h x y
  exact mem_generated.mpr ⟨t, by omega, ht⟩

/-- Fundamental cycles for the tree with centre 1, extended by
skew symmetry and zero on tree edges. -/
def e (x y : V) : cycles ℤ B 1 :=
  ⟨star v1 (edge x y), by
    constructor
    · rw [star_formula]
      exact (C ℤ B 1).sub_mem ((C ℤ B 1).add_mem (edge_mem (all_edges _ _))
        (edge_mem (all_edges _ _))) (edge_mem (all_edges _ _))
    · apply LinearMap.mem_ker.mpr
      rw [boundary_succ, star_edge, D_sq]⟩

theorem e_formula (x y : V) : (e x y).val = edge v1 x + edge x y - edge v1 y :=
  star_formula _ _ _

theorem e_swap (x y : V) : e x y = -e y x :=
  Subtype.ext (star_skew v1 x y)

@[simp] theorem e_diag (x : V) : e x x = 0 := by
  apply Subtype.ext
  change star v1 (edge x x) = 0
  rw [show edge x x = 0 from simplex_double ℤ x [], map_zero]

@[simp] theorem e_root (x : V) : e v1 x = 0 := by
  apply Subtype.ext
  rw [e_formula, show edge v1 v1 = 0 from simplex_double ℤ v1 [], zero_add, sub_self]
  rfl

def chord : Fin 10 → V × V :=
  ![(v2,v3), (v2,v4), (v2,v5), (v2,v6), (v3,v4),
    (v3,v5), (v3,v6), (v4,v5), (v4,v6), (v5,v6)]

def generator (j : Fin 10) := e (chord j).1 (chord j).2

def coeff (i : Fin 10) (x y : V) : ℤ :=
  (if chord i = (x,y) then 1 else 0) - (if chord i = (y,x) then 1 else 0)

def coord (i : Fin 10) : cycles ℤ B 1 →ₗ[ℤ] ℤ :=
  (edgeLift (coeff i) (by intro x; simp [coeff])
    (by intro x y; simp only [coeff, neg_sub])).comp (cycles ℤ B 1).subtype

theorem coord_generator (i j : Fin 10) :
    coord i (generator j) = if i = j then 1 else 0 := by
  have hc : ∀ a b, coeff a v1 (chord b).1 + coeff a (chord b).1 (chord b).2 -
      coeff a v1 (chord b).2 = if a = b then 1 else 0 := by decide
  simp only [coord, LinearMap.comp_apply, Submodule.subtype_apply, generator, e_formula,
    map_sub, map_add]
  erw [edgeLift_edge, edgeLift_edge, edgeLift_edge]
  exact hc i j

theorem independent : LinearIndependent ℤ generator := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have e' := congrArg (coord i) h
  simpa [map_sum, coord_generator] using e'

theorem cycles_le {S : Submodule ℤ (cycles ℤ B 1)} (h : ∀ x y, e x y ∈ S) :
    ⊤ ≤ S := by
  have he : C ℤ B 1 ≤ (S.map (cycles ℤ B 1).subtype).comap (star v1) := by
    apply edge_test
    intro x y _
    exact ⟨e x y, h x y, rfl⟩
  intro z _
  obtain ⟨c, hc, eq⟩ := he z.property.1
  exact (show c = z from Subtype.ext (eq.trans (star_cycle v1 z))) ▸ hc

theorem spanning : Submodule.span ℤ (Set.range generator) = ⊤ := by
  apply top_unique
  apply cycles_le
  intro x y
  have cases' : ∀ a b : V, a = v1 ∨ b = v1 ∨ a = b ∨
      (∃ i, chord i = (a,b)) ∨ (∃ i, chord i = (b,a)) := by decide
  have hg (a b : V) (i : Fin 10) (hi : chord i = (a,b)) :
      e a b ∈ Submodule.span ℤ (Set.range generator) :=
    Submodule.subset_span ⟨i, by simp [generator, hi]⟩
  rcases cases' x y with rfl | rfl | rfl | ⟨i, hi⟩ | ⟨i, hi⟩
  · simp
  · rw [e_swap]; simp
  · simp
  · exact hg _ _ _ hi
  · rw [e_swap]; exact Submodule.neg_mem _ (hg _ _ _ hi)

def treeBasis : Module.Basis (Fin 10) ℤ (cycles ℤ B 1) :=
  Module.Basis.mk independent spanning.ge

abbrev H₁ := H ℤ B 1
def E (x y : V) : H₁ := (Bsub ℤ B 1).mkQ (e x y)

@[simp] theorem E_root (x : V) : E v1 x = 0 := by simp [E]

theorem relation {x y z : V} (t : Fin 10) (ht : triangles t = {x,y,z}) :
    E y z - E x z + E x y = 0 := by
  have hf : {x,y,z} ∈ B := mem_generated.mpr ⟨t, by omega, ht.symm.subset⟩
  unfold E
  rw [← map_sub, ← map_add]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (e y z).val - (e x z).val + (e x y).val ∈ boundaries ℤ B 1
  have h := triangle_boundary (K := B) hf
  rw [D_triangle] at h
  rw [e_formula, e_formula, e_formula]
  convert h using 1
  abel

theorem root_relation {y z : V} (t : Fin 10) (ht : triangles t = {v1,y,z}) :
    E y z = 0 := by simpa using relation t ht

/-- The ten oriented boundaries in the order of the paper. -/
theorem relations_B :
    E v2 v3 = 0 ∧ E v2 v4 = 0 ∧ E v3 v5 = 0 ∧ E v4 v6 = 0 ∧ E v5 v6 = 0 ∧
    E v3 v6 = E v2 v6 ∧ E v4 v5 = E v2 v5 ∧ E v2 v5 = E v2 v6 ∧
    E v3 v4 = -E v4 v5 ∧ E v3 v4 = E v3 v6 := by
  have h23 : E v2 v3 = 0 := root_relation 0 rfl
  have h24 : E v2 v4 = 0 := root_relation 1 rfl
  have h35 : E v3 v5 = 0 := root_relation 2 rfl
  have h46 : E v4 v6 = 0 := root_relation 3 rfl
  have h56 : E v5 v6 = 0 := root_relation 4 rfl
  refine ⟨h23, h24, h35, h46, h56, ?_, ?_, ?_, ?_, ?_⟩
  · have h := relation (x := v2) (y := v3) (z := v6) 5 rfl
    rwa [h23, add_zero, sub_eq_zero] at h
  · have h := relation (x := v2) (y := v4) (z := v5) 6 rfl
    rwa [h24, add_zero, sub_eq_zero] at h
  · have h := relation (x := v2) (y := v5) (z := v6) 7 rfl
    rw [h56, zero_sub, neg_add_eq_zero] at h
    exact h.symm
  · have h := relation (x := v3) (y := v4) (z := v5) 8 rfl
    rw [h35, sub_zero, add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  · have h := relation (x := v3) (y := v4) (z := v6) 9 rfl
    rw [h46, zero_sub, neg_add_eq_zero] at h
    exact h.symm

theorem order_two : E v2 v6 + E v2 v6 = 0 := by
  obtain ⟨_,_,_,_,_,h36,h45,h25,h34,h⟩ := relations_B
  rw [h36] at h
  rw [h45,h25,h] at h34
  exact eq_neg_iff_add_eq_zero.mp h34

/-- The five surviving chords, with either orientation. -/
def parity (x y : V) : ZMod 2 :=
  if (x,y) ∈ ([(v2,v5), (v2,v6), (v3,v4), (v3,v6), (v4,v5)] : List (V × V)) ∨
      (y,x) ∈ ([(v2,v5), (v2,v6), (v3,v4), (v3,v6), (v4,v5)] : List (V × V))
  then 1 else 0

def detector := edgeLift parity (by decide) (by decide)

theorem detector_kills : boundaries ℤ B 1 ≤ LinearMap.ker detector := by
  have h : ∀ t, ∀ x ∈ triangles t, ∀ y ∈ triangles t, ∀ z ∈ triangles t,
      parity y z - parity x z + parity x y = 0 := by decide
  apply kills_boundaries
  intro x y z hf
  obtain ⟨t, _, hs⟩ := mem_generated.mp hf
  simp only [detector, edgeLift_edge]
  exact h t _ (hs (by simp)) _ (hs (by simp)) _ (hs (by simp))

def detect : H₁ →ₗ[ℤ] ZMod 2 := onH detector detector_kills

theorem detect_one : detect (E v2 v6) = 1 := by
  rw [detect, E, onH_mk, e_formula, map_sub, map_add]
  simp only [detector, edgeLift_edge]
  decide

theorem cyclic (z : H₁) : ∃ n : ℤ, n • E v2 v6 = z := by
  obtain ⟨h23,h24,h35,h46,h56,h36,h45,h25,_,h34⟩ := relations_B
  let S := Submodule.span ℤ ({E v2 v6} : Set H₁)
  have hg : E v2 v6 ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have h : Submodule.span ℤ (Set.range generator) ≤ S.comap (Bsub ℤ B 1).mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change E (chord j).1 (chord j).2 ∈ S
    fin_cases j <;> simp [chord, h23, h24, h35, h46, h56, h36, h45, h25, h34, hg]
  rw [spanning] at h
  obtain ⟨c,rfl⟩ := (Bsub ℤ B 1).mkQ_surjective z
  exact Submodule.mem_span_singleton.mp (show (Bsub ℤ B 1).mkQ c ∈ S from h Submodule.mem_top)

theorem detect_bijective : Function.Bijective detect := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n, rfl⟩ := cyclic z
    rw [map_zsmul, detect_one, zsmul_eq_mul, mul_one] at hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp hz
    rw [hk, mul_comm, mul_smul]
    norm_num [two_zsmul, order_two]
  · intro a
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨n • E v2 v6, by rw [map_zsmul, detect_one, zsmul_eq_mul, mul_one]⟩

def integralH1 : H₁ ≃+ ZMod 2 := (LinearEquiv.ofBijective detect detect_bijective).toAddEquiv

abbrev A := (tree triangles).avalanche (initial triangles)
abbrev A₁ := H ℤ A 1

theorem construction : OrderedRealization triangles :=
  ordered_realization triangles (by decide) (by decide)

theorem identified : ∃ q, PrefixResult A (copyFaces (base triangles) B)
    (distinguished triangles) q := by
  obtain ⟨_, q, _, hp⟩ := construction.filtered
  refine ⟨q, ?_⟩
  unfold A B
  rw [construction.full, ← copy_generated]
  exact hp 9 (by decide)

theorem avalancheH1 : Nonempty (A₁ ≃+ ZMod 2) := by
  obtain ⟨_, hq⟩ := identified
  have hc := compare_copy (base_injective triangles) complex_B hq
  exact ⟨(hc.iso ℤ 1).toAddEquiv.trans integralH1⟩

theorem has_torsion : ¬IsAddTorsionFree A₁ := by
  intro ht
  obtain ⟨e'⟩ := avalancheH1
  have h : (2 : ℕ) • e'.symm 1 = (2 : ℕ) • (0 : A₁) := by
    rw [← map_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 0 by decide, map_zero, smul_zero]
  have he := ht.nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) h
  have := congrArg e' he
  simp at this

theorem non_wedge {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    ¬ Nonempty (A₁ ≃+ H ℤ (Wedge.complex d) 1) := by
  rintro ⟨f⟩
  apply has_torsion
  constructor
  intro n hn a b e'
  apply f.injective
  apply (Wedge.torsionFree d).nsmul_right_injective hn
  simpa only [map_nsmul] using congrArg f e'

def Example : Prop :=
  OrderedRealization triangles ∧
  Fintype.card (Node triangles) = 142 ∧ (∑ x, initial triangles x) = 30 ∧
  ((tree triangles).sigma (initial triangles) 9).Nonempty ∧
  (tree triangles).Stable ((tree triangles).config (initial triangles) 10) ∧
  Collapses A (copyFaces (base triangles) B) ∧
  LinearIndependent ℤ generator ∧ Submodule.span ℤ (Set.range generator) = ⊤ ∧
  Nonempty (H₁ ≃+ ZMod 2) ∧ Nonempty (A₁ ≃+ ZMod 2) ∧ ¬IsAddTorsionFree A₁ ∧
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ι → ℕ),
    ¬ Nonempty (A₁ ≃+ H ℤ (Wedge.complex d) 1)

end RP

theorem av_ex_torsion : RP.Example.{u} := by
  obtain ⟨_, hp⟩ := RP.identified
  refine ⟨RP.construction, ?_, ?_, RP.construction.last, RP.construction.stable 10 le_rfl,
    hp.collapse, RP.independent, RP.spanning, ⟨RP.integralH1⟩, RP.avalancheH1, RP.has_torsion,
    fun d => RP.non_wedge d⟩
  · rw [vertex_count]
    decide
  · rw [grain_count]
    decide


/-! ## Unified statement -/

/-- The four components of the Sections 1–2 interface. -/
def TimingAndCollapse : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {m : ℕ} (F : Fin m → Finset V),
    0 < m → (∀ t, (F t).Nonempty) → OrderedRealization F) ∧
  (∀ {X : Type u} [Fintype X] [DecidableEq X] {m : ℕ} {B D : Fin m → Finset X}
      {U : Finset X}, 0 < m → PrivateFamily B D U →
      ∃ a q, Projection B D U a q ∧ ∀ r : ℕ,
        PrefixResult (generated (enlarged B D) r) (generated B r) U q) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (K : Faces V),
    IsComplex K → FullSupport K → ∃ F : Fin (facets K).card → Finset V, Realizes K F) ∧
  Triangle.FiringPattern ∧ Triangle.CountsAndCollapse

/-- Universal and filtered realization, finite filtrations, wedges,
the torsion and non-wedge obstruction, and optimal ordering. -/
theorem av_main :
    TimingAndCollapse.{u} ∧
    (∀ {X : Type u} [Fintype X] [DecidableEq X] {m : ℕ} (F : Fin m → Finset X),
      0 < m → (∀ t, (F t).Nonempty) → Filtered.{v} F) ∧
    (∀ {X : Type u} [Fintype X] [DecidableEq X] {ℓ : ℕ} (K : Fin (ℓ+1) → Faces X),
      Monotone K → (∀ i, IsComplex (K i)) → (vertices (K 0)).Nonempty → Sampled.{v} K) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ι → ℕ),
      ∃ F : Fin (facets (Wedge.complex d)).card → Finset (Wedge.Point d),
        Realizes (Wedge.complex d) F) ∧
    RP.Example.{u} ∧
    (∀ {X : Type u} [Fintype X] [DecidableEq X] {m : ℕ} (F : Fin m → Finset X),
      0 < m → (∀ t, (F t).Nonempty) → OrderingResult F) :=
  ⟨AV_A1.av_a1_main, fun F => av_thm_filtered F, fun K => av_cor_filtration K,
    fun d => av_cor_spheres d, av_ex_torsion, fun F => av_prop_order F⟩

end Proofs.AvalancheRealization.AV_ASM
