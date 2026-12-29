import Proofs.AvalancheRealization.AV_B1_RP2AndWedgeHomotopy

/-!
# Integral singular homology in degree one

Work first modulo triangle boundaries, retaining the endpoint differential.
Straight edges give the comparison. Its inverse integrates the universal
signed edge cocycle on a singular simplex. A square cut into two triangles
compares each short path to the two radii of a star. The resulting endpoint
correction cancels on singular cycles.
-/

noncomputable section
open Finset Filter Convexity
open scoped Classical Topology ContinuousMap
namespace Proofs.AvalancheRealization.AV_B2

open AV_A1 AV_ASM AV_B1

universe u

abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
abbrev pt {n : ℕ} (i : Fin (n + 1)) : Δ n := .single i

def face {n : ℕ} (i : Fin (n + 2)) : C(Δ n, Δ (n + 1)) :=
  ⟨_, StdSimplex.continuous_map ℝ i.succAbove⟩

@[simp] theorem face_pt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    face i (pt j) = pt (i.succAbove j) := StdSimplex.map_single _ _

section SingularChains
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

variable (X : Type u) [TopologicalSpace X]

abbrev ss := TopCat.toSSet.obj (TopCat.of X)
abbrev coeff := ModuleCat.of ℤ (ULift.{u} ℤ)
abbrev sc := (ss X).chainComplex coeff.{u}
abbrev Chain (n : ℕ) := ↥((sc X).X n)
abbrev diff (n : ℕ) : Chain X (n+1) →ₗ[ℤ] Chain X n := ((sc X).d (n+1) n).hom

variable {X} {n : ℕ}

abbrev param (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (ss X) _⦋n⦌ ≃ C(Δ n, X) := TopCat.toSSetObjEquiv (TopCat.of X) _

def gen (p : C(Δ n, X)) : Chain X n :=
  ((ss X).ιChainComplex (R := coeff) ((param X n).symm p)) (ULift.up 1)

theorem param_face (p : C(Δ (n+1), X)) (i : Fin (n+2)) :
    (ss X).δ i ((param X (n+1)).symm p) = (param X n).symm (p.comp (face i)) := by
  apply (param X n).injective
  rw [Equiv.apply_symm_apply]
  rfl

variable {M : Type u} [AddCommGroup M] [Module ℤ M]

/-- Extend values on singular simplices by the coproduct universal property. -/
def assign (f : C(Δ n, X) → M) : Chain X n →ₗ[ℤ] M :=
  (Sigma.desc (f := fun _ : (ss X) _⦋n⦌ => coeff.{u})
    (fun x => ModuleCat.ofHom (R := ℤ) (X := ULift.{u} ℤ) (Y := M)
      ((LinearMap.toSpanSingleton ℤ M (f (param X n x))).comp
        (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toLinearMap))).hom

@[simp] theorem assign_gen (f : C(Δ n, X) → M) (p : C(Δ n, X)) :
    assign f (gen p) = f p := by
  unfold assign gen SSet.ιChainComplex
  simp [ModuleCat.Hom.hom]
  exact @one_smul ℤ M _ (‹Module ℤ M›.toMulAction) _

theorem chain_ext {f g : Chain X n →ₗ[ℤ] M} (h : ∀ p, f (gen p) = g (gen p)) :
    f = g := by
  suffices ModuleCat.ofHom f = ModuleCat.ofHom g by exact congrArg ModuleCat.Hom.hom this
  apply SSet.chainComplex_hom_ext (X := ss X) (R := coeff) (n := n)
  intro x
  obtain ⟨p,rfl⟩ := (param X n).symm.surjective x
  ext a
  obtain ⟨a⟩ := a
  have e : (ULift.up a : ULift.{u} ℤ) = a • (ULift.up 1 : ULift.{u} ℤ) := by
    apply ULift.ext
    change a = a • (1 : ℤ)
    simp
  rw [e, map_zsmul, map_zsmul]
  exact congrArg (a • ·) (h p)

theorem diff_one (p : C(Δ 1, X)) :
    diff X 0 (gen p) = gen (p.comp (face 0)) - gen (p.comp (face 1)) := by
  have e := (ss X).ιChainComplex_d (R := coeff) (n := 0) ((param X 1).symm p)
  rw [Fin.sum_univ_two] at e
  norm_num [param_face, ← sub_eq_add_neg, -SSet.ιChainComplex_d] at e
  exact congrArg (fun f : coeff.{u} ⟶ (sc X).X 0 => f (ULift.up 1)) e

theorem diff_two (p : C(Δ 2, X)) :
    diff X 1 (gen p) =
      gen (p.comp (face 0)) - gen (p.comp (face 1)) + gen (p.comp (face 2)) := by
  have e := (ss X).ιChainComplex_d (R := coeff) (n := 1) ((param X 2).symm p)
  rw [Fin.sum_univ_three] at e
  norm_num [param_face, ← sub_eq_add_neg, -SSet.ιChainComplex_d] at e
  exact congrArg (fun f : coeff.{u} ⟶ (sc X).X 1 => f (ULift.up 1)) e

variable (X)
/-- Singular one-chains modulo boundaries, before imposing the cycle condition. -/
abbrev Paths := Chain X 1 ⧸ LinearMap.range (diff X 1)
local instance (priority := high) pathsModule : Module ℤ (Paths X) :=
  Submodule.Quotient.module _
abbrev proj := (LinearMap.range (diff X 1)).mkQ
abbrev short := (sc X).sc' 2 1 0

section
variable {R : Type} [Ring R] (S : ShortComplex (ModuleCat.{u} R))

def concrete : S.homology ≃ₗ[R] (S.g.hom.ker ⧸ S.moduleCatToCycles.range) :=
  S.moduleCatHomologyIso.toLinearEquiv

def includeH : S.homology →ₗ[R] (S.X₂ ⧸ S.f.hom.range) :=
  ((S.moduleCatToCycles.range).liftQ
    (S.f.hom.range.mkQ.comp (LinearMap.ker S.g.hom).subtype) (by
      rintro _ ⟨a,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩)).comp (concrete S).toLinearMap

theorem includeH_inj : Function.Injective (includeH S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a,ha⟩ := Submodule.mkQ_surjective S.moduleCatToCycles.range
    (concrete S z)
  apply (concrete S).injective
  rw [map_zero]
  unfold includeH at hz
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← ha] at hz
  rw [← ha]
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero S.f.hom.range).mp (show
    Submodule.Quotient.mk a.val = (0 : S.X₂ ⧸ S.f.hom.range) from hz)
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, Subtype.ext hb⟩

theorem includeH_range (x : S.X₂ ⧸ S.f.hom.range) :
    x ∈ (includeH S).range ↔ ∃ a : S.X₂, S.g a = 0 ∧ S.f.hom.range.mkQ a = x := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨a,ha⟩ := Submodule.mkQ_surjective S.moduleCatToCycles.range
      (concrete S z)
    refine ⟨a.val,a.property,?_⟩
    unfold includeH
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← ha]
    rfl
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨z,hz⟩ := (concrete S).surjective
      (S.moduleCatToCycles.range.mkQ ⟨a,ha⟩)
    refine ⟨z,?_⟩
    unfold includeH
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hz]
    rfl
end

def equivShort : SingularH X 1 ≃ₗ[ℤ] (short X).homology :=
  ((sc X).homologyIsoSc' 2 1 0 (by simp) (by simp)).toLinearEquiv

/-- View singular homology inside one-chains modulo boundaries. -/
def incl : SingularH X 1 →ₗ[ℤ] Paths X :=
  (includeH (short X)).comp (equivShort X).toLinearMap

theorem incl_inj : Function.Injective (incl X) :=
  (includeH_inj (short X)).comp (equivShort X).injective

theorem incl_range (x : Paths X) :
    x ∈ (incl X).range ↔ ∃ a : Chain X 1, diff X 0 a = 0 ∧ proj X a = x :=
  by
    refine Iff.trans ?_ (includeH_range (short X) x)
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨equivShort X z,rfl⟩
    · rintro ⟨z,hz⟩
      obtain ⟨a,rfl⟩ := (equivShort X).surjective z
      exact ⟨a,hz⟩

end SingularChains

attribute [local instance 2000] pathsModule

/-! ## Integrating a local cocycle on a simplex -/

section Integration
variable {X : Type u} [TopologicalSpace X] {M : Type*} [AddCommGroup M]
  {n : ℕ} {c : X → X → M}

def Triangle (a : C(Δ 1, X) → M) : Prop :=
  ∀ p : C(Δ 2, X), a (p.comp (face 2)) + a (p.comp (face 0)) = a (p.comp (face 1))

def Primitive (c : X → X → M) (p : C(Δ n, X)) (f : Δ n → M) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, c (p x) (p y) = f y - f x

theorem primitive_exists (hc : LocalCocycle c) (p : C(Δ n, X)) :
    ∃ f, Primitive c p f := by
  let H (z : unitInterval × Δ n) : Δ n :=
    convexCombPair (R := ℝ) (unitInterval.symm z.1) z.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (pt 0) z.2
  have hH : Continuous H := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    refine continuous_pi fun i => ?_
    simp only [Function.comp_def, H, unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  obtain ⟨f,hf⟩ := homotopy_potential hc (p.continuous.comp hH)
  obtain ⟨_,_,hx,ha⟩ := hc (p (pt 0))
  have hz : c (p (pt 0)) (p (pt 0)) = 0 := add_left_cancel (a := c (p (pt 0)) (p (pt 0))) (by
    rw [ha _ hx _ hx _ hx, add_zero])
  refine ⟨f, fun x => ?_⟩
  simpa [H, hz] using hf x

omit [AddCommGroup M] in
theorem constant_of_near {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (f : Y → M) (h : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) (x y : Y) : f x = f y := by
  have hf : IsLocallyConstant f := by
    intro s
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [h t] with u hu
    exact show f u ∈ s from hu.symm ▸ (show f t ∈ s from ht)
  exact hf.apply_eq_of_preconnectedSpace x y

/-- Endpoint difference of a primitive pulled back to the standard one-simplex. -/
def integral (hc : LocalCocycle c) (p : C(Δ 1, X)) : M :=
  (primitive_exists hc p).choose (pt 1) - (primitive_exists hc p).choose (pt 0)

/-- Uniqueness of the integral, also after a change of coefficients. -/
theorem integral_eq {N : Type*} [AddCommGroup N] (hc : LocalCocycle c)
    (p : C(Δ 1, X)) (L : M →+ N) (f : Δ 1 → N)
    (hf : ∀ x, ∀ᶠ y in 𝓝 x, L (c (p x) (p y)) = f y - f x) :
    L (integral hc p) = f (pt 1) - f (pt 0) := by
  let g := (primitive_exists hc p).choose
  have hg : Primitive c p g := (primitive_exists hc p).choose_spec
  have he := constant_of_near (fun x => L (g x) - f x) (by
    intro x
    filter_upwards [hg x, hf x] with y hy h
    rw [hy, map_sub] at h
    rw [sub_eq_iff_eq_add.mp h]
    abel) (pt 1) (pt 0)
  change L (g (pt 1) - g (pt 0)) = _
  rw [map_sub]
  rw [sub_eq_iff_eq_add.mp he]
  abel

theorem integral_triangle (hc : LocalCocycle c) : Triangle (integral hc) := by
  intro p
  obtain ⟨f,hf⟩ := primitive_exists hc p
  have e (i : Fin 3) :
      integral hc (p.comp (face i)) = f (face i (pt 1)) - f (face i (pt 0)) :=
    integral_eq hc _ (AddMonoidHom.id _) (f ∘ face i)
      fun x => ((face i).continuous.tendsto x).eventually (hf _)
  rw [e,e,e,face_pt,face_pt,face_pt,face_pt,face_pt,face_pt]
  change (f (pt 1) - f (pt 0)) + (f (pt 2) - f (pt 1)) = f (pt 2) - f (pt 0)
  abel

end Integration

/-! ## Paths modulo boundaries -/

section Paths
variable {X : Type u} [TopologicalSpace X]

def path (p : C(Δ 1, X)) : Paths X := proj X (gen p)

theorem path_triangle : Triangle (@path X _) := by
  intro p
  have h : proj X (diff X 1 (gen p)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  rw [diff_two, map_add, map_sub] at h
  unfold path
  rw [← sub_eq_zero]
  exact (by abel : _ = proj X (gen (p.comp (face 0))) - proj X (gen (p.comp (face 1))) +
    proj X (gen (p.comp (face 2)))).trans h

@[simp] theorem path_const (x : X) : path (ContinuousMap.const _ x) = 0 := by
  have h := path_triangle (ContinuousMap.const (Δ 2) x)
  exact add_left_cancel (a := path (ContinuousMap.const _ x)) (by rw [add_zero]; exact h)

def point (x : X) : Chain X 0 := gen (ContinuousMap.const _ x)

theorem endpoints (p : C(Δ 1, X)) :
    diff X 0 (gen p) = point (p (pt 1)) - point (p (pt 0)) := by
  rw [diff_one]
  have e (i : Fin 2) : p.comp (face i) = ContinuousMap.const _ (p (face i (pt 0))) := by
    ext t
    rw [Subsingleton.elim t (pt 0)]
    rfl
  rw [e,e,face_pt,face_pt]
  rfl

def ends (X : Type u) [TopologicalSpace X] : Paths X →ₗ[ℤ] Chain X 0 :=
  (diff X 1).range.liftQ (diff X 0) (by
    rintro _ ⟨a,rfl⟩
    exact (short X).moduleCat_zero_apply a)

@[simp] theorem ends_path (p : C(Δ 1, X)) :
    ends X (path p) = point (p (pt 1)) - point (p (pt 0)) := endpoints p

theorem in_homology (x : Paths X) : x ∈ (incl X).range ↔ ends X x = 0 := by
  rw [incl_range]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · obtain ⟨a,rfl⟩ := (diff X 1).range.mkQ_surjective x
    exact fun h => ⟨a,h,rfl⟩

variable {M : Type u} [AddCommGroup M] [Module ℤ M]

def descend {f : C(Δ 1, X) → M} (h : Triangle f) : Paths X →ₗ[ℤ] M :=
  (diff X 1).range.liftQ (assign f) (by
    rw [LinearMap.range_le_ker_iff]
    apply chain_ext
    intro p
    rw [LinearMap.comp_apply, diff_two, map_add, map_sub, assign_gen, assign_gen, assign_gen,
      ← h, LinearMap.zero_apply]
    abel)

@[simp] theorem descend_path {f : C(Δ 1, X) → M} (h : Triangle f) (p : C(Δ 1, X)) :
    descend h (path p) = f p := assign_gen f p
end Paths

/-! ## Cutting a square along its diagonal -/

section Square
variable {X : Type u} [TopologicalSpace X]

private def first : Fin 3 → Fin 2 := ![0,1,1]
private def last : Fin 3 → Fin 2 := ![0,0,1]

private def splitMap (f : Fin 3 → Fin 2) : C(Δ 2, Δ 1) :=
  ⟨_, StdSimplex.continuous_map ℝ f⟩

private theorem split_id (f : Fin 3 → Fin 2) (i : Fin 3)
    (h : (fun x => f (i.succAbove x)) = id) (x : Δ 1) : splitMap f (face i x) = x := by
  change StdSimplex.map f (StdSimplex.map i.succAbove x) = x
  rw [StdSimplex.map_map,h,StdSimplex.map_id]

private theorem split_const (f : Fin 3 → Fin 2) (i : Fin 3) (j : Fin 2)
    (h : (fun x => f (i.succAbove x)) = fun _ => j) (x : Δ 1) : splitMap f (face i x) = pt j := by
  change StdSimplex.map f (StdSimplex.map i.succAbove x) = _
  rw [StdSimplex.map_map,h,StdSimplex.map_const]

def across (H : C(Δ 1 × Δ 1, X)) (t : Δ 1) : C(Δ 1, X) :=
  ⟨fun s => H (s,t), by fun_prop⟩

def along (H : C(Δ 1 × Δ 1, X)) (s : Δ 1) : C(Δ 1, X) :=
  ⟨fun t => H (s,t), by fun_prop⟩

theorem square (H : C(Δ 1 × Δ 1, X)) :
    path (across H (pt 0)) + path (along H (pt 1)) =
      path (along H (pt 0)) + path (across H (pt 1)) := by
  let P := H.comp ((splitMap first).prodMk (splitMap last))
  let Q := H.comp ((splitMap last).prodMk (splitMap first))
  have h₁ (x) := split_id first 2 (by funext j; fin_cases j <;> rfl) x
  have h₂ (x) := split_const last 2 0 (by funext j; fin_cases j <;> rfl) x
  have h₃ (x) := split_const first 0 1 (by funext j; fin_cases j <;> rfl) x
  have h₄ (x) := split_id last 0 (by funext j; fin_cases j <;> rfl) x
  have h₅ (x) := split_id first 1 (by funext j; fin_cases j <;> rfl) x
  have h₆ (x) := split_id last 1 (by funext j; fin_cases j <;> rfl) x
  have a : P.comp (face 2) = across H (pt 0) := by ext t; simp [P,across,h₁,h₂]
  have b : P.comp (face 0) = along H (pt 1) := by ext t; simp [P,along,h₃,h₄]
  have c : Q.comp (face 2) = along H (pt 0) := by ext t; simp [Q,along,h₁,h₂]
  have d : Q.comp (face 0) = across H (pt 1) := by ext t; simp [Q,across,h₃,h₄]
  have e : P.comp (face 1) = Q.comp (face 1) := by ext t; simp [P,Q,h₅,h₆]
  rw [← a,← b,← c,← d,path_triangle P,path_triangle Q,e]

abbrev I := unitInterval
abbrev time := StdSimplex.homeomorphI

def blend (s a b : I) : I :=
  ⟨(1 - s.val) * a.val + s.val * b.val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) a.property.1)
      (mul_nonneg s.property.1 b.property.1), by
      nlinarith [mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr s.property.2),
        mul_le_mul_of_nonneg_left b.property.2 s.property.1]⟩

@[simp] theorem blend_zero (a b : I) : blend 0 a b = a := by ext; simp [blend]
@[simp] theorem blend_one (a b : I) : blend 1 a b = b := by ext; simp [blend]
@[simp] theorem blend_same (s a : I) : blend s a a = a := by ext; simp [blend]; ring

@[fun_prop] theorem blend_cont {Y : Type*} [TopologicalSpace Y] {s a b : Y → I}
    (hs : Continuous s) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => blend (s y) (a y) (b y)) := by
  unfold blend
  fun_prop

def piece (p : C(Δ 1, X)) (a b : I) : C(Δ 1, X) :=
  ⟨fun t => p (time.symm (blend (time t) a b)), by fun_prop⟩

@[simp] theorem piece_zero (p : C(Δ 1, X)) (a b : I) : piece p a b (pt 0) = p (time.symm a) := by
  simp [piece, time, pt]

@[simp] theorem piece_one (p : C(Δ 1, X)) (a b : I) : piece p a b (pt 1) = p (time.symm b) := by
  simp [piece, time, pt]

theorem path_piece (p : C(Δ 1, X)) (a b : I) :
    path (piece p a b) = path (piece p 0 b) - path (piece p 0 a) := by
  let H : C(Δ 1 × Δ 1, X) :=
    ⟨fun z => p (time.symm (blend (time z.1) 0 (blend (time z.2) a b))), by fun_prop⟩
  have ha : across H (pt 0) = piece p 0 a := by ext; simp [across,H,piece,time,pt]
  have hb : across H (pt 1) = piece p 0 b := by ext; simp [across,H,piece,time,pt]
  have hc : along H (pt 0) = ContinuousMap.const _ (p (pt 0)) := by
    ext; simp [along,H,time,pt]
  have hd : along H (pt 1) = piece p a b := by ext; simp [along,H,piece,time,pt]
  have e := square H
  rw [ha,hb,hc,hd,path_const,zero_add] at e
  exact eq_sub_of_add_eq' e

end Square

/-! ## Straight paths in the realization -/

section Geometry
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Faces V} (h : FullSupport K)

abbrev Space (K : Faces V) := ↥(realization K)

def ray (i : V) (x : Space K) (hx : x ∈ closedStar K i) : C(Δ 1, Space K) where
  toFun t := ⟨fun j => (1 - (time t).val) * (vertex h i).val j + (time t).val * x.val j, by
    obtain ⟨σ,hσ,hi,hs⟩ := hx
    refine ⟨fun j => add_nonneg
      (mul_nonneg (sub_nonneg.mpr (time t).property.2) ((vertex h i).property.1 j))
      (mul_nonneg (time t).property.1 (x.property.1 j)), ?_, σ,hσ,?_⟩
    · simp only [sum_add_distrib, ← mul_sum, x.property.2.1, (vertex h i).property.2.1]
      ring
    · intro j hj
      simp [vertex_on h hi j hj, hs _ hj]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fun_prop

@[simp] theorem ray_zero (i : V) (x : Space K) (hx : x ∈ closedStar K i) :
    ray h i x hx (pt 0) = vertex h i := by
  apply Subtype.ext
  funext j
  simp [ray,time,pt]

@[simp] theorem ray_one (i : V) (x : Space K) (hx : x ∈ closedStar K i) :
    ray h i x hx (pt 1) = x := by
  apply Subtype.ext
  funext j
  simp [ray,time,pt]

theorem ray_on {i : V} {x : Space K} {hx : x ∈ closedStar K i} {σ : Finset V}
    (hi : i ∈ σ) (hs : Supported x.val σ) (t : Δ 1) : Supported (ray h i x hx t).val σ := by
  intro j hj
  simp [ray, vertex_on h hi j hj, hs j hj]

/-- The boundary of the cone on a path, using two singular triangles. -/
theorem cone_path (i : V) (p : C(Δ 1, Space K)) (hp : ∀ t, p t ∈ closedStar K i) :
    path (ray h i (p (pt 0)) (hp _)) + path p = path (ray h i (p (pt 1)) (hp _)) := by
  let H : C(Δ 1 × Δ 1, Space K) :=
    ⟨fun z => ray h i (p z.2) (hp _) z.1, by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      change Continuous (fun z : Δ 1 × Δ 1 => (1 - (time z.1).val) * (vertex h i).val j +
        (time z.1).val * (p z.2).val j)
      have ht : Continuous (fun z : Δ 1 × Δ 1 => (time z.1).val) :=
        continuous_subtype_val.comp (time.continuous.comp continuous_fst)
      have hp' : Continuous (fun z : Δ 1 × Δ 1 => (p z.2).val j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp (p.continuous.comp continuous_snd))
      exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul hp')⟩
  have a : along H (pt 0) = ContinuousMap.const _ (vertex h i) :=
    ContinuousMap.ext fun t => ray_zero h i (p t) (hp t)
  have b : along H (pt 1) = p := ContinuousMap.ext fun t => ray_one h i (p t) (hp t)
  have e := square H
  rw [a,b,path_const,zero_add] at e
  exact e

def straight (i j : V) : Paths (Space K) :=
  if e : {i,j} ∈ K then
    path (ray h i (vertex h j) ⟨_,e,by simp,vertex_on h (by simp)⟩)
  else 0

theorem straight_eq {i j : V} (e : {i,j} ∈ K) :
    straight h i j = path (ray h i (vertex h j) ⟨_,e,by simp,vertex_on h (by simp)⟩) :=
  dite_eq_left e

theorem ray_triangle {i j : V} {σ : Finset V} (hσ : σ ∈ K) (hi : i ∈ σ) (hj : j ∈ σ)
    (x : Space K) (hx : Supported x.val σ) (hk : IsComplex K) :
    straight h i j + path (ray h j x ⟨σ,hσ,hj,hx⟩) = path (ray h i x ⟨σ,hσ,hi,hx⟩) := by
  let p := ray h j x ⟨σ,hσ,hj,hx⟩
  have hp (t) : p t ∈ closedStar K i := ⟨σ,hσ,hi,ray_on h hj hx t⟩
  have e := cone_path h i p hp
  have hij := hk.2 (show {i,j} ⊆ σ from insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩) hσ
  rw [straight_eq h hij]
  have a : ∀ {y z : Space K} {hy : y ∈ closedStar K i} {hz : z ∈ closedStar K i},
      y = z → ray h i y hy = ray h i z hz := by rintro y _ _ _ rfl; rfl
  exact (congrArg (fun q => path q + path p) (a (ray_zero h j x _).symm)).trans
    (e.trans (congrArg path (a (ray_one h j x _))))

theorem straight_triangle (hk : IsComplex K) : EdgeCocycle K (straight h) := by
  intro i j k ht
  have hjk := hk.2 (show ({j,k} : Finset V) ⊆ {i,j,k} from subset_insert _ _) ht
  have hik := hk.2 (show ({i,k} : Finset V) ⊆ {i,j,k} from
    insert_subset_iff.mpr ⟨by simp,singleton_subset_iff.mpr (by simp)⟩) ht
  rw [straight_eq h hjk,straight_eq h hik]
  exact ray_triangle h ht (by simp) (by simp) (vertex h k) (vertex_on h (by simp)) hk

theorem straight_diag (hk : IsComplex K) (i : V) : straight h i i = 0 :=
  add_left_cancel (a := straight h i i)
    ((straight_triangle h hk i i i (by simpa using h i)).trans (add_zero _).symm)

theorem straight_skew (hk : IsComplex K) (i j : V) : straight h i j = -straight h j i := by
  by_cases e : {i,j} ∈ K
  · exact eq_neg_of_add_eq_zero_left ((straight_triangle h hk i j i (by
      simpa [insert_comm] using (show {j,i} ∈ K by rwa [Finset.pair_comm]))).trans (straight_diag h hk i))
  · have e' : {j,i} ∉ K := by rwa [Finset.pair_comm]
    simp [straight,e,e']

end Geometry

/-! ## The signed comparison and its kernel -/

section Compare
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Faces V}
  (hk : IsComplex K) (h : FullSupport K)

/-- An edge weight on the entire ambient module, zero on missing edges. -/
def send := edgeLift (straight h) (straight_diag h hk) (straight_skew h hk)

@[simp] theorem send_edge (i j : V) : send hk h (edge i j) = straight h i j :=
  edgeLift_edge _ _ _ _ _

def compareH := onH (K := K) (send hk h) (by
  apply kills_boundaries
  intro x y z hxyz
  rw [send_edge,send_edge,send_edge,← straight_triangle h hk x y z hxyz]
  abel)

omit [Fintype V] in
theorem edge_agree {M : Type*} [AddCommGroup M] (f g : Ambient ℤ V →+ M)
    (he : ∀ i j, {i,j} ∈ K → f (edge i j) = g (edge i j))
    {z : Ambient ℤ V} (hz : z ∈ C ℤ K 1) : f z = g z := by
  have e : C ℤ K 1 ≤ LinearMap.ker ((f - g).toIntLinearMap) := by
    apply edge_test
    intro i j hij
    exact sub_eq_zero.mpr (he i j hij)
  exact sub_eq_zero.mp (show f z - g z = 0 from e hz)

omit [Fintype V] in
theorem edge_triangle :
    EdgeCocycle K (fun i j => (boundaries ℤ K 1).mkQ (edge i j)) := by
  intro i j k hij
  have ht := triangle_boundary hij
  rw [D_triangle] at ht
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rwa [show edge i j + edge j k - edge i k = edge j k - edge i k + edge i j by abel]

def weight (x y : Space K) := (boundaries ℤ K 1).mkQ (edge (pick x) (pick y))

include hk in
theorem weight_local : LocalCocycle (@weight _ _ _ K) :=
  (edge_triangle (K := K)).localize hk

def integrate := descend (integral_triangle (weight_local hk))

theorem integrate_straight {i j : V} (e : {i,j} ∈ K) :
    integrate hk (straight h i j) = (boundaries ℤ K 1).mkQ (edge i j) := by
  rw [straight_eq h e,integrate,descend_path]
  let p := ray h i (vertex h j) (show vertex h j ∈ closedStar K i from
    ⟨_,e,by simp,vertex_on h (by simp)⟩)
  let f (x : Δ 1) := (boundaries ℤ K 1).mkQ (edge i (pick (p x)))
  have hm (x) : pick (p x) ∈ ({i,j} : Finset V) :=
    pick_mem (ray_on h (by simp) (vertex_on h (by simp)) x)
  have he : integral (weight_local hk) p = f (pt 1) - f (pt 0) := by
    apply integral_eq (weight_local hk) p (AddMonoidHom.id _)
    intro x
    exact Eventually.of_forall fun y => eq_sub_of_add_eq' (edge_triangle (K := K) i
      (pick (p x)) (pick (p y)) (hk.2 (insert_subset_iff.mpr ⟨by simp,
        insert_subset_iff.mpr ⟨hm x,singleton_subset_iff.mpr (hm y)⟩⟩) e))
  change integral _ p = _
  rw [he]
  simp [f,p,edge,simplex_double]

/-- Integration recovers every signed one-chain modulo triangle boundaries. -/
theorem integrate_send {a : Ambient ℤ V} (ha : a ∈ C ℤ K 1) :
    integrate hk (send hk h a) = (boundaries ℤ K 1).mkQ a := by
  exact edge_agree (K := K) ((integrate hk).toAddMonoidHom.comp
    (send hk h).toAddMonoidHom) (boundaries ℤ K 1).mkQ.toAddMonoidHom
    (by
      intro i j hij
      change integrate hk (send hk h (edge i j)) = _
      rw [send_edge,integrate_straight hk h hij]
      rfl) ha

theorem compareH_inj : Function.Injective (compareH hk h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a,rfl⟩ := (Bsub ℤ K 1).mkQ_surjective z
  change send hk h a.val = 0 at hz
  have e := integrate_send hk h a.property.1
  rw [hz,map_zero] at e
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((Submodule.Quotient.mk_eq_zero (boundaries ℤ K 1)).mp e.symm)
end Compare

/-! ## Recovering the endpoint differential -/

section Endpoints
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Faces V}
  (hk : IsComplex K) (h : FullSupport K)

/-- Evaluate vertices by adjoining a formal extra vertex, even when V is empty. -/
def evalVertex {M : Type*} [AddCommGroup M] (f : V → M) :=
  let g : Option V → M := fun x => x.elim 0 f
  (edgeLift (fun i j => g j - g i) (by simp) (by intros; abel)).comp
    ((AV_ASM.cone ℤ none).comp (chainMap ℤ some))

omit [Fintype V] [DecidableEq V] in
@[simp] theorem evalVertex_single {M : Type*} [AddCommGroup M] (f : V → M) (i : V) :
    evalVertex f (simplex ℤ [i]) = f i := by
  simp only [evalVertex,LinearMap.comp_apply,chainMap_simplex,cone_simplex,
    List.map_cons,List.map_nil,← show edge (none : Option V) (some i) =
      simplex ℤ [none,some i] from rfl,edgeLift_edge]
  exact sub_zero _

theorem ends_send {a : Ambient ℤ V} (ha : a ∈ C ℤ K 1) :
    ends _ (send hk h a) = evalVertex (fun i => point (vertex h i)) (D ℤ a) := by
  apply edge_agree (K := K) ((ends _).toAddMonoidHom.comp (send hk h).toAddMonoidHom)
    ((evalVertex (fun i => point (vertex h i))).toAddMonoidHom.comp (D ℤ).toAddMonoidHom) _ ha
  intro i j hij
  change ends _ (send hk h (edge i j)) = evalVertex _ (D ℤ (edge i j))
  erw [send_edge,straight_eq h hij,ends_path,ray_zero,ray_one,D_edge,map_sub,
    evalVertex_single,evalVertex_single]

theorem recover_ends {a : Ambient ℤ V} (ha : a ∈ C ℤ K 1) :
    assign (fun p : C(Δ 0, Space K) => simplex ℤ [pick (p (pt 0))])
      (ends _ (send hk h a)) = D ℤ a := by
  let g := assign (fun p : C(Δ 0, Space K) => simplex ℤ [pick (p (pt 0))])
  apply edge_agree (K := K) (g.toAddMonoidHom.comp ((ends _).toAddMonoidHom.comp
    (send hk h).toAddMonoidHom)) (D ℤ).toAddMonoidHom _ ha
  intro i j hij
  change g (ends _ (send hk h (edge i j))) = D ℤ (edge i j)
  erw [send_edge,straight_eq h hij,ends_path,ray_zero,ray_one,map_sub,D_edge]
  simp [g,point]

theorem sends_cycle (z : H ℤ K 1) : compareH hk h z ∈ (incl (Space K)).range := by
  obtain ⟨a,rfl⟩ := (Bsub ℤ K 1).mkQ_surjective z
  rw [in_homology]
  change ends _ (send hk h a.val) = 0
  have ha : D ℤ a.val = 0 := LinearMap.mem_ker.mp a.property.2
  rw [ends_send hk h a.property.1,ha,map_zero]

end Endpoints

/-! ## Every singular cycle comes from signed edges -/

section Surjectivity
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Faces V}
  (hk : IsComplex K) (h : FullSupport K)

omit [DecidableEq V] in
theorem in_star {x : Space K} {i : V} (hi : 0 < x.val i) : x ∈ closedStar K i := by
  obtain ⟨σ,hσ,hs⟩ := x.property.2.2
  exact ⟨σ,hσ,by_contra fun he => hi.ne' (hs i he),hs⟩

def correction (x : Space K) : Paths (Space K) :=
  path (ray h (pick x) x (in_star (pick_pos x)))

/-- Work modulo the subgroup spanned by straight edges while subdividing the path. -/
def edgeGroup := (C ℤ K 1).toAddSubgroup.map (send hk h).toAddMonoidHom

def residue := QuotientAddGroup.mk' (edgeGroup hk h)

theorem radius_residue (i : V) (x : Space K) (hx : x ∈ closedStar K i) :
    residue hk h (path (ray h i x hx)) = residue hk h (correction h x) := by
  obtain ⟨σ,hσ,hi,hs⟩ := hx
  have hj := pick_mem hs
  have e := ray_triangle h hσ hi hj x hs hk
  have hz : residue hk h (straight h i (pick x)) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨edge i (pick x), edge_mem (hk.2 (insert_subset_iff.mpr
      ⟨hi,singleton_subset_iff.mpr hj⟩) hσ),send_edge hk h _ _⟩
  erw [← e, map_add, hz, zero_add]
  rfl

private theorem near_blend (a : I) {U : Set I} (ho : IsOpen U) (ha : a ∈ U) :
    ∀ᶠ b in 𝓝 a, ∀ t : Δ 1, blend (time t) a b ∈ U := by
  let f (z : I × Δ 1) := blend (time z.2) a z.1
  have hf : Continuous f :=
    blend_cont (time.continuous.comp continuous_snd) continuous_const continuous_fst
  have he : ({a} : Set I) ×ˢ (Set.univ : Set (Δ 1)) ⊆ f ⁻¹' U := by
    rintro ⟨b,t⟩ ⟨hb,_⟩
    change b = a at hb
    change blend (time t) a b ∈ U
    rw [hb,blend_same]
    exact ha
  obtain ⟨T,_,hT,_,hs,hu,ht⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (ho.preimage hf) he
  filter_upwards [hT.mem_nhds (hs (Set.mem_singleton a))] with b hb
  intro t
  exact ht (show (b,t) ∈ _ from ⟨hb,hu (Set.mem_univ t)⟩)

omit [DecidableEq V] in
theorem small_piece (p : C(Δ 1, Space K)) (a : I) :
    ∃ i, ∀ᶠ b in 𝓝 a, ∀ t, piece p a b t ∈ closedStar K i := by
  let i := pick (p (time.symm a))
  let f (s : I) := (p (time.symm s)).val i
  have hf : Continuous f := (continuous_apply i).comp
    (continuous_subtype_val.comp (p.continuous.comp time.symm.continuous))
  have h₀ : 0 < f a := pick_pos _
  have he := near_blend a (U := {s | 0 < f s}) (isOpen_lt continuous_const hf) h₀
  refine ⟨i,he.mono ?_⟩
  intro b hb t
  exact in_star (x := piece p a b t) (i := i) (hb t)

theorem path_residue (p : C(Δ 1, Space K)) :
    residue hk h (path p) =
      residue hk h (correction h (p (pt 1)) - correction h (p (pt 0))) := by
  let F (a : I) := residue hk h (path (piece p 0 a) - correction h (p (time.symm a)))
  have near (a : I) : ∀ᶠ b in 𝓝 a, F b = F a := by
    obtain ⟨i,hi⟩ := small_piece p a
    filter_upwards [hi] with b hb
    have e := congrArg (residue hk h) (cone_path h i (piece p a b) hb)
    rw [map_add,radius_residue hk h,radius_residue hk h,piece_zero,piece_one,
      path_piece,map_sub] at e
    unfold F
    rw [map_sub,map_sub,← e]
    abel
  have e := constant_of_near F near 1 0
  have h₁ : piece p 0 1 = p := by
    ext t
    have h₁' : blend (time t) 0 1 = time t := by ext; simp [blend]
    simp [piece,h₁']
  have h₀ : piece p 0 0 = ContinuousMap.const _ (p (pt 0)) := by
    ext t
    simp [piece,time,pt]
  unfold F at e
  rw [h₁,h₀,path_const, show time.symm 1 = pt 1 from StdSimplex.homeomorphI_symm_one,
    show time.symm 0 = pt 0 from StdSimplex.homeomorphI_symm_zero, map_sub,map_sub,map_zero] at e
  rw [map_sub,sub_eq_iff_eq_add.mp e]
  abel

private def asLinear {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B] (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := map_add f
  map_smul' n a := by
    have he := Int.cast_smul_eq_zsmul ℤ n a
    have he' := Int.cast_smul_eq_zsmul ℤ n (f a)
    rw [Int.cast_id] at he he'
    rw [RingHom.id_apply,he,he',map_zsmul]

/-- The two endpoint corrections cancel on every cycle, with arbitrary
integer multiplicities. -/
theorem cycle_residue (a : Chain (Space K) 1) (ha : diff _ 0 a = 0) :
    residue hk h (proj _ a) = 0 := by
  let L := asLinear ((residue hk h).comp (proj (Space K)).toAddMonoidHom)
  let R := assign (fun p : C(Δ 0, Space K) => residue hk h (correction h (p (pt 0))))
  have he : L = R.comp (diff _ 0) := by
    apply chain_ext
    intro p
    change residue hk h (path p) = R (diff _ 0 (gen p))
    rw [path_residue,endpoints,map_sub,map_sub]
    simp [R,point]
  change L a = 0
  rw [he,LinearMap.comp_apply,ha,map_zero]

theorem cycle_preimage (z : SingularH (Space K) 1) :
    ∃ b : H ℤ K 1, compareH hk h b = incl _ z := by
  obtain ⟨a,ha,e⟩ := (incl_range _ _).mp (LinearMap.mem_range_self (incl _) z)
  have hm : proj _ a ∈ edgeGroup hk h := (QuotientAddGroup.eq_zero_iff _).mp
    (cycle_residue hk h a ha)
  obtain ⟨c,hc,hp⟩ := hm
  change c ∈ C ℤ K 1 at hc
  change send hk h c = proj _ a at hp
  have hz : ends _ (send hk h c) = 0 := by rw [hp]; exact ha
  have hd : D ℤ c = 0 := by rw [← recover_ends hk h hc,hz,map_zero]
  exact ⟨(Bsub ℤ K 1).mkQ ⟨c,hc,LinearMap.mem_ker.mpr hd⟩,hp.trans e⟩

/-- Straight realization on cycles with values in Mathlib's singular homology. -/
def realizeH : H ℤ K 1 →+ SingularH (Space K) 1 where
  toFun z := (sends_cycle hk h z).choose
  map_zero' := by
    apply incl_inj
    rw [(sends_cycle hk h 0).choose_spec,map_zero,map_zero]
  map_add' x y := by
    apply incl_inj
    rw [(sends_cycle hk h (x+y)).choose_spec,map_add,map_add,
      (sends_cycle hk h x).choose_spec,(sends_cycle hk h y).choose_spec]

theorem incl_realizeH (z : H ℤ K 1) : incl _ (realizeH hk h z) = compareH hk h z :=
  (sends_cycle hk h z).choose_spec

/-- Degree-one integral comparison for every finite complex with its actual
vertices as coordinate set. No connectedness assumption is needed. -/
def simplicialSingularH1 :
    H ℤ K 1 ≃+ SingularH (realization K) 1 :=
  AddEquiv.ofBijective (realizeH hk h) (by
    constructor
    · intro a b e
      apply compareH_inj hk h
      rw [← incl_realizeH,← incl_realizeH,e]
    · intro z
      obtain ⟨a,e⟩ := cycle_preimage hk h z
      exact ⟨a,incl_inj _ ((incl_realizeH hk h a).trans e)⟩)

theorem simplicialSingularH1_mk (a : cycles ℤ K 1) :
    incl _ (simplicialSingularH1 hk h ((Bsub ℤ K 1).mkQ a)) = send hk h a.val :=
  incl_realizeH hk h _

/-- Characterization of the inverse on representatives. The integral takes
values in the ambient signed module modulo the actual triangle boundaries. -/
theorem simplicialSingularH1_symm_eq (z : SingularH (realization K) 1) (a : cycles ℤ K 1) :
    (simplicialSingularH1 hk h).symm z = (Bsub ℤ K 1).mkQ a ↔
      integrate hk (incl _ z) = (boundaries ℤ K 1).mkQ a.val := by
  obtain ⟨b,hb⟩ := (Bsub ℤ K 1).mkQ_surjective ((simplicialSingularH1 hk h).symm z)
  have he : z = simplicialSingularH1 hk h ((Bsub ℤ K 1).mkQ b) := by
    rw [hb,AddEquiv.apply_symm_apply]
  rw [← hb,he,simplicialSingularH1_mk,integrate_send hk h b.property.1]
  exact (Submodule.Quotient.eq (Bsub ℤ K 1)).trans
    (Submodule.Quotient.eq (boundaries ℤ K 1)).symm

end Surjectivity

/-! ## Removing unused coordinates -/

section Ambient
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Faces V}

private def emptyEquiv (he : IsEmpty ↥(vertices K)) :
    H ℤ K 1 ≃+ SingularH (realization K) 1 := by
  have ha : C ℤ K 1 ≤ ⊥ := by
    apply edge_test
    intro i j hij
    exact (he.false ⟨i,mem_biUnion.mpr ⟨_,hij,by simp⟩⟩).elim
  have hb (x : Space K) : False := by
    obtain ⟨σ,hσ,hs⟩ := x.property.2.2
    exact he.false ⟨pick x,mem_biUnion.mpr ⟨σ,hσ,pick_mem hs⟩⟩
  have hf : proj (Space K) = 0 := by
    apply chain_ext
    intro p
    exact (hb (p (pt 0))).elim
  refine AddEquiv.ofBijective (0 : H ℤ K 1 →+ SingularH (realization K) 1) ⟨?_,?_⟩
  · intro x y _
    obtain ⟨a,rfl⟩ := (Bsub ℤ K 1).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (Bsub ℤ K 1).mkQ_surjective y
    exact congrArg _ (Subtype.ext ((show a.val = 0 from ha a.property.1).trans
      (show b.val = 0 from ha b.property.1).symm) : a = b)
  · intro z
    obtain ⟨a,_,e⟩ := (incl_range (Space K) _).mp (LinearMap.mem_range_self _ z)
    refine ⟨0,incl_inj (Space K) ?_⟩
    rw [← e,hf,map_zero,map_zero,LinearMap.zero_apply]

private def restrictVertices (hk : IsComplex K) [Nonempty ↥(vertices K)] :
    H ℤ K 1 ≃+ H ℤ (onVertices K) 1 := by
  let i : ↥(vertices K) → V := Subtype.val
  let p := Function.invFun i
  have hi : Function.LeftInverse p i := Function.leftInverse_invFun Subtype.val_injective
  have he (σ : Finset V) (hσ : σ ∈ K) : σ.image (i ∘ p) = σ := by
    refine (image_congr (g := id) ?_).trans image_id
    intro x hx
    let y : ↥(vertices K) := ⟨x,mem_biUnion.mpr ⟨σ,hσ,hx⟩⟩
    exact congrArg i (hi y)
  have hc : Comparison K (onVertices K) i p := by
    refine ⟨hk,(onVertices_complex hk).1,fun _ hσ => (mem_filter.mp hσ).2,?_,
      fun _ _ x _ => hi x,?_⟩
    · intro σ hσ
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change (σ.image p).image i ∈ K
      rw [image_image,he σ hσ]
      exact hσ
    · intro σ hσ
      rw [he σ hσ,image_id,union_idempotent]
      exact hσ
  exact (hc.iso ℤ 1).toAddEquiv

/-- The comparison for arbitrary finite ambient vertex sets, including
unused coordinates and the complex with no vertices. -/
def homologyIso (hk : IsComplex K) : H ℤ K 1 ≃+ SingularH (realization K) 1 := by
  by_cases hn : Nonempty ↥(vertices K)
  · have hc := (onVertices_complex hk).1
    have hs := (onVertices_complex hk).2
    have e : Space K ≃ₜ Space (onVertices K) := by
      have ee := uncopy Subtype.val (Subtype.val_injective (p := (· ∈ vertices K))) (onVertices K)
      rw [onVertices_copy] at ee
      exact ee
    exact ((restrictVertices hk).trans (simplicialSingularH1 hc hs)).trans
      (singularEquiv e.symm.toHomotopyEquiv 1).toAddEquiv
  · exact emptyEquiv (not_nonempty_iff.mp hn)

end Ambient

/-! ## Example 4.2 -/

open Spheres Icosahedron

/-- The signed computation uses the ten triangles of the six-vertex plane. -/
def planeH1 : SingularH Plane 1 ≃+ ZMod 2 :=
  (simplicialSingularH1 RP.complex_B plane_support).symm.trans RP.integralH1

def rp2H1 : SingularH RP2 1 ≃+ ZMod 2 :=
  (singularEquiv planeHomeomorph.symm.toHomotopyEquiv 1).toAddEquiv.trans planeH1

/-- Collapse, remove the unused coordinates, then compute with signed edges. -/
def avalancheH1 : SingularH Avalanche 1 ≃+ ZMod 2 :=
  (singularEquiv avalancheToPlane 1).toAddEquiv.trans planeH1

theorem avalanche_two_torsion :
    ∃ z : SingularH Avalanche 1, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  refine ⟨avalancheH1.symm 1, (map_ne_zero_iff _ avalancheH1.symm.injective).mpr one_ne_zero, ?_⟩
  rw [← map_nsmul,show (2 : ℕ) • (1 : ZMod 2) = 0 by decide,map_zero]

/-- Relabel a complex by an equivalence of finite coordinate types. -/
private theorem relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    {K : Faces V} (hk : IsComplex K) (e : V ≃ W) :
    Comparison (copyFaces e K) K e e.symm := by
  have hc : IsComplex (copyFaces e K) := by
    refine ⟨mem_copyFaces.mpr ⟨∅,hk.1,image_empty e⟩,?_⟩
    intro τ σ h hσ
    obtain ⟨s,hs,rfl⟩ := mem_copyFaces.mp hσ
    obtain ⟨t,ht,rfl⟩ := subset_image_iff.mp h
    exact mem_copyFaces.mpr ⟨t,hk.2 ht hs,rfl⟩
  refine ⟨hc,hk,fun τ ht => mem_copyFaces.mpr ⟨τ,ht,rfl⟩,?_,
    fun _ _ x _ => e.symm_apply_apply x,?_⟩
  · intro σ hσ
    obtain ⟨s,hs,rfl⟩ := mem_copyFaces.mp hσ
    rwa [image_image, e.symm_comp_self, image_id]
  · intro σ hσ
    rwa [e.self_comp_symm,image_id,union_idempotent]

/-- Mathlib's singular homology functor fixes a universe. Relabel by
a finite ordinal to transport across a homotopy equivalence from a small
space, and use the signed comparison to return to the original universe. -/
def singularFromSmall {X : Type} [TopologicalSpace X]
    {V : Type u} [Fintype V] [DecidableEq V] {K : Faces V}
    (hk : IsComplex K) (e : X ≃ₕ realization K) :
    SingularH X 1 ≃+ SingularH (realization K) 1 :=
  let f := Fintype.equivFin V
  let c := relabel hk f
  let g := e.trans (uncopy f f.injective K).symm.toHomotopyEquiv
  (((singularEquiv g 1).toAddEquiv.trans (homologyIso c.source).symm).trans
    (c.iso ℤ 1).toAddEquiv).trans (homologyIso hk)

section Wedges
variable {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)

/-- The empty wedge and zero-dimensional summands are allowed. -/
def wedgeH1 : H ℤ (Wedge.complex d) 1 ≃+ SingularH (WedgeSpace d) 1 :=
  (simplicialSingularH1 (Wedge.isComplex d) (Wedge.fullSupport d)).trans
    (singularEquiv (wedgeHomeomorph d).symm.toHomotopyEquiv 1).toAddEquiv

theorem wedge_singular_free : Module.Free ℤ (SingularH (WedgeSpace d) 1) := by
  let _ := wedge_H₁_free d
  exact Module.Free.of_equiv (wedgeH1 d).toIntLinearEquiv

theorem wedge_no_two_torsion :
    ¬ ∃ z : SingularH (WedgeSpace d) 1, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  let _ := wedge_singular_free d
  rintro ⟨z,hz,he⟩
  let b := Module.Free.chooseBasis ℤ (SingularH (WedgeSpace d) 1)
  apply hz
  apply b.repr.injective
  rw [map_zero]
  ext i
  rw [two_nsmul] at he
  have hi := congrArg (fun w => b.repr w i) he
  simp only [map_add, Finsupp.add_apply, map_zero, Finsupp.zero_apply] at hi ⊢
  omega

/-- A homotopy equivalence would carry the nonzero order-two singular
class to a nonzero order-two class in a free abelian group. -/
theorem avalanche_non_wedge_via_singular : ¬ Nonempty (Avalanche ≃ₕ WedgeSpace d) := by
  rintro ⟨e⟩
  let g := e.trans (wedgeHomeomorph d).toHomotopyEquiv
  let f := (singularFromSmall (Wedge.isComplex d) g).trans
    (singularEquiv (wedgeHomeomorph d).symm.toHomotopyEquiv 1).toAddEquiv
  obtain ⟨z,hz,he⟩ := avalanche_two_torsion
  exact wedge_no_two_torsion d
    ⟨f z,(map_ne_zero_iff f f.injective).mpr hz,by rw [← map_nsmul,he,map_zero]⟩

theorem example_4_2 :
    Nonempty (SingularH Avalanche 1 ≃+ ZMod 2) ∧
    (∃ z : SingularH Avalanche 1, z ≠ 0 ∧ (2 : ℕ) • z = 0) ∧
    Module.Free ℤ (SingularH (WedgeSpace d) 1) ∧
    ¬ Nonempty (Avalanche ≃ₕ WedgeSpace d) :=
  ⟨⟨avalancheH1⟩,avalanche_two_torsion,wedge_singular_free d,
    avalanche_non_wedge_via_singular d⟩

end Wedges

end Proofs.AvalancheRealization.AV_B2
