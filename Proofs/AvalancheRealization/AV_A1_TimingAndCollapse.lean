import Mathlib

/-! # Avalanche complexes on trees

Face families include the empty face. Ambient types provide coordinates only:
the actual vertices are exactly the singleton faces. Times and path positions
are zero based, so position `j` is the paper's vertex with subscript `j+1`.
-/

noncomputable section
open Finset
open scoped Classical
namespace Proofs.AvalancheRealization.AV_A1

variable {X V : Type*} {m : ℕ}

abbrev Faces (X : Type*) := Finset (Finset X)

def IsComplex (L : Faces X) : Prop :=
  ∅ ∈ L ∧ ∀ ⦃τ σ⦄, τ ⊆ σ → σ ∈ L → τ ∈ L

def vertices [DecidableEq X] (L : Faces X) := L.biUnion id

def induced [DecidableEq X] (L : Faces X) (U : Finset X) := L.filter (· ⊆ U)

section Families
variable [Fintype X] [DecidableEq X]

def generated (F : Fin m → Finset X) (r : ℕ) : Faces X :=
  univ.filter fun τ => ∃ t : Fin m, t.val ≤ r ∧ τ ⊆ F t

@[simp] theorem mem_generated {F : Fin m → Finset X} {r : ℕ} {τ : Finset X} :
    τ ∈ generated F r ↔ ∃ t : Fin m, t.val ≤ r ∧ τ ⊆ F t := by
  simp [generated]

theorem generated_mono (F : Fin m → Finset X) {r s : ℕ} (h : r ≤ s) :
    generated F r ⊆ generated F s := by
  intro τ hτ
  obtain ⟨t, ht, he⟩ := mem_generated.mp hτ
  exact mem_generated.mpr ⟨t, ht.trans h, he⟩

theorem generated_complex (F : Fin m → Finset X) (hm : 0 < m) (r : ℕ) :
    IsComplex (generated F r) := by
  refine ⟨mem_generated.mpr ⟨⟨0, hm⟩, Nat.zero_le _, empty_subset _⟩, ?_⟩
  intro τ σ h hσ
  obtain ⟨t, ht, he⟩ := mem_generated.mp hσ
  exact mem_generated.mpr ⟨t, ht, h.trans he⟩

end Families

/-! ## Directed graphs and parallel dynamics -/

structure Digraph (X : Type*) where
  edge : X → X → Prop
  loopless : ∀ x, ¬ edge x x

namespace Digraph

def underlying (G : Digraph X) : SimpleGraph X where
  Adj x y := G.edge x y ∨ G.edge y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => G.loopless x (h.elim id id)⟩

variable [Fintype X] (G : Digraph X)

def outdeg (x : X) : ℕ := (univ.filter (G.edge x)).card

structure SinkDirectedTree (s : X) : Prop where
  root : G.outdeg s = 0
  unit : ∀ x, x ≠ s → G.outdeg x = 1
  directed : ∀ x, Relation.ReflTransGen G.edge x s
  tree : G.underlying.IsTree

def firing (c : X → ℕ) : Finset X :=
  univ.filter fun x => 0 < G.outdeg x ∧ G.outdeg x ≤ c x

def step (c : X → ℕ) (x : X) : ℕ :=
  (c x - if x ∈ G.firing c then G.outdeg x else 0) +
    (univ.filter fun y => y ∈ G.firing c ∧ G.edge y x).card

def config (c : X → ℕ) : ℕ → X → ℕ
  | 0 => c
  | r + 1 => G.step (config c r)

def sigma (c : X → ℕ) (r : ℕ) := G.firing (G.config c r)

def Stable (c : X → ℕ) := G.firing c = ∅

theorem dynamics (c : X → ℕ) (r : ℕ) (x : X) :
    G.config c (r+1) x =
      (G.config c r x - if x ∈ G.sigma c r then G.outdeg x else 0) +
      ∑ y, (if y ∈ G.sigma c r ∧ G.edge y x then 1 else 0) := by
  rw [← card_filter]
  rfl

theorem stable_step {c : X → ℕ} (h : G.Stable c) : G.step c = c := by
  funext x
  simp [step, show G.firing c = ∅ from h]

variable [DecidableEq X]

def avalanchePrefix (c : X → ℕ) (r : ℕ) : Faces X :=
  univ.filter fun τ => ∃ t ≤ r, τ ⊆ G.sigma c t

def avalanche (c : X → ℕ) : Faces X :=
  univ.filter fun τ => ∃ r, τ ∈ G.avalanchePrefix c r

@[simp] theorem mem_prefix {c : X → ℕ} {r : ℕ} {τ : Finset X} :
    τ ∈ G.avalanchePrefix c r ↔ ∃ t ≤ r, τ ⊆ G.sigma c t := by
  simp [avalanchePrefix]

@[simp] theorem mem_avalanche {c : X → ℕ} {τ : Finset X} :
    τ ∈ G.avalanche c ↔ ∃ t, τ ⊆ G.sigma c t := by
  simp only [avalanche, mem_filter, mem_univ, true_and, mem_prefix]
  exact ⟨fun ⟨_, t, _, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨t, t, le_rfl, ht⟩⟩

theorem prefix_mono (c : X → ℕ) {r s : ℕ} (h : r ≤ s) :
    G.avalanchePrefix c r ⊆ G.avalanchePrefix c s := by
  intro τ hτ
  obtain ⟨t, ht, he⟩ := G.mem_prefix.mp hτ
  exact G.mem_prefix.mpr ⟨t, ht.trans h, he⟩

theorem prefix_complex (c : X → ℕ) (r : ℕ) : IsComplex (G.avalanchePrefix c r) := by
  refine ⟨G.mem_prefix.mpr ⟨0, Nat.zero_le _, empty_subset _⟩, ?_⟩
  intro τ σ h hσ
  obtain ⟨t, ht, he⟩ := G.mem_prefix.mp hσ
  exact G.mem_prefix.mpr ⟨t, ht, h.trans he⟩

theorem avalanche_complex (c : X → ℕ) : IsComplex (G.avalanche c) := by
  refine ⟨G.mem_avalanche.mpr ⟨0, empty_subset _⟩, ?_⟩
  intro τ σ h hσ
  obtain ⟨t, ht⟩ := G.mem_avalanche.mp hσ
  exact G.mem_avalanche.mpr ⟨t, h.trans ht⟩

theorem mem_vertices (c : X → ℕ) (x : X) :
    x ∈ vertices (G.avalanche c) ↔ ∃ r, x ∈ G.sigma c r := by
  rw [vertices, mem_biUnion]
  constructor
  · rintro ⟨τ, h, hx⟩
    obtain ⟨r, hr⟩ := G.mem_avalanche.mp h
    exact ⟨r, hr hx⟩
  · rintro ⟨r, hr⟩
    exact ⟨_, G.mem_avalanche.mpr ⟨r, Subset.rfl⟩, hr⟩

theorem sink_excluded (c : X → ℕ) {s : X} (hs : G.outdeg s = 0) :
    s ∉ vertices (G.avalanche c) := by
  simp [G.mem_vertices, sigma, firing, hs]

end Digraph

/-! A parent map strictly decreasing in height gives a directed tree.
For the undirected edge count, each edge is indexed by its higher endpoint. -/

section Parent
variable [Fintype X] (s : X) (p : X → X) (d : X → ℕ)
  (hd : ∀ x, x ≠ s → d (p x) < d x)

def parentGraph (hd : ∀ x, x ≠ s → d (p x) < d x) : Digraph X where
  edge x y := x ≠ s ∧ p x = y
  loopless x h := (Nat.ne_of_lt (hd x h.1)) (congrArg d h.2)

include hd in
theorem parent_tree : (parentGraph s p d hd).SinkDirectedTree s := by
  let G := parentGraph s p d hd
  have reaches (x : X) : Relation.ReflTransGen G.edge x s ∧ G.underlying.Reachable x s := by
    induction x using WellFounded.induction (measure d).wf with
    | h x ih =>
      by_cases h : x = s
      · subst x
        exact ⟨.refl, .refl _⟩
      have e : G.edge x (p x) := ⟨h, rfl⟩
      obtain ⟨h₁, h₂⟩ := ih (p x) (hd x h)
      have adj : G.underlying.Adj x (p x) := Or.inl e
      exact ⟨.head e h₁, adj.reachable.trans h₂⟩
  refine ⟨?_, ?_, fun x => (reaches x).1, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩⟩
  · simp [Digraph.outdeg, parentGraph]
  · intro x hx
    simp [Digraph.outdeg, parentGraph, hx]
    exact card_eq_one.mpr ⟨p x, by ext y; simp [eq_comm]⟩
  · let : Nonempty X := ⟨s⟩
    exact ⟨fun x y => (reaches x).2.trans (reaches y).2.symm⟩
  · let f : {x // x ≠ s} → ↥G.underlying.edgeSet :=
      fun x => ⟨s(x.val, p x.val), Or.inl ⟨x.property, rfl⟩⟩
    have hinj : Function.Injective f := by
      intro x y e
      have he : s(x.val, p x.val) = s(y.val, p y.val) := congrArg Subtype.val e
      rcases Sym2.eq_iff.mp he with h | h
      · exact Subtype.ext h.1
      · have h₁ := hd x x.property
        have h₂ := hd y y.property
        rw [h.2] at h₁
        rw [← h.1] at h₂
        exact False.elim (lt_asymm h₁ h₂)
    have hsurj : Function.Surjective f := by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        change (x ≠ s ∧ p x = y) ∨ (y ≠ s ∧ p y = x) at he
        rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact ⟨⟨x, h⟩, rfl⟩
        · exact ⟨⟨y, h⟩, Subtype.ext Sym2.eq_swap⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [show univ.filter (fun x => x ≠ s) = (univ : Finset X).erase s by
          ext x; simp, card_erase_add_one (mem_univ s), card_univ]

end Parent

/-! ## Private paths and exact times

An incidence is also the label of one initial grain. Its location at time
`r ≤ t` is on the private path for `r < t` and on the base at time `t`.
There is no path vertex for an incidence at time zero. -/

variable (F : Fin m → Finset V)

abbrev Incidence := Σ t : Fin m, ↥(F t)
abbrev PathVertex := Σ i : Incidence F, Fin i.1.val
abbrev Node := Option (V ⊕ PathVertex F)

def base (v : V) : Node F := some (.inl v)
def path (i : Incidence F) (j : Fin i.1.val) : Node F := some (.inr ⟨i, j⟩)

theorem base_injective : Function.Injective (base F) := by
  intro v w h
  simpa [base] using h

def loc (i : Incidence F) (r : ℕ) : Node F :=
  if h : r < i.1.val then path F i ⟨r, h⟩ else base F i.2.val

def parent : Node F → Node F
  | none => none
  | some (.inl _) => none
  | some (.inr ⟨i, j⟩) => loc F i (j.val + 1)

def depth : Node F → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr ⟨i, j⟩) => i.1.val - j.val + 1

theorem depth_lt (x : Node F) (hx : x ≠ none) :
    depth F (parent F x) < depth F x := by
  rcases x with _ | (v | ⟨i, j⟩)
  · contradiction
  · exact Nat.zero_lt_one
  · simp only [parent, loc]
    split <;> simp only [path, base, depth] <;> omega

def tree := parentGraph none (parent F) (depth F) (depth_lt F)

theorem path_step (i : Incidence F) (j : Fin i.1.val) :
    (tree F).edge (path F i j) (loc F i (j.val + 1)) := ⟨by simp [path], rfl⟩

theorem base_step (v : V) : (tree F).edge (base F v) none := ⟨by simp [base], rfl⟩

theorem loc_ne_sink (i : Incidence F) (r : ℕ) : loc F i r ≠ none := by
  unfold loc
  split <;> simp [path, base]

theorem route_unique {r : ℕ} {i k : Incidence F} (hi : r ≤ i.1.val)
    (hk : r ≤ k.1.val) (he : loc F i r = loc F k r) : i = k := by
  unfold loc at he
  split at he <;> split at he
  · exact congrArg Sigma.fst (Sum.inr.inj (Option.some.inj he))
  · cases he
  · cases he
  · rcases i with ⟨t, v⟩
    rcases k with ⟨u, w⟩
    have htu : t = u := by apply Fin.ext; simp_all only; omega
    subst u
    have hvw : v = w := Subtype.ext (base_injective F he)
    rw [hvw]

def Active (r : ℕ) (x : Node F) : Prop :=
  ∃ i : Incidence F, r ≤ i.1.val ∧ loc F i r = x

def initial (x : Node F) : ℕ := if Active F 0 x then 1 else 0

theorem initial_binary (x : Node F) : initial F x = 0 ∨ initial F x = 1 := by
  unfold initial
  split <;> simp

theorem inactive_sink (r : ℕ) : ¬ Active F r none := by
  rintro ⟨i, _, he⟩
  exact loc_ne_sink F i r he

theorem sender_iff {x y : Node F} (hx : x ≠ none) (r : ℕ) :
    Active F r y ∧ (tree F).edge y x ↔
      ∃ i : Incidence F, r+1 ≤ i.1.val ∧ loc F i (r+1) = x ∧ loc F i r = y := by
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, _, he⟩
    by_cases h : r < i.1.val
    · refine ⟨i, h, ?_, rfl⟩
      rw [loc, dite_eq_left h] at he
      exact he
    · rw [loc, dite_eq_right h] at he
      exact (hx he.symm).elim
  · rintro ⟨i, hi, rfl, rfl⟩
    refine ⟨⟨i, Nat.le_of_succ_le hi, rfl⟩, loc_ne_sink F i r, ?_⟩
    rw [loc, dite_eq_left (show r < i.1.val from hi)]
    rfl

variable [Fintype V]

theorem tree_directed : (tree F).SinkDirectedTree none :=
  parent_tree none (parent F) (depth F) (depth_lt F)

theorem vertex_count :
    Fintype.card (Node F) = 1 + Fintype.card V + ∑ t : Fin m, t.val * (F t).card := by
  simp only [Node, PathVertex, Incidence, Fintype.card_option, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_coe,
    smul_eq_mul, mul_comm]
  omega

theorem grain_count : ∑ x, initial F x = ∑ t, (F t).card := by
  have hf : Function.Injective (fun i : Incidence F => loc F i 0) :=
    fun _ _ h => route_unique F (Nat.zero_le _) (Nat.zero_le _) h
  have hset : univ.filter (Active F 0) = univ.image (fun i : Incidence F => loc F i 0) := by
    ext x
    simp [Active]
  unfold initial
  rw [← card_filter, hset, card_image_of_injective _ hf, card_univ]
  simp [Incidence, Fintype.card_sigma]

theorem incoming (r : ℕ) {x : Node F} (hx : x ≠ none) :
    (univ.filter fun y => Active F r y ∧ (tree F).edge y x).card =
      if Active F (r+1) x then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨i, hi, he⟩ := h
    refine card_eq_one.mpr ⟨loc F i r, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _, (sender_iff F hx r).mpr ⟨i, hi, he, rfl⟩⟩
    · intro y hy
      obtain ⟨k, hk, he', rfl⟩ := (sender_iff F hx r).mp (mem_filter.mp hy).2
      rw [route_unique F hk hi (he'.trans he.symm)]
  · rename_i h
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro y hy
    obtain ⟨k, hk, he, _⟩ := (sender_iff F hx r).mp (mem_filter.mp hy).2
    exact h ⟨k, hk, he⟩

theorem sigma_of_config {r : ℕ}
    (h : ∀ x, x ≠ none → (tree F).config (initial F) r x = if Active F r x then 1 else 0)
    (x : Node F) : x ∈ (tree F).sigma (initial F) r ↔ Active F r x := by
  by_cases hx : x = none
  · subst x
    simp [Digraph.sigma, Digraph.firing, (tree_directed F).root, inactive_sink]
  · rw [Digraph.sigma, Digraph.firing, mem_filter, (tree_directed F).unit x hx, h x hx]
    by_cases ha : Active F r x <;> simp [ha]

theorem config_timing (r : ℕ) (x : Node F) (hx : x ≠ none) :
    (tree F).config (initial F) r x = if Active F r x then 1 else 0 := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    have hs (y : Node F) :
        y ∈ (tree F).firing ((tree F).config (initial F) r) ↔ Active F r y :=
      sigma_of_config F ih y
    rw [Digraph.config, Digraph.step, (tree_directed F).unit x hx, ih x hx]
    simp only [hs, Nat.sub_self, zero_add, incoming F r hx]

theorem sigma_iff (r : ℕ) (x : Node F) :
    x ∈ (tree F).sigma (initial F) r ↔ Active F r x :=
  sigma_of_config F (config_timing F r) x

theorem binary (r : ℕ) (x : Node F) (hx : x ≠ none) :
    (tree F).config (initial F) r x = 0 ∨ (tree F).config (initial F) r x = 1 := by
  rw [config_timing F r x hx]
  split <;> simp

theorem stable_from {r : ℕ} (hr : m ≤ r) :
    (tree F).Stable ((tree F).config (initial F) r) := by
  change (tree F).sigma (initial F) r = ∅
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, hi, _⟩ := (sigma_iff F r x).mp hx
  exact (Nat.not_le_of_gt i.1.isLt) (hr.trans hi)

variable [DecidableEq V]

def marked (t : Fin m) := (F t).image (base F)
def distinguished := univ.image (base F)

def delays (r : ℕ) : Finset (Node F) :=
  univ.filter fun x => ∃ (i : Incidence F) (h : r < i.1.val), path F i ⟨r, h⟩ = x

@[simp] theorem mem_delays {r : ℕ} {x : Node F} :
    x ∈ delays F r ↔ ∃ (i : Incidence F) (h : r < i.1.val), path F i ⟨r, h⟩ = x := by
  simp [delays]

theorem delays_disjoint : Pairwise fun r t => Disjoint (delays F r) (delays F t) := by
  intro r t h
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := (mem_delays F).mp hx
  obtain ⟨k, hk, e⟩ := (mem_delays F).mp hy
  have he := congrArg (fun z : PathVertex F => z.2.val) (Sum.inr.inj (Option.some.inj e))
  exact h he.symm

theorem delays_outside (r : ℕ) : Disjoint (delays F r) (distinguished F) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := (mem_delays F).mp hx
  obtain ⟨v, _, e⟩ := mem_image.mp hy
  cases e

theorem marked_subset (t : Fin m) : marked F t ⊆ distinguished F :=
  image_mono (base F) (subset_univ _)

theorem timing (t : Fin m) :
    (tree F).sigma (initial F) t.val = marked F t ∪ delays F t.val := by
  ext x
  rw [sigma_iff, mem_union, mem_delays, marked, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases hi.eq_or_lt with e | h
    · left
      have ht : t = i.1 := Fin.ext e
      subst t
      exact ⟨i.2, i.2.property, by simp [loc]⟩
    · exact Or.inr ⟨i, h, by rw [loc, dite_eq_left h]⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨⟨t, v, hv⟩, le_rfl, by simp [loc]⟩
    · exact ⟨i, hi.le, by rw [loc, dite_eq_left hi]⟩

omit [DecidableEq V] in
theorem path_fires (i : Incidence F) (j : Fin i.1.val) (r : ℕ) :
    path F i j ∈ (tree F).sigma (initial F) r ↔ r = j.val := by
  rw [sigma_iff]
  constructor
  · rintro ⟨k, _, e⟩
    unfold loc at e
    split at e
    · exact congrArg (fun z : PathVertex F => z.2.val) (Sum.inr.inj (Option.some.inj e))
    · cases e
  · rintro rfl
    exact ⟨i, j.isLt.le, by rw [loc, dite_eq_left j.isLt]⟩

theorem base_fires (t : Fin m) (v : V) :
    base F v ∈ (tree F).sigma (initial F) t.val ↔ v ∈ F t := by
  rw [timing, mem_union, marked, mem_image, mem_delays]
  simp [base, path]

omit [DecidableEq V] in
theorem initial_path (i : Incidence F) (j : Fin i.1.val) :
    initial F (path F i j) = if j.val = 0 then 1 else 0 := by
  have h := (sigma_iff F 0 (path F i j)).symm.trans (path_fires F i j 0)
  simp only [initial, h, eq_comm]

theorem initial_base (hm : 0 < m) (v : V) :
    initial F (base F v) = if v ∈ F ⟨0, hm⟩ then 1 else 0 := by
  have h := (sigma_iff F 0 (base F v)).symm.trans (base_fires F ⟨0, hm⟩ v)
  simp only [initial, h]

omit [Fintype V] [DecidableEq V] in
theorem initial_sink : initial F none = 0 := by simp [initial, inactive_sink]

theorem last_firing (hm : 0 < m) (hne : ∀ t, (F t).Nonempty) :
    ((tree F).sigma (initial F) (m-1)).Nonempty := by
  let t : Fin m := ⟨m-1, by omega⟩
  obtain ⟨v, hv⟩ := hne t
  exact ⟨base F v, (base_fires F t v).mpr hv⟩

def enlarged [DecidableEq X] (B D : Fin m → Finset X) (t : Fin m) := B t ∪ D t

theorem prefix_eq (r : ℕ) (hr : r < m) :
    (tree F).avalanchePrefix (initial F) r =
      generated (enlarged (marked F) (fun t => delays F t.val)) r := by
  ext τ
  rw [Digraph.mem_prefix, mem_generated]
  constructor
  · rintro ⟨t, ht, h⟩
    let u : Fin m := ⟨t, ht.trans_lt hr⟩
    refine ⟨u, ht, ?_⟩
    unfold enlarged
    rw [← timing]
    exact h
  · rintro ⟨t, ht, h⟩
    exact ⟨t.val, ht, by rw [timing]; simpa only [enlarged] using h⟩

theorem full_eq (hm : 0 < m) :
    (tree F).avalanche (initial F) = (tree F).avalanchePrefix (initial F) (m-1) := by
  ext τ
  rw [Digraph.mem_avalanche, Digraph.mem_prefix]
  constructor
  · rintro ⟨t, ht⟩
    by_cases h : t < m
    · exact ⟨t, by omega, ht⟩
    · have he : (tree F).sigma (initial F) t = ∅ := stable_from F (by omega : m ≤ t)
      rw [he] at ht
      exact ⟨0, Nat.zero_le _, ht.trans (empty_subset _)⟩
  · exact fun ⟨t, _, h⟩ => ⟨t, h⟩

/-! ## Elementary collapses relative to a subcomplex -/

section Collapse
variable [DecidableEq X] {L M K : Faces X} {x a : X}

def removePair (L : Faces X) (τ : Finset X) (a : X) : Faces X :=
  L.filter fun σ => σ ≠ τ ∧ σ ≠ insert a τ

/-- The top face differs by one vertex and is the only proper coface
in the *current* family. -/
def Elementary (L M : Faces X) : Prop :=
  IsComplex L ∧ IsComplex M ∧ ∃ (τ : Finset X) (a : X),
    τ.Nonempty ∧ a ∉ τ ∧ τ ∈ L ∧ insert a τ ∈ L ∧
    (∀ σ ∈ L, τ ⊂ σ → σ = insert a τ) ∧ M = removePair L τ a

/-- Each step explicitly retains every face of the target. -/
inductive Collapses : Faces X → Faces X → Prop
  | refl (K : Faces X) : Collapses K K
  | step {L M K : Faces X} : Elementary L M → K ⊆ M → Collapses M K → Collapses L K

theorem Elementary.subset (h : Elementary L M) : M ⊆ L := by
  obtain ⟨_, _, τ, a, _, _, _, _, _, rfl⟩ := h
  exact filter_subset _ _

theorem Collapses.subset (h : Collapses L K) : K ⊆ L := by
  cases h with
  | refl => exact Subset.rfl
  | step he hk _ => exact hk.trans he.subset

theorem Collapses.trans (h : Collapses L M) (g : Collapses M K) : Collapses L K := by
  induction h with
  | refl => exact g
  | step he hm _ ih => exact .step he (g.subset.trans hm) (ih g)

def withoutVertex (L : Faces X) (x : X) := L.filter fun τ => x ∉ τ

def Dominates (L : Faces X) (x a : X) : Prop :=
  ∀ τ ∈ L, x ∈ τ → insert a τ ∈ L

theorem without_complex (h : IsComplex L) (x : X) : IsComplex (withoutVertex L x) := by
  refine ⟨mem_filter.mpr ⟨h.1, notMem_empty _⟩, ?_⟩
  intro τ σ hs hσ
  obtain ⟨hu, hn⟩ := mem_filter.mp hσ
  exact mem_filter.mpr ⟨h.2 hs hu, fun hx => hn (hs hx)⟩

private theorem pair_complex (h : IsComplex L) {τ : Finset X} (hn : τ.Nonempty)
    (hf : ∀ σ ∈ L, τ ⊂ σ → σ = insert a τ) : IsComplex (removePair L τ a) := by
  refine ⟨mem_filter.mpr ⟨h.1, Ne.symm hn.ne_empty, Ne.symm (insert_nonempty _ _).ne_empty⟩, ?_⟩
  intro ρ σ hs hσ
  obtain ⟨hu, h₁, h₂⟩ := mem_filter.mp hσ
  have hnot : ¬ τ ⊆ σ :=
    fun ht => h₂ (hf σ hu (Finset.ssubset_iff_subset_ne.mpr ⟨ht, Ne.symm h₁⟩))
  refine mem_filter.mpr ⟨h.2 hs hu, ?_, ?_⟩
  · rintro rfl
    exact hnot hs
  · rintro rfl
    exact hnot ((subset_insert _ _).trans hs)

/-- Remove a dominated vertex. The recursive call is on the remaining
complex after deleting a maximal pair, not on the original complex. -/
theorem collapse_vertex {L : Faces X} (h : IsComplex L) (hne : x ≠ a) (hd : Dominates L x a) :
    Collapses L (withoutVertex L x) := by
  by_cases h0 : ∀ σ ∈ L, x ∉ σ
  · have e : withoutVertex L x = L := filter_true_of_mem h0
    rw [e]
    exact .refl _
  push Not at h0
  obtain ⟨ρ, hρ, hxρ⟩ := h0
  let S := L.filter fun σ => x ∈ σ ∧ a ∉ σ
  have hn : S.Nonempty :=
    ⟨ρ.erase a, mem_filter.mpr ⟨h.2 (erase_subset _ _) hρ,
      mem_erase.mpr ⟨hne, hxρ⟩, notMem_erase _ _⟩⟩
  obtain ⟨τ, ht, hmax⟩ := S.exists_max_image Finset.card hn
  obtain ⟨htL, hxt, hat⟩ := mem_filter.mp ht
  have htop := hd τ htL hxt
  have hf : ∀ σ ∈ L, τ ⊂ σ → σ = insert a τ := by
    intro σ hσ hs
    have hsub : τ ⊆ σ := hs.1
    have ha : a ∈ σ := by
      by_contra ha
      exact (not_lt_of_ge (hmax σ (mem_filter.mpr ⟨hσ, hsub hxt, ha⟩))) (card_lt_card hs)
    have hle : τ ⊆ σ.erase a := by
      intro y hy
      exact mem_erase.mpr ⟨fun he => hat (he ▸ hy), hsub hy⟩
    have he : τ = σ.erase a := eq_of_subset_of_card_le hle
      (hmax _ (mem_filter.mpr ⟨h.2 (erase_subset _ _) hσ, hle hxt, notMem_erase _ _⟩))
    rw [he, insert_erase ha]
  let M := removePair L τ a
  have hm : IsComplex M := pair_complex h ⟨x, hxt⟩ hf
  have hel : Elementary L M := ⟨h, hm, τ, a, ⟨x, hxt⟩, hat, htL, htop, hf, rfl⟩
  have hkeep : withoutVertex L x ⊆ M := by
    intro σ hσ
    obtain ⟨hu, hx⟩ := mem_filter.mp hσ
    exact mem_filter.mpr ⟨hu, by rintro rfl; contradiction,
      by rintro rfl; exact hx (mem_insert_of_mem hxt)⟩
  have heq : withoutVertex M x = withoutVertex L x := by
    apply Subset.antisymm
    · intro σ hσ
      obtain ⟨hu, hx⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨hel.subset hu, hx⟩
    · exact fun _ hs => mem_filter.mpr ⟨hkeep hs, (mem_filter.mp hs).2⟩
  have hd' : Dominates M x a := by
    intro σ hσ hx
    obtain ⟨hu, h₁, h₂⟩ := mem_filter.mp hσ
    refine mem_filter.mpr ⟨hd σ hu hx, fun e => hat (e ▸ mem_insert_self a σ), ?_⟩
    intro e
    have hsub : τ ⊆ σ := by
      intro y hy
      have hy' : y ∈ insert a σ := e.symm ▸ mem_insert_of_mem hy
      exact (mem_insert.mp hy').resolve_left (fun he => hat (he ▸ hy))
    exact h₂ (hf σ hu (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm h₁⟩))
  have hlt : M.card < L.card := by
    refine card_lt_card (Finset.ssubset_iff_of_subset hel.subset |>.mpr ⟨τ, htL, ?_⟩)
    simp [M, removePair]
  refine .step hel hkeep ?_
  rw [← heq]
  exact collapse_vertex hm hne hd'
termination_by L.card

/-- Repeated vertex deletion. All chosen partners are in the retained set,
so every still needed pairing survives earlier vertex deletions. -/
theorem collapse_induced {L : Faces X} (h : IsComplex L) (U : Finset X)
    (hd : ∀ x ∈ vertices L, x ∉ U → ∃ a ∈ U, Dominates L x a) :
    Collapses L (induced L U) := by
  by_cases hsub : ∀ τ ∈ L, τ ⊆ U
  · have e : induced L U = L := filter_true_of_mem hsub
    rw [e]
    exact .refl _
  push Not at hsub
  obtain ⟨τ, ht, hbad⟩ := hsub
  obtain ⟨x, hx, hxU⟩ := not_subset.mp hbad
  obtain ⟨a, ha, hdom⟩ := hd x (mem_biUnion.mpr ⟨τ, ht, hx⟩) hxU
  have hne : x ≠ a := fun e => hxU (e.symm ▸ ha)
  let M := withoutVertex L x
  have he : induced M U = induced L U := by
    ext σ
    simp only [induced, M, withoutVertex, mem_filter]
    exact ⟨fun hσ => ⟨hσ.1.1, hσ.2⟩, fun hσ => ⟨⟨hσ.1, fun hy => hxU (hσ.2 hy)⟩, hσ.2⟩⟩
  have hd' : ∀ y ∈ vertices M, y ∉ U → ∃ b ∈ U, Dominates M y b := by
    intro y hy hyU
    obtain ⟨σ, hs, hys⟩ := mem_biUnion.mp hy
    obtain ⟨b, hb, hdb⟩ := hd y (mem_biUnion.mpr ⟨σ, (mem_filter.mp hs).1, hys⟩) hyU
    refine ⟨b, hb, ?_⟩
    intro ρ hr hyr
    obtain ⟨hrL, hxr⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hdb ρ hrL hyr, fun hm =>
      (mem_insert.mp hm).elim (fun e => hxU (e.symm ▸ hb)) hxr⟩
  have hlt : M.card < L.card := by
    refine card_lt_card ((Finset.ssubset_iff_of_subset (filter_subset _ L)).mpr ⟨τ, ht, ?_⟩)
    simp [hx]
  rw [← he]
  exact (collapse_vertex h hne hdom).trans (collapse_induced (without_complex h x) U hd')
termination_by L.card

end Collapse

/-! ## Geometric realizations

Use the subspace of the finite real coordinate space with nonnegative
coordinates of total mass one, supported in a face. The formulas below
are ambient continuous maps, independent of a choice of supporting face. -/

section Geometry
variable [Fintype X] [DecidableEq X] {L K : Faces X}

structure Retraction (L K : Faces X) (q : X → X) : Prop where
  inclusion : K ⊆ L
  simplicial : ∀ τ ∈ L, τ.image q ∈ K
  fixes : ∀ τ ∈ K, ∀ x ∈ τ, q x = x
  contiguous : ∀ τ ∈ L, τ ∪ τ.image q ∈ L

def Supported (w : X → ℝ) (τ : Finset X) : Prop := ∀ x, x ∉ τ → w x = 0

def realization (L : Faces X) : Set (X → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧ ∃ τ ∈ L, Supported w τ}

def push (q : X → X) (w : X → ℝ) (y : X) : ℝ :=
  ∑ x, if q x = y then w x else 0

def deform (q : X → X) (t : unitInterval) (w : X → ℝ) (x : X) : ℝ :=
  (1 - (t : ℝ)) * w x + (t : ℝ) * push q w x

/-- Ambient continuity gives continuity on the subspaces. In particular
the endpoint is the barycentric realization of the simplicial map. -/
structure StrongDeformation (L K : Faces X) (q : X → X) : Prop where
  included : realization K ⊆ realization L
  continuous_q : Continuous (push q)
  retract : Set.MapsTo (push q) (realization L) (realization K)
  continuous_H : Continuous (fun z : unitInterval × (X → ℝ) => deform q z.1 z.2)
  stays : ∀ t, Set.MapsTo (deform q t) (realization L) (realization L)
  start : ∀ w, deform q 0 w = w
  finish : ∀ w, deform q 1 w = push q w
  relative : ∀ t, ∀ w ∈ realization K, deform q t w = w

theorem continuous_push (q : X → X) : Continuous (push q) := by
  apply continuous_pi
  intro y
  unfold push
  apply continuous_finsetSum
  intro x _
  by_cases h : q x = y
  · simpa only [h, ite_true] using (continuous_apply x : Continuous (fun w : X → ℝ => w x))
  · simp only [h, ite_false]
    exact continuous_const

theorem continuous_deform (q : X → X) :
    Continuous (fun z : unitInterval × (X → ℝ) => deform q z.1 z.2) := by
  apply continuous_pi
  intro x
  have ht : Continuous (fun z : unitInterval × (X → ℝ) => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun z : unitInterval × (X → ℝ) => z.2 x) :=
    (continuous_apply x).comp continuous_snd
  have hp : Continuous (fun z : unitInterval × (X → ℝ) => push q z.2 x) :=
    (continuous_apply x).comp ((continuous_push q).comp continuous_snd)
  exact ((continuous_const.sub ht).mul hw).add (ht.mul hp)

theorem push_total (q : X → X) (w : X → ℝ) : ∑ y, push q w y = ∑ x, w x := by
  unfold push
  rw [sum_comm]
  simp

theorem push_support (q : X → X) {w : X → ℝ} {τ : Finset X} (h : Supported w τ) :
    Supported (push q w) (τ.image q) := by
  intro y hy
  apply sum_eq_zero
  intro x _
  split
  · rename_i e
    exact h x (fun hx => hy (mem_image.mpr ⟨x, hx, e⟩))
  · rfl

theorem push_nonneg (q : X → X) {w : X → ℝ} (h : ∀ x, 0 ≤ w x) (y : X) :
    0 ≤ push q w y := by
  apply sum_nonneg
  intro x _
  split
  · exact h x
  · exact le_rfl

theorem push_fixed {q : X → X} (h : Retraction L K q) {w : X → ℝ}
    (hw : w ∈ realization K) : push q w = w := by
  obtain ⟨τ, ht, hs⟩ := hw.2.2
  funext y
  calc
    push q w y = ∑ x, if x = y then w x else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ τ
      · rw [h.fixes τ ht x hx]
      · simp [hs x hx]
    _ = w y := by simp

theorem Retraction.strong {q : X → X} (h : Retraction L K q) : StrongDeformation L K q := by
  refine ⟨?_, continuous_push q, ?_, continuous_deform q, ?_, ?_, ?_, ?_⟩
  · rintro w ⟨hn, ht, τ, hτ, hs⟩
    exact ⟨hn, ht, τ, h.inclusion hτ, hs⟩
  · rintro w ⟨hn, ht, τ, hτ, hs⟩
    exact ⟨push_nonneg q hn, (push_total q w).trans ht, _, h.simplicial τ hτ, push_support q hs⟩
  · rintro t w ⟨hn, ht, τ, hτ, hs⟩
    refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hn x))
      (mul_nonneg t.property.1 (push_nonneg q hn x)), ?_, _, h.contiguous τ hτ, ?_⟩
    · unfold deform
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, push_total, ht]
      ring
    · intro x hx
      have h₁ : x ∉ τ := fun he => hx (mem_union_left _ he)
      have h₂ : x ∉ τ.image q := fun he => hx (mem_union_right _ he)
      simp [deform, hs x h₁, push_support q hs x h₂]
  · intro w
    funext x
    simp [deform]
  · intro w
    funext x
    simp [deform]
  · intro t w hw
    funext x
    unfold deform
    rw [push_fixed h hw]
    ring

end Geometry

/-! ## One projection for the whole filtration (Lemma 2.2) -/

section Private
variable [Fintype X] [DecidableEq X] {B D : Fin m → Finset X} {U : Finset X}

structure PrivateFamily (B D : Fin m → Finset X) (U : Finset X) : Prop where
  nonempty : ∀ t, (B t).Nonempty
  inside : ∀ t, B t ⊆ U
  outside : ∀ t, Disjoint (D t) U
  separate : Pairwise fun i j => Disjoint (D i) (D j)

structure Projection (B D : Fin m → Finset X) (U : Finset X)
    (a : Fin m → X) (q : X → X) : Prop where
  anchors : ∀ t, a t ∈ B t
  fixed : ∀ x ∈ U, q x = x
  private_image : ∀ t, ∀ x ∈ D t, q x = a t

structure PrefixResult (L K : Faces X) (U : Finset X) (q : X → X) : Prop where
  complex : IsComplex L
  target : IsComplex K
  restriction : induced L U = K
  collapse : Collapses L K
  retraction : Retraction L K q
  deformation : StrongDeformation L K q

omit [Fintype X] in
theorem PrivateFamily.projection (h : PrivateFamily B D U) :
    ∃ a q, Projection B D U a q := by
  choose a ha using h.nonempty
  let q (x : X) := if e : ∃ t, x ∈ D t then a e.choose else x
  refine ⟨a, q, ha, ?_, ?_⟩
  · intro x hx
    have hn : ¬ ∃ t, x ∈ D t := by
      rintro ⟨t, ht⟩
      exact disjoint_left.mp (h.outside t) ht hx
    simp [q, hn]
  · intro t x hx
    have he : ∃ i, x ∈ D i := ⟨t, hx⟩
    have hi : he.choose = t := by
      by_contra hn
      exact disjoint_left.mp (h.separate hn) he.choose_spec hx
    rw [show q x = a he.choose by simp only [q, dite_eq_left he], hi]

omit [Fintype X] in
theorem PrivateFamily.unique_block (h : PrivateFamily B D U) {x : X} {i j : Fin m}
    (hx : x ∈ D i) (hy : x ∈ enlarged B D j) : i = j := by
  rcases mem_union.mp hy with hb | hd
  · exact (disjoint_left.mp (h.outside i) hx (h.inside j hb)).elim
  · exact by_contradiction fun hn => disjoint_left.mp (h.separate hn) hx hd

theorem PrivateFamily.restriction (h : PrivateFamily B D U) (r : ℕ) :
    induced (generated (enlarged B D) r) U = generated B r := by
  ext τ
  rw [induced, mem_filter, mem_generated, mem_generated]
  constructor
  · rintro ⟨⟨t, ht, he⟩, hu⟩
    refine ⟨t, ht, ?_⟩
    intro x hx
    exact (mem_union.mp (he hx)).resolve_right
      (fun hd => disjoint_left.mp (h.outside t) hd (hu hx))
  · rintro ⟨t, ht, he⟩
    exact ⟨⟨t, ht, he.trans subset_union_left⟩, he.trans (h.inside t)⟩

theorem PrivateFamily.prefix_result (h : PrivateFamily B D U) (hm : 0 < m)
    {a : Fin m → X} {q : X → X} (hq : Projection B D U a q) (r : ℕ) :
    PrefixResult (generated (enlarged B D) r) (generated B r) U q := by
  have hL := generated_complex (enlarged B D) hm r
  have hK := generated_complex B hm r
  have hi := h.restriction r
  have map (t : Fin m) {τ : Finset X} (he : τ ⊆ enlarged B D t) :
      τ.image q ⊆ B t := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rcases mem_union.mp (he hx) with hb | hd
    · rw [hq.fixed x (h.inside t hb)]
      exact hb
    · rw [hq.private_image t x hd]
      exact hq.anchors t
  have ret : Retraction (generated (enlarged B D) r) (generated B r) q := by
    refine ⟨hi ▸ filter_subset _ _, ?_, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨t, ht, he⟩ := mem_generated.mp hτ
      exact mem_generated.mpr ⟨t, ht, map t he⟩
    · intro τ hτ x hx
      obtain ⟨t, _, he⟩ := mem_generated.mp hτ
      exact hq.fixed x (h.inside t (he hx))
    · intro τ hτ
      obtain ⟨t, ht, he⟩ := mem_generated.mp hτ
      exact mem_generated.mpr ⟨t, ht, union_subset he ((map t he).trans subset_union_left)⟩
  refine ⟨hL, hK, hi, ?_, ret, ret.strong⟩
  rw [← hi]
  apply collapse_induced hL
  intro x hx hxU
  obtain ⟨τ, hτ, hxt⟩ := mem_biUnion.mp hx
  obtain ⟨t, _, he⟩ := mem_generated.mp hτ
  have hD := (mem_union.mp (he hxt)).resolve_left (fun hb => hxU (h.inside t hb))
  refine ⟨a t, h.inside t (hq.anchors t), ?_⟩
  intro σ hσ hxs
  obtain ⟨u, hu, hs⟩ := mem_generated.mp hσ
  have e := h.unique_block hD (hs hxs)
  subst u
  exact mem_generated.mpr ⟨t, hu, insert_subset_iff.mpr ⟨mem_union_left _ (hq.anchors t), hs⟩⟩

/-- One choice, before quantifying over time. The same continuous formulas
therefore also commute with the inclusions of the prefix realizations. -/
theorem collapse (hm : 0 < m) (h : PrivateFamily B D U) :
    ∃ a q, Projection B D U a q ∧ ∀ r : ℕ,
      PrefixResult (generated (enlarged B D) r) (generated B r) U q := by
  obtain ⟨a, q, hp⟩ := h.projection
  exact ⟨a, q, hp, h.prefix_result hm hp⟩

end Private

/-! ## Ordered realization interface for filtered applications -/

def copyFaces {Y : Type*} [DecidableEq X] (f : Y → X) (K : Faces Y) : Faces X :=
  K.image (fun τ => τ.image f)

theorem mem_copyFaces {Y : Type*} [DecidableEq X] {f : Y → X} {K : Faces Y} {σ : Finset X} :
    σ ∈ copyFaces f K ↔ ∃ τ ∈ K, τ.image f = σ := by
  unfold copyFaces
  exact mem_image

theorem copy_generated (r : ℕ) :
    generated (marked F) r = copyFaces (base F) (generated F r) := by
  ext σ
  rw [mem_generated, mem_copyFaces]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨τ, hτ, e⟩ := subset_image_iff.mp h
    exact ⟨τ, mem_generated.mpr ⟨t, ht, hτ⟩, e⟩
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨t, ht, he⟩ := mem_generated.mp hτ
    exact ⟨t, ht, image_mono (base F) he⟩

def auxSets (t : Fin m) := delays F t.val

theorem private_family (hne : ∀ t, (F t).Nonempty) :
    PrivateFamily (marked F) (auxSets F) (distinguished F) where
  nonempty t := (hne t).image _
  inside := marked_subset F
  outside t := delays_outside F t.val
  separate _ _ h := delays_disjoint F (fun e => h (Fin.ext e))

/-- The graph, configuration and all complexes in this statement are
specified functions of the data. No maximality or distinctness is assumed. -/
structure OrderedRealization (F : Fin m → Finset V) : Prop where
  directed : (tree F).SinkDirectedTree none
  count : Fintype.card (Node F) = 1 + Fintype.card V + ∑ t : Fin m, t.val * (F t).card
  grains : ∑ x, initial F x = ∑ t, (F t).card
  start : ∀ x, initial F x = 0 ∨ initial F x = 1
  binary : ∀ r x, x ≠ none →
    (tree F).config (initial F) r x = 0 ∨ (tree F).config (initial F) r x = 1
  schedule : ∀ t : Fin m, (tree F).sigma (initial F) t.val = marked F t ∪ delays F t.val
  private_sets : PrivateFamily (marked F) (auxSets F) (distinguished F)
  last : ((tree F).sigma (initial F) (m-1)).Nonempty
  stable : ∀ r, m ≤ r → (tree F).Stable ((tree F).config (initial F) r)
  identification : ∀ r, generated (marked F) r = copyFaces (base F) (generated F r)
  filtered : ∃ a q, Projection (marked F) (auxSets F) (distinguished F) a q ∧
    ∀ r < m, PrefixResult ((tree F).avalanchePrefix (initial F) r)
      (generated (marked F) r) (distinguished F) q
  full : (tree F).avalanche (initial F) = (tree F).avalanchePrefix (initial F) (m-1)

theorem ordered_realization (hm : 0 < m) (hne : ∀ t, (F t).Nonempty) :
    OrderedRealization F := by
  have hp := private_family F hne
  obtain ⟨a, q, hq, hall⟩ := collapse hm hp
  refine ⟨tree_directed F, vertex_count F, grain_count F, initial_binary F, binary F,
    timing F, hp, last_firing F hm hne, fun _ hr => stable_from F hr, copy_generated F,
    ⟨a, q, hq, ?_⟩, full_eq F hm⟩
  intro r hr
  rw [prefix_eq F r hr]
  exact hall r

/-- An arbitrary list can first be put on its exact vertex support. -/
def unionFamily (F : Fin m → Finset V) (t : Fin m) : Finset ↥(univ.biUnion F) :=
  univ.filter fun v => v.val ∈ F t

omit [Fintype V] in
theorem union_image (t : Fin m) : (unionFamily F t).image Subtype.val = F t := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hw).2
  · intro hv
    exact mem_image.mpr ⟨⟨v, mem_biUnion.mpr ⟨t, mem_univ _, hv⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩

omit [Fintype V] in
theorem ordered_on_union (hm : 0 < m) (hne : ∀ t, (F t).Nonempty) :
    OrderedRealization (unionFamily F) ∧
    Fintype.card (Node (unionFamily F)) =
      1 + (univ.biUnion F).card + ∑ t : Fin m, t.val * (F t).card ∧
    ∑ x, initial (unionFamily F) x = ∑ t, (F t).card := by
  have hc (t : Fin m) : (unionFamily F t).card = (F t).card := by
    rw [← card_image_of_injective _ (Subtype.val_injective), union_image]
  have hn (t : Fin m) : (unionFamily F t).Nonempty := by
    rw [← card_pos, hc]
    exact (hne t).card_pos
  refine ⟨ordered_realization _ hm hn, ?_, ?_⟩
  · simp only [vertex_count, hc, Fintype.card_coe]
  · simp only [grain_count, hc]

/-! ## Universal realization by ordering the facets -/

def facets (K : Faces V) : Faces V :=
  K.filter fun τ => τ.Nonempty ∧ ∀ σ ∈ K, τ ⊆ σ → τ = σ

def FullSupport (K : Faces V) : Prop := ∀ v : V, {v} ∈ K

theorem below_facet {K : Faces V} {τ : Finset V} (ht : τ ∈ K) (hn : τ.Nonempty) :
    ∃ σ ∈ facets K, τ ⊆ σ := by
  obtain ⟨σ, hs, hmax⟩ := (K.filter fun σ => τ ⊆ σ).exists_max_image Finset.card
    ⟨τ, mem_filter.mpr ⟨ht, Subset.rfl⟩⟩
  obtain ⟨hk, hsub⟩ := mem_filter.mp hs
  refine ⟨σ, mem_filter.mpr ⟨hk, hn.mono hsub, ?_⟩, hsub⟩
  exact fun ρ hr h => eq_of_subset_of_card_le h (hmax ρ (mem_filter.mpr ⟨hr, hsub.trans h⟩))

def OrdersFacets (K : Faces V) (F : Fin m → Finset V) : Prop :=
  Function.Injective F ∧ univ.image F = facets K

theorem facet_order (K : Faces V) :
    ∃ F : Fin (facets K).card → Finset V, OrdersFacets K F := by
  let e := (facets K).equivFin.symm
  refine ⟨fun t => (e t).val, Subtype.val_injective.comp e.injective, ?_⟩
  ext σ
  constructor
  · intro h
    obtain ⟨t, _, rfl⟩ := mem_image.mp h
    exact (e t).property
  · intro h
    obtain ⟨t, ht⟩ := e.surjective ⟨σ, h⟩
    exact mem_image.mpr ⟨t, mem_univ _, congrArg Subtype.val ht⟩

theorem facets_generate {K : Faces V} (hK : IsComplex K) (hm : 0 < m)
    (ho : OrdersFacets K F) : generated F (m-1) = K := by
  have hf (t : Fin m) : F t ∈ facets K := ho.2 ▸ mem_image_of_mem F (mem_univ t)
  ext τ
  rw [mem_generated]
  constructor
  · rintro ⟨t, _, he⟩
    exact hK.2 he (mem_filter.mp (hf t)).1
  · intro ht
    rcases τ.eq_empty_or_nonempty with e | h
    · subst τ
      exact ⟨⟨0, hm⟩, Nat.zero_le _, empty_subset _⟩
    obtain ⟨σ, hs, he⟩ := below_facet ht h
    rw [← ho.2] at hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    exact ⟨t, by omega, he⟩

structure Realizes (K : Faces V) (F : Fin m → Finset V) : Prop where
  order : OrdersFacets K F
  positive : 0 < m
  construction : OrderedRealization F
  embedding : Function.Injective (base F)
  induced_copy : induced ((tree F).avalanche (initial F)) (distinguished F) =
    copyFaces (base F) K
  collapses : Collapses ((tree F).avalanche (initial F)) (copyFaces (base F) K)
  relative : ∃ q, PrefixResult ((tree F).avalanche (initial F))
    (copyFaces (base F) K) (distinguished F) q

theorem universal_ordered [Nonempty V] {K : Faces V} (hK : IsComplex K)
    (hs : FullSupport K) (ho : OrdersFacets K F) : Realizes K F := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨σ, hσ, _⟩ := below_facet (hs v) (singleton_nonempty _)
  rw [← ho.2] at hσ
  obtain ⟨t, _, _⟩ := mem_image.mp hσ
  have hm : 0 < m := Nat.zero_lt_of_lt t.isLt
  have hn (i : Fin m) : (F i).Nonempty := by
    have h : F i ∈ facets K := by rw [← ho.2]; exact mem_image_of_mem F (mem_univ i)
    exact (mem_filter.mp h).2.1
  have hr := ordered_realization F hm hn
  obtain ⟨a, q, _, hp⟩ := hr.filtered
  have he := hp (m-1) (by omega)
  rw [← hr.full, hr.identification, facets_generate F hK hm ho] at he
  exact ⟨ho, hm, hr, base_injective F, he.restriction, he.collapse, q, he⟩

/-- Theorem 1.1. The type of vertices is the actual vertex set. -/
theorem universal [Nonempty V] (K : Faces V) (hK : IsComplex K) (hs : FullSupport K) :
    ∃ F : Fin (facets K).card → Finset V, Realizes K F := by
  obtain ⟨F, ho⟩ := facet_order K
  exact ⟨F, universal_ordered F hK hs ho⟩

/-! A presentation on a larger ambient type can be reduced to the actual
vertices. The identification back to the given faces is an equality. -/

def onVertices (K : Faces V) : Faces ↥(vertices K) :=
  univ.filter fun τ => τ.image Subtype.val ∈ K

omit [Fintype V] in
theorem onVertices_copy (K : Faces V) :
    copyFaces Subtype.val (onVertices K) = K := by
  ext σ
  rw [mem_copyFaces]
  constructor
  · rintro ⟨τ, ht, rfl⟩
    exact (mem_filter.mp ht).2
  · intro hs
    have hsub : σ ⊆ (univ : Finset ↥(vertices K)).image Subtype.val := by
      intro v hv
      exact mem_image.mpr ⟨⟨v, mem_biUnion.mpr ⟨σ, hs, hv⟩⟩, mem_univ _, rfl⟩
    obtain ⟨τ, ht, he⟩ := subset_image_iff.mp hsub
    exact ⟨τ, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hs⟩, he⟩

omit [Fintype V] in
theorem onVertices_complex {K : Faces V} (hK : IsComplex K) :
    IsComplex (onVertices K) ∧ FullSupport (onVertices K) := by
  refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by simpa using hK.1⟩, ?_⟩, ?_⟩
  · intro τ σ h hσ
    exact mem_filter.mpr ⟨mem_univ _, hK.2 (image_mono Subtype.val h) (mem_filter.mp hσ).2⟩
  · intro v
    obtain ⟨σ, hσ, hv⟩ := mem_biUnion.mp v.property
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [image_singleton]
      exact hK.2 (singleton_subset_iff.mpr hv) hσ⟩

omit [Fintype V] in
theorem universal_finite (K : Faces V) (hK : IsComplex K) (hv : (vertices K).Nonempty) :
    copyFaces Subtype.val (onVertices K) = K ∧
      ∃ B : Fin (facets (onVertices K)).card → Finset ↥(vertices K),
        Realizes (onVertices K) B := by
  obtain ⟨v, hv⟩ := hv
  let : Nonempty ↥(vertices K) := ⟨⟨v, hv⟩⟩
  obtain ⟨hc, hs⟩ := onVertices_complex hK
  exact ⟨onVertices_copy K, universal _ hc hs⟩

/-! ## The hollow triangle, with a = 0, b = 1, c = 2 -/

namespace Triangle

def edges : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]

abbrev Point := Node edges

def xb : Point := path edges ⟨1, 1, by decide⟩ ⟨0, by decide⟩
def xc : Point := path edges ⟨1, 2, by decide⟩ ⟨0, by decide⟩
def ya : Point := path edges ⟨2, 0, by decide⟩ ⟨0, by decide⟩
def yc : Point := path edges ⟨2, 2, by decide⟩ ⟨0, by decide⟩
def za : Point := path edges ⟨2, 0, by decide⟩ ⟨1, by decide⟩
def zc : Point := path edges ⟨2, 2, by decide⟩ ⟨1, by decide⟩

def extra : Fin 3 → Finset Point := ![{xb, xc, ya, yc}, {za, zc}, ∅]

def position : Point → Option ℕ
  | some (.inr ⟨_, j⟩) => some j.val
  | _ => none

theorem delays_eq (t : Fin 3) : delays edges t.val = extra t := by
  have he : delays edges t.val = univ.filter (fun x : Point => position x = some t.val) := by
    ext x
    rw [mem_delays, mem_filter, and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨i, h, rfl⟩
      rfl
    · rcases x with _ | (v | ⟨i, j⟩)
      · intro h; cases h
      · intro h; cases h
      · intro h
        have hj : j.val = t.val := Option.some.inj h
        exact ⟨i, hj ▸ j.isLt, congrArg (path edges i) (Fin.ext hj.symm)⟩
  rw [he]
  fin_cases t <;> decide

def FiringPattern : Prop :=
    (tree edges).sigma (initial edges) 0 = {base edges 0, base edges 1, xb, xc, ya, yc} ∧
    (tree edges).sigma (initial edges) 1 = {base edges 1, base edges 2, za, zc} ∧
    (tree edges).sigma (initial edges) 2 = {base edges 0, base edges 2}

theorem firing_sets : FiringPattern := by
  have hs (t : Fin 3) :
      (tree edges).sigma (initial edges) t.val = marked edges t ∪ extra t := by
    rw [timing, delays_eq]
  refine ⟨(hs 0).trans ?_, (hs 1).trans ?_, (hs 2).trans ?_⟩ <;>
    decide

/-- All proper subsets, with no filled two-simplex. -/
def C₃ : Faces (Fin 3) := univ.filter fun τ => τ ≠ univ

theorem hollow : generated edges 2 = C₃ := by
  ext τ
  rw [mem_generated, C₃, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨t, _, h⟩ rfl
    fin_cases t <;> revert h <;> decide
  · intro h
    have hn : ¬ (univ : Finset (Fin 3)) ⊆ τ := fun hu => h (Subset.antisymm (subset_univ _) hu)
    obtain ⟨v, _, hv⟩ := not_subset.mp hn
    fin_cases v
    · refine ⟨1, by decide, ?_⟩
      intro x hx
      fin_cases x <;> first | exact (hv hx).elim | decide
    · refine ⟨2, by decide, ?_⟩
      intro x hx
      fin_cases x <;> first | exact (hv hx).elim | decide
    · refine ⟨0, by decide, ?_⟩
      intro x hx
      fin_cases x <;> first | exact (hv hx).elim | decide

def CountsAndCollapse : Prop :=
    Fintype.card Point = 10 ∧ (∑ x, initial edges x) = 6 ∧
    Collapses ((tree edges).avalanche (initial edges)) (copyFaces (base edges) C₃)

theorem example_result : CountsAndCollapse := by
  have hn : ∀ t, (edges t).Nonempty := by decide
  have ho := ordered_realization edges (by decide) hn
  refine ⟨?_, ?_, ?_⟩
  · rw [ho.count]
    decide
  · rw [ho.grains]
    decide
  · obtain ⟨_, _, _, hp⟩ := ho.filtered
    rw [ho.full, ← hollow, ← copy_generated]
    exact (hp 2 (by decide)).collapse

end Triangle

/-! ## Assembly interface -/

universe u

/-- Sections 1–2. The first component works for any ordering (even with
repeated sets), the second is independent of the graph. The third uses
the actual vertex set, and the fourth checks the worked example. -/
theorem av_a1_main :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {m : ℕ} (F : Fin m → Finset V),
      0 < m → (∀ t, (F t).Nonempty) → OrderedRealization F) ∧
    (∀ {X : Type u} [Fintype X] [DecidableEq X] {m : ℕ} {B D : Fin m → Finset X}
        {U : Finset X}, 0 < m → PrivateFamily B D U →
        ∃ a q, Projection B D U a q ∧ ∀ r : ℕ,
          PrefixResult (generated (enlarged B D) r) (generated B r) U q) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (K : Faces V),
      IsComplex K → FullSupport K → ∃ F : Fin (facets K).card → Finset V, Realizes K F) ∧
    Triangle.FiringPattern ∧ Triangle.CountsAndCollapse := by
  refine ⟨?_, ?_, ?_, Triangle.firing_sets, Triangle.example_result⟩
  · intro V _ _ m F hm hn
    exact ordered_realization F hm hn
  · intro X _ _ m B D U hm h
    exact collapse hm h
  · intro V _ _ _ K hk hs
    exact universal K hk hs

end Proofs.AvalancheRealization.AV_A1
