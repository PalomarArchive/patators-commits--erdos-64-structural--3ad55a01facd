/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos64Structural.Basic

/-!
# `1`-Clique-Sum Duplication Along a Single Cut / Bridge Endpoint

Given a finite graph `G : SimpleGraph V`, a vertex subset `A : Set V`, and a base vertex `a ∈ A`,
this module constructs the `1`-clique-sum `oneCliqueSum G A a` obtained by taking two copies of
`G.induce A` and identifying their copies of `a` into a single vertex `none` (`a*`), with no edges
directly between the two copies of `A \ {a}`.

Key properties proved here:
1. Canonical graph homomorphism `projHom : oneCliqueSum G A a →g G`, immediately giving
   bipartiteness preservation (`IsBipartite`).
2. Exact vertex count: `Fintype.card (CliqueSumVert A a) + 1 = 2 * Fintype.card A`.
3. Degree formulas: every `x ∈ A \ {a}` whose `G`-neighborhood lies in `A` retains degree
   `G.degree x`, while `none` (`a*`) has degree `2 * #{y ∈ G.neighborFinset a | y ∈ A}`.
4. Cycle preservation: every simple cycle in `oneCliqueSum G A a` is confined to a single side
   (either avoiding `some (.inr _)` or avoiding `some (.inl _)`), hence embeds injectively into `G`
   with the same length; in particular `¬ HasPow2Cycle G → ¬ HasPow2Cycle (oneCliqueSum G A a)`.
-/

@[expose] public section

open Finset Function SimpleGraph

universe u

namespace Erdos64Structural

section CliqueSum

variable {V : Type u}

/-- Vertices of `A` distinct from the gluing vertex `a`. -/
abbrev InnerVert (A : Set V) (a : V) : Type u := {x : V // x ∈ A ∧ x ≠ a}

/-- Vertex type of the `1`-clique-sum of two copies of `A` glued at `a`:
`none` is the identified vertex `a*`, `some (.inl x)` is `x` in the left copy,
and `some (.inr x)` is `x` in the right copy. -/
abbrev CliqueSumVert (A : Set V) (a : V) : Type u :=
  Option (InnerVert A a ⊕ InnerVert A a)

/-- Canonical projection from `CliqueSumVert A a` to `V`. -/
def cliqueProj {A : Set V} {a : V} : CliqueSumVert A a → V
  | none => a
  | some (.inl x) => x.1
  | some (.inr x) => x.1

/-- Boolean test checking that two vertices of `CliqueSumVert A a` do not lie in opposite open
halves (`some (.inl _)` vs `some (.inr _)`). -/
def sameSide {A : Set V} {a : V} : CliqueSumVert A a → CliqueSumVert A a → Bool
  | some (.inl _), some (.inr _) => false
  | some (.inr _), some (.inl _) => false
  | _, _ => true

lemma sameSide_comm {A : Set V} {a : V} (u w : CliqueSumVert A a) :
    sameSide u w = sameSide w u := by
  rcases u with (_ | (_ | _)) <;> rcases w with (_ | (_ | _)) <;> rfl

/-- The `1`-clique-sum duplicating `G.induce A` across the single identified vertex `a`. -/
def oneCliqueSum (G : SimpleGraph V) (A : Set V) (a : V) :
    SimpleGraph (CliqueSumVert A a) where
  Adj u w := sameSide u w = true ∧ G.Adj (cliqueProj u) (cliqueProj w)
  symm := ⟨fun u w ⟨hs, hadj⟩ ↦ ⟨by rwa [sameSide_comm], hadj.symm⟩⟩
  loopless := ⟨fun u ⟨_, hadj⟩ ↦ G.loopless.irrefl _ hadj⟩

instance instDecidableRelOneCliqueSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Set V) (a : V) : DecidableRel (oneCliqueSum G A a).Adj :=
  fun u w ↦ inferInstanceAs (Decidable (sameSide u w = true ∧ G.Adj (cliqueProj u) (cliqueProj w)))

/-- Canonical graph homomorphism `oneCliqueSum G A a →g G`. -/
def cliqueProjHom (G : SimpleGraph V) (A : Set V) (a : V) :
    oneCliqueSum G A a →g G where
  toFun := cliqueProj
  map_rel' := And.right

lemma oneCliqueSum_isBipartite {G : SimpleGraph V} (A : Set V) (a : V)
    (hBip : G.IsBipartite) : (oneCliqueSum G A a).IsBipartite :=
  isBipartite_of_hom (cliqueProjHom G A a) hBip

/-! ### Cycle confinement and preservation -/

/-- Any walk in `oneCliqueSum G A a` from a strictly left vertex `some (.inl x)` to a strictly
right vertex `some (.inr y)` must visit the cut-vertex `none`. -/
lemma none_mem_support_of_walk_inl_inr {G : SimpleGraph V} {A : Set V} {a : V}
    {u w : CliqueSumVert A a} (p : (oneCliqueSum G A a).Walk u w)
    (hu : ∃ x, u = some (.inl x)) (hw : ∃ y, w = some (.inr y)) :
    (none : CliqueSumVert A a) ∈ p.support := by
  induction p with
  | nil =>
    rcases hu with ⟨x, rfl⟩
    rcases hw with ⟨y, h⟩
    cases h
  | @cons u₁ u₂ u₃ hadj q ih =>
    rcases hu with ⟨x, rfl⟩
    rcases u₂ with (_ | (x₂ | y₂))
    · simp [Walk.support_cons]
    · exact List.mem_cons_of_mem _ (ih ⟨x₂, rfl⟩ hw)
    · exfalso
      exact Bool.false_ne_true hadj.1

/-- Symmetrically, any walk from `some (.inr y)` to `some (.inl x)` visits `none`. -/
lemma none_mem_support_of_walk_inr_inl {G : SimpleGraph V} {A : Set V} {a : V}
    {u w : CliqueSumVert A a} (p : (oneCliqueSum G A a).Walk u w)
    (hu : ∃ y, u = some (.inr y)) (hw : ∃ x, w = some (.inl x)) :
    (none : CliqueSumVert A a) ∈ p.support := by
  have hrev := none_mem_support_of_walk_inl_inr p.reverse hw hu
  rwa [Walk.support_reverse, List.mem_reverse] at hrev

/-- No simple cycle in `oneCliqueSum G A a` can visit both a strictly left vertex and a strictly
right vertex, because `none` would have to appear in both half-walks with disjoint tails. -/
lemma cycle_not_both_sides {G : SimpleGraph V} {A : Set V} {a : V}
    {u₀ : CliqueSumVert A a} {c : (oneCliqueSum G A a).Walk u₀ u₀} (hc : c.IsCycle)
    (x y : InnerVert A a)
    (hx : (some (.inl x) : CliqueSumVert A a) ∈ c.support)
    (hy : (some (.inr y) : CliqueSumVert A a) ∈ c.support) : False := by
  classical
  let c₁ := c.rotate (some (.inl x)) hx
  have hc₁ : c₁.IsCycle := hc.rotate hx
  have hy_tail : (some (.inr y) : CliqueSumVert A a) ∈ c.support.tail := by
    rw [← Walk.cons_tail_support c] at hy
    rcases List.mem_cons.mp hy with hEq | hmem
    · rw [hEq]
      exact c.end_mem_tail_support hc.not_nil
    · exact hmem
  have hy₁ : (some (.inr y) : CliqueSumVert A a) ∈ c₁.support :=
    List.mem_of_mem_tail ((Walk.support_rotate c (some (.inl x)) hx).mem_iff.mpr hy_tail)
  let p₁ := c₁.takeUntil (some (.inr y)) hy₁
  let p₂ := c₁.dropUntil (some (.inr y)) hy₁
  have hspec : p₁.append p₂ = c₁ := Walk.take_spec c₁ hy₁
  have hn₁ : (none : CliqueSumVert A a) ∈ p₁.support :=
    none_mem_support_of_walk_inl_inr p₁ ⟨x, rfl⟩ ⟨y, rfl⟩
  have hn₂ : (none : CliqueSumVert A a) ∈ p₂.support :=
    none_mem_support_of_walk_inr_inl p₂ ⟨y, rfl⟩ ⟨x, rfl⟩
  have hnt₁ : (none : CliqueSumVert A a) ∈ p₁.support.tail := by
    rw [← Walk.cons_tail_support p₁] at hn₁
    rcases List.mem_cons.mp hn₁ with hEq | hmem
    · nomatch hEq
    · exact hmem
  have hnt₂ : (none : CliqueSumVert A a) ∈ p₂.support.tail := by
    rw [← Walk.cons_tail_support p₂] at hn₂
    rcases List.mem_cons.mp hn₂ with hEq | hmem
    · nomatch hEq
    · exact hmem
  have hnodup : (p₁.append p₂).support.tail.Nodup := by
    rw [hspec]
    exact hc₁.support_nodup
  rw [Walk.tail_support_append] at hnodup
  exact List.disjoint_of_nodup_append hnodup hnt₁ hnt₂

/-- Left-half subset `{w | ∀ y, w ≠ some (.inr y)}` on which `cliqueProj` is globally injective. -/
def leftHalfSet (A : Set V) (a : V) : Set (CliqueSumVert A a) :=
  {w | ∀ y : InnerVert A a, w ≠ some (.inr y)}

/-- Right-half subset `{w | ∀ x, w ≠ some (.inl x)}` on which `cliqueProj` is globally injective. -/
def rightHalfSet (A : Set V) (a : V) : Set (CliqueSumVert A a) :=
  {w | ∀ x : InnerVert A a, w ≠ some (.inl x)}

lemma injective_cliqueProj_leftHalf (A : Set V) (a : V) :
    Injective (fun w : leftHalfSet A a ↦ cliqueProj w.1) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ hEq
  rcases u with (_ | (x | y))
  · rcases v with (_ | (x' | y'))
    · rfl
    · exfalso; exact x'.2.2 hEq.symm
    · exfalso; exact hv y' rfl
  · rcases v with (_ | (x' | y'))
    · exfalso; exact x.2.2 hEq
    · have : x = x' := Subtype.ext hEq
      subst this; rfl
    · exfalso; exact hv y' rfl
  · exfalso; exact hu y rfl

lemma injective_cliqueProj_rightHalf (A : Set V) (a : V) :
    Injective (fun w : rightHalfSet A a ↦ cliqueProj w.1) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ hEq
  rcases u with (_ | (x | y))
  · rcases v with (_ | (x' | y'))
    · rfl
    · exfalso; exact hv x' rfl
    · exfalso; exact y'.2.2 hEq.symm
  · exfalso; exact hu x rfl
  · rcases v with (_ | (x' | y'))
    · exfalso; exact y.2.2 hEq
    · exfalso; exact hv x' rfl
    · have : y = y' := Subtype.ext hEq
      subst this; rfl

/-- `oneCliqueSum G A a` creates no power-of-two cycles if `G` has none. -/
lemma not_hasPow2Cycle_oneCliqueSum {G : SimpleGraph V} (A : Set V) (a : V)
    (hno : ¬ HasPow2Cycle G) : ¬ HasPow2Cycle (oneCliqueSum G A a) := by
  rintro ⟨k, u₀, c, hk, hc, hlen⟩
  by_cases hR : ∃ y : InnerVert A a, (some (.inr y) : CliqueSumVert A a) ∈ c.support
  · rcases hR with ⟨y₀, hy₀⟩
    have hsub : ∀ w ∈ c.support, w ∈ rightHalfSet A a := by
      intro w hw x hwx
      subst hwx
      exact cycle_not_both_sides hc x y₀ hw hy₀
    let c' := c.induce (rightHalfSet A a) hsub
    have hc' : c'.IsCycle := (Walk.isCycle_induce).mpr hc
    let f : (oneCliqueSum G A a).induce (rightHalfSet A a) →g G :=
      (cliqueProjHom G A a).comp (Embedding.induce (rightHalfSet A a)).toHom
    have hf : Injective f := injective_cliqueProj_rightHalf A a
    exact hno ⟨k, f ⟨u₀, hsub u₀ c.start_mem_support⟩, c'.map f, hk, hc'.map hf, by
      simpa [c'] using hlen⟩
  · push Not at hR
    have hsub : ∀ w ∈ c.support, w ∈ leftHalfSet A a := by
      intro w hw y hwy
      subst hwy
      exact hR y hw
    let c' := c.induce (leftHalfSet A a) hsub
    have hc' : c'.IsCycle := (Walk.isCycle_induce).mpr hc
    let f : (oneCliqueSum G A a).induce (leftHalfSet A a) →g G :=
      (cliqueProjHom G A a).comp (Embedding.induce (leftHalfSet A a)).toHom
    have hf : Injective f := injective_cliqueProj_leftHalf A a
    exact hno ⟨k, f ⟨u₀, hsub u₀ c.start_mem_support⟩, c'.map f, hk, hc'.map hf, by
      simpa [c'] using hlen⟩

/-! ### Cardinality and vertex degrees of `oneCliqueSum G A a` -/

section FiniteCliqueSum

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (A : Set V) [DecidablePred (· ∈ A)] (a : V)

lemma card_innerVert_add_one (ha : a ∈ A) :
    Fintype.card (InnerVert A a) + 1 = Fintype.card A := by
  let e : Option (InnerVert A a) ≃ A :=
    { toFun := fun
        | none => ⟨a, ha⟩
        | some x => ⟨x.1, x.2.1⟩
      invFun := fun y ↦
        if h : y.1 = a then none else some ⟨y.1, y.2, h⟩
      left_inv := by
        rintro (_ | ⟨x, hxA, hxa⟩)
        · simp
        · simp [hxa]
      right_inv := by
        rintro ⟨y, hyA⟩
        by_cases h : y = a
        · subst h; simp
        · simp [h] }
  have hcard := Fintype.card_congr e
  simpa [Fintype.card_option, Nat.add_comm] using hcard

lemma card_cliqueSumVert_add_one (ha : a ∈ A) :
    Fintype.card (CliqueSumVert A a) + 1 = 2 * Fintype.card A := by
  have h1 := card_innerVert_add_one (V := V) A a ha
  have h2 : Fintype.card (CliqueSumVert A a) = 2 * Fintype.card (InnerVert A a) + 1 := by
    simp [CliqueSumVert, Fintype.card_option, Fintype.card_sum, two_mul]
  omega

/-- Every left-copy vertex `some (.inl x)` whose `G`-neighbors all lie in `A` keeps its full
`G`-degree in `oneCliqueSum G A a`. -/
lemma degree_oneCliqueSum_inl (ha : a ∈ A) (x : InnerVert A a)
    (hN : G.neighborSet x.1 ⊆ A) :
    (oneCliqueSum G A a).degree (some (.inl x)) = G.degree x.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ cliqueProj w) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw.2
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [mem_neighborFinset] at hw₁ hw₂
    have hL₁ : w₁ ∈ leftHalfSet A a := by
      intro y hy; subst hy; exact Bool.false_ne_true hw₁.1
    have hL₂ : w₂ ∈ leftHalfSet A a := by
      intro y hy; subst hy; exact Bool.false_ne_true hw₂.1
    exact congrArg Subtype.val
      (@injective_cliqueProj_leftHalf V A a ⟨w₁, hL₁⟩ ⟨w₂, hL₂⟩ hEq)
  · intro y hy
    rw [mem_neighborFinset] at hy
    have hyA : y ∈ A := hN hy
    by_cases hya : y = a
    · subst hya
      exact ⟨none, (mem_neighborFinset _ _ _).mpr ⟨rfl, hy⟩, rfl⟩
    · exact ⟨some (.inl ⟨y, hyA, hya⟩), (mem_neighborFinset _ _ _).mpr ⟨rfl, hy⟩, rfl⟩

/-- Symmetrically, every right-copy vertex `some (.inr x)` whose `G`-neighbors all lie in `A`
keeps its full `G`-degree in `oneCliqueSum G A a`. -/
lemma degree_oneCliqueSum_inr (ha : a ∈ A) (x : InnerVert A a)
    (hN : G.neighborSet x.1 ⊆ A) :
    (oneCliqueSum G A a).degree (some (.inr x)) = G.degree x.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ cliqueProj w) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw.2
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [mem_neighborFinset] at hw₁ hw₂
    have hR₁ : w₁ ∈ rightHalfSet A a := by
      intro y hy; subst hy; exact Bool.false_ne_true hw₁.1
    have hR₂ : w₂ ∈ rightHalfSet A a := by
      intro y hy; subst hy; exact Bool.false_ne_true hw₂.1
    exact congrArg Subtype.val
      (@injective_cliqueProj_rightHalf V A a ⟨w₁, hR₁⟩ ⟨w₂, hR₂⟩ hEq)
  · intro y hy
    rw [mem_neighborFinset] at hy
    have hyA : y ∈ A := hN hy
    by_cases hya : y = a
    · subst hya
      exact ⟨none, (mem_neighborFinset _ _ _).mpr ⟨rfl, hy⟩, rfl⟩
    · exact ⟨some (.inr ⟨y, hyA, hya⟩), (mem_neighborFinset _ _ _).mpr ⟨rfl, hy⟩, rfl⟩

/-- The identified vertex `none` (`a*`) has degree equal to twice the number of `G`-neighbors of
`a` lying in `A`. -/
lemma degree_oneCliqueSum_none :
    (oneCliqueSum G A a).degree (none : CliqueSumVert A a) =
      2 * #{y ∈ G.neighborFinset a | y ∈ A} := by
  let S := {y ∈ G.neighborFinset a | y ∈ A}
  let embL : {y // y ∈ S} ↪ CliqueSumVert A a :=
    ⟨fun y ↦ some (.inl ⟨y.1, (Finset.mem_filter.mp y.2).2,
        G.ne_of_adj ((G.mem_neighborFinset a y.1).mp (Finset.mem_filter.mp y.2).1) |>.symm⟩),
      fun y₁ y₂ h ↦ by
        simp only [Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext h⟩
  let embR : {y // y ∈ S} ↪ CliqueSumVert A a :=
    ⟨fun y ↦ some (.inr ⟨y.1, (Finset.mem_filter.mp y.2).2,
        G.ne_of_adj ((G.mem_neighborFinset a y.1).mp (Finset.mem_filter.mp y.2).1) |>.symm⟩),
      fun y₁ y₂ h ↦ by
        simp only [Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext h⟩
  have hdisj : Disjoint (univ.map embL) (univ.map embR) := by
    rw [Finset.disjoint_left]
    intro w hwL hwR
    rcases Finset.mem_map.mp hwL with ⟨y₁, -, rfl⟩
    rcases Finset.mem_map.mp hwR with ⟨y₂, -, hEq⟩
    nomatch hEq
  have hEqSet : (oneCliqueSum G A a).neighborFinset none =
      (univ.map embL) ∪ (univ.map embR) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hw
      rcases w with (_ | (x | y))
      · exfalso; exact G.loopless.irrefl a hw.2
      · left
        have hxS : x.1 ∈ S := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a x.1).mpr hw.2, x.2.1⟩
        exact ⟨⟨x.1, hxS⟩, rfl⟩
      · right
        have hyS : y.1 ∈ S := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a y.1).mpr hw.2, y.2.1⟩
        exact ⟨⟨y.1, hyS⟩, rfl⟩
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨rfl, (G.mem_neighborFinset a y.1).mp (Finset.mem_filter.mp y.2).1⟩
      · exact ⟨rfl, (G.mem_neighborFinset a y.1).mp (Finset.mem_filter.mp y.2).1⟩
  rw [← card_neighborFinset_eq_degree, hEqSet, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_coe, two_mul]

/-- If `a ∈ A`, `a` has at least `2` neighbors in `A`, and every `x ∈ A \ {a}` has all its
`G`-neighbors inside `A` (with `G.minDegree ≥ 3`), then `oneCliqueSum G A a` has
`minDegree ≥ 3`. -/
lemma three_le_minDegree_oneCliqueSum (ha : a ∈ A) (hdegG : G.minDegree ≥ 3)
    (hclosed : ∀ x ∈ A, x ≠ a → G.neighborSet x ⊆ A)
    (ha_deg : 2 ≤ #{y ∈ G.neighborFinset a | y ∈ A}) :
    3 ≤ (oneCliqueSum G A a).minDegree := by
  have : Nonempty (CliqueSumVert A a) := ⟨none⟩
  refine le_minDegree_of_forall_le_degree _ 3 fun w ↦ ?_
  rcases w with (_ | (x | y))
  · rw [degree_oneCliqueSum_none]
    omega
  · rw [degree_oneCliqueSum_inl A a ha x (hclosed x.1 x.2.1 x.2.2)]
    exact hdegG.trans (G.minDegree_le_degree x.1)
  · rw [degree_oneCliqueSum_inr A a ha y (hclosed y.1 y.2.1 y.2.2)]
    exact hdegG.trans (G.minDegree_le_degree y.1)

end FiniteCliqueSum

end CliqueSum

end Erdos64Structural
