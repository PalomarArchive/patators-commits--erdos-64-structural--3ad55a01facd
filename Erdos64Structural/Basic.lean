/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Basic Helpers and Universe-Transfer Lemmas for Erdős Problem #64

Shared predicates, `C_4`-freeness helpers, induced-subgraph degree bounds, and equivalence
transport across universe levels (`ULift (Fin n)`) for minimal counterexamples to the
Erdős–Gyárfás conjecture.
-/

@[expose] public section

open Finset Function SimpleGraph

universe u v

namespace Erdos64Structural

/-- Internal shorthand matching the power-of-two cycle existential in `Challenge.lean` and
`FormalConjectures/ErdosProblems/64.lean`. -/
abbrev HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma hasPow2Cycle_of_injective_hom {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Injective f) (h : HasPow2Cycle G) : HasPow2Cycle H := by
  rcases h with ⟨k, v, c, hk, hc, hlen⟩
  exact ⟨k, f v, c.map f, hk, hc.map hf, by simpa using hlen⟩

lemma not_hasPow2Cycle_of_injective_hom {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Injective f) (h : ¬ HasPow2Cycle H) :
    ¬ HasPow2Cycle G :=
  fun hG ↦ h (hasPow2Cycle_of_injective_hom f hf hG)

lemma not_hasPow2Cycle_induce {V : Type*} {G : SimpleGraph V}
    (h : ¬ HasPow2Cycle G) (S : Set V) : ¬ HasPow2Cycle (G.induce S) :=
  not_hasPow2Cycle_of_injective_hom (Embedding.induce S).toHom Subtype.val_injective h

lemma not_hasPow2Cycle_of_le {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (h : ¬ HasPow2Cycle G₂) : ¬ HasPow2Cycle G₁ :=
  not_hasPow2Cycle_of_injective_hom (.ofLE hle) injective_id h

lemma isBipartite_of_hom {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (h : H.IsBipartite) : G.IsBipartite := by
  rcases h with ⟨C⟩
  exact ⟨C.comap f⟩

lemma isBipartite_induce {V : Type*} {G : SimpleGraph V}
    (h : G.IsBipartite) (S : Set V) : (G.induce S).IsBipartite :=
  isBipartite_of_hom (Embedding.induce S).toHom h

lemma isBipartite_of_le {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (h : G₂.IsBipartite) : G₁.IsBipartite :=
  isBipartite_of_hom (.ofLE hle) h

/-- A graph without power-of-two cycles (`k ≥ 2`) contains no `4`-cycle `u - x - v - y - u`. -/
lemma not_c4_of_not_hasPow2Cycle {V : Type*} {G : SimpleGraph V}
    (hno : ¬ HasPow2Cycle G) {u v x y : V}
    (huv : u ≠ v) (hxy : x ≠ y)
    (hux : G.Adj u x) (hxv : G.Adj x v) (hvy : G.Adj v y) (hyu : G.Adj y u) : False := by
  apply hno
  let c : G.Walk u u := .cons hux (.cons hxv (.cons hvy (.cons hyu .nil)))
  refine ⟨2, u, c, le_rfl, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨Walk.IsPath.mk' ?_, by simp [c]⟩
  have hxu : x ≠ u := (G.ne_of_adj hux).symm
  have hxv' : x ≠ v := G.ne_of_adj hxv
  have hvy' : v ≠ y := G.ne_of_adj hvy
  have hyu' : y ≠ u := G.ne_of_adj hyu
  simp [c, hxv', hxy, hxu, hvy', huv.symm, hyu']

lemma nonempty_of_minDegree_ge_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.minDegree ≥ 3) : Nonempty V := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
  omega

lemma four_le_card_of_minDegree_ge_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.minDegree ≥ 3) : 4 ≤ Fintype.card V := by
  have := nonempty_of_minDegree_ge_three h
  have hlt := G.minDegree_lt_card
  omega

/-! ### Transporting finite graphs across equivalences and universe levels -/

/-- Transport a simple graph along an equivalence `e : V ≃ W`. -/
def transportEquiv {V : Type u} {W : Type v} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

instance instDecidableRelTransportEquiv {V : Type u} {W : Type v} (e : V ≃ W)
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (transportEquiv e G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj (e.symm x) (e.symm y)))

/-- Canonical graph isomorphism `G ≃g transportEquiv e G`. -/
def isoTransportEquiv {V : Type u} {W : Type v} (e : V ≃ W) (G : SimpleGraph V) :
    G ≃g transportEquiv e G where
  toEquiv := e
  map_rel_iff' := by simp [transportEquiv]

lemma transportEquiv_isBipartite_iff {V : Type u} {W : Type v} (e : V ≃ W) (G : SimpleGraph V) :
    (transportEquiv e G).IsBipartite ↔ G.IsBipartite := by
  let φ := isoTransportEquiv e G
  exact ⟨isBipartite_of_hom φ.toHom, isBipartite_of_hom φ.symm.toHom⟩

lemma transportEquiv_hasPow2Cycle_iff {V : Type u} {W : Type v} (e : V ≃ W) (G : SimpleGraph V) :
    HasPow2Cycle (transportEquiv e G) ↔ HasPow2Cycle G := by
  let φ := isoTransportEquiv e G
  exact ⟨hasPow2Cycle_of_injective_hom φ.symm.toHom φ.symm.injective,
    hasPow2Cycle_of_injective_hom φ.toHom φ.injective⟩

lemma transportEquiv_minDegree {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (transportEquiv e G).minDegree = G.minDegree :=
  (isoTransportEquiv e G).minDegree_eq.symm

lemma transportEquiv_card_edgeFinset {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(transportEquiv e G).edgeFinset = #G.edgeFinset :=
  (isoTransportEquiv e G).card_edgeFinset_eq.symm

/-- Convert cross-universe order-minimality of a bipartite counterexample `G : SimpleGraph V`
(`V : Type u`, tested against `W : Type v`) into same-universe order-minimality (`W₀ : Type u`). -/
lemma same_univ_bipartite_order_min {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ (W : Type v) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.IsBipartite → H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V ≤ Fintype.card W) :
    ∀ (W₀ : Type u) (H₀ : SimpleGraph W₀) [Fintype W₀] [DecidableRel H₀.Adj],
      H₀.IsBipartite → H₀.minDegree ≥ 3 → ¬ HasPow2Cycle H₀ →
      Fintype.card V ≤ Fintype.card W₀ := by
  intro W₀ H₀ _ _ hbip hdeg hno
  let n := Fintype.card W₀
  let e : W₀ ≃ ULift.{v} (Fin n) := (Fintype.equivFin W₀).trans Equiv.ulift.symm
  let H₁ := transportEquiv e H₀
  have hcard : Fintype.card (ULift.{v} (Fin n)) = Fintype.card W₀ :=
    Fintype.card_congr e.symm
  rw [← hcard]
  refine hmin (ULift.{v} (Fin n)) H₁
    ((transportEquiv_isBipartite_iff e H₀).mpr hbip)
    (by rw [transportEquiv_minDegree]; exact hdeg)
    (fun h ↦ hno ((transportEquiv_hasPow2Cycle_iff e H₀).mp h))

/-- Convert cross-universe lexicographic `(|V|, |E|)`-minimality into same-universe
lexicographic minimality. -/
lemma same_univ_lex_min {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : ∀ (W : Type v) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V < Fintype.card W ∨
        (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset)) :
    ∀ (W₀ : Type u) (H₀ : SimpleGraph W₀) [Fintype W₀] [DecidableRel H₀.Adj],
      H₀.minDegree ≥ 3 → ¬ HasPow2Cycle H₀ →
      Fintype.card V < Fintype.card W₀ ∨
        (Fintype.card V = Fintype.card W₀ ∧ #G.edgeFinset ≤ #H₀.edgeFinset) := by
  intro W₀ H₀ _ _ hdeg hno
  let n := Fintype.card W₀
  let e : W₀ ≃ ULift.{v} (Fin n) := (Fintype.equivFin W₀).trans Equiv.ulift.symm
  let H₁ := transportEquiv e H₀
  have hcard : Fintype.card (ULift.{v} (Fin n)) = Fintype.card W₀ :=
    Fintype.card_congr e.symm
  have hedge : #H₁.edgeFinset = #H₀.edgeFinset := transportEquiv_card_edgeFinset e H₀
  have hres := hmin (ULift.{v} (Fin n)) H₁
    (by rw [transportEquiv_minDegree]; exact hdeg)
    (fun h ↦ hno ((transportEquiv_hasPow2Cycle_iff e H₀).mp h))
  rwa [hcard, hedge] at hres

/-! ### Induced subgraph degree and cardinality lemmas -/

lemma card_subtype_lt_of_not_mem {V : Type*} [Fintype V] {S : Set V} [DecidablePred (· ∈ S)]
    {x : V} (hx : x ∉ S) : Fintype.card S < Fintype.card V := by
  rw [← Set.toFinset_card]
  exact Finset.card_lt_univ_of_notMem (by simpa using hx)

lemma degree_induce_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] (x : S) :
    (G.induce S).degree x = #{y ∈ G.neighborFinset x.1 | y ∈ S} := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map (.subtype (· ∈ S)),
    G.map_neighborFinset_induce x]
  congr 1
  ext y
  simp

end Erdos64Structural
