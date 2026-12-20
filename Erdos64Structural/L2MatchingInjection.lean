/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos64Structural.Basic

/-!
# `$L_2$-Internal Matching Injection` for Minimal Counterexamples to Erdős Problem #64

For any lexicographically `(|V|, |E|)`-minimal counterexample `G` to the Erdős–Gyárfás conjecture,
let `L₂` be the set of degree-`3` vertices with `2` neighbors of degree at least `4`, and let `H₄`
be the set of degree-`4` vertices.

Using only vertex deletions and `C_4`-freeness (no edge contractions), we prove:
1. Every `u ∈ L₂` has at most `1` neighbor in `L₂` (`G[L₂]` is a matching).
2. Every edge `e = {u, v}` of `G[L₂]` has a common neighbor `z(e) ∈ H₄` (otherwise `G - {u, v}`
   has `minDegree ≥ 3`).
3. No two distinct edges `e₁ ≠ e₂` of `G[L₂]` can share the same `z ∈ H₄` (otherwise `N_G(z)` is
   the `4`-element union of `e₁` and `e₂`, and `C_4`-freeness ensures every vertex of
   `G - ({z} ∪ e₁ ∪ e₂)` loses at most one neighbor—and only if its degree was `≥ 4`—yielding a
   smaller counterexample).
4. Consequently `#(G.induce (L₂ : Set V)).edgeFinset ≤ #H₄`.
-/

@[expose] public section

open Finset Function SimpleGraph

universe u v

namespace Erdos64Structural

section L2Matching

/-- No proper induced subgraph of a lexicographically `(|V|, |E|)`-minimal counterexample can have
`minDegree ≥ 3`. -/
lemma not_three_le_minDegree_proper_induce_lex {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hNo : ¬ HasPow2Cycle G)
    (hMin : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V < Fintype.card W ∨
        (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset))
    (S : Set V) [DecidablePred (· ∈ S)] {z : V} (hz : z ∉ S) :
    ¬ (3 ≤ (G.induce S).minDegree) := by
  intro hdegS
  have hlt := card_subtype_lt_of_not_mem (V := V) hz
  rcases hMin S (G.induce S) hdegS (not_hasPow2Cycle_induce hNo S) with h1 | ⟨h2, _⟩ <;> omega

/-- For `u ∈ L₂`, at most one `G`-neighbor of `u` lies in `L₂`; moreover, if `v ∈ L₂` is adjacent
to `u`, then every other neighbor `w ≠ v` of `u` has `4 ≤ G.degree w`. -/
lemma l2_neighbor_structure {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    let L₂ : Finset V :=
      {v ∈ univ | G.degree v = 3 ∧ #{w ∈ G.neighborFinset v | 4 ≤ G.degree w} = 2}
    (∀ u ∈ L₂, #{v ∈ L₂ | G.Adj u v} ≤ 1) ∧
    (∀ u ∈ L₂, ∀ v ∈ L₂, G.Adj u v → ∀ w, G.Adj u w → w ≠ v → 4 ≤ G.degree w) := by
  intro L₂
  have hlow_card : ∀ u ∈ L₂, #{w ∈ G.neighborFinset u | ¬ (4 ≤ G.degree w)} = 1 := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hdu, hhigh⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u)
      (p := fun w ↦ 4 ≤ G.degree w)
    rw [card_neighborFinset_eq_degree, hdu, hhigh] at hpart
    omega
  have hsub_low : ∀ u ∈ L₂, {v ∈ L₂ | G.Adj u v} ⊆
      {w ∈ G.neighborFinset u | ¬ (4 ≤ G.degree w)} := by
    intro u _ v hv
    rcases Finset.mem_filter.mp hv with ⟨hvL₂, huv⟩
    have hdv : G.degree v = 3 := (Finset.mem_filter.mp hvL₂).2.1
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, by omega⟩
  refine ⟨fun u hu ↦ ?_, fun u hu v hv huv w huw hwv ↦ ?_⟩
  · calc
      #{v ∈ L₂ | G.Adj u v} ≤ #{w ∈ G.neighborFinset u | ¬ (4 ≤ G.degree w)} :=
        Finset.card_le_card (hsub_low u hu)
      _ = 1 := hlow_card u hu
  · by_contra hnot4
    have hv_mem : v ∈ {x ∈ G.neighborFinset u | ¬ (4 ≤ G.degree x)} :=
      hsub_low u hu (Finset.mem_filter.mpr ⟨hv, huv⟩)
    have hw_mem : w ∈ {x ∈ G.neighborFinset u | ¬ (4 ≤ G.degree x)} :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hnot4⟩
    rcases Finset.card_eq_one.mp (hlow_card u hu) with ⟨c, hc_eq⟩
    rw [hc_eq, Finset.mem_singleton] at hv_mem hw_mem
    exact hwv (hw_mem.trans hv_mem.symm)

/-- Every adjacent pair `u, v ∈ L₂` in a minimal counterexample `G` shares a common neighbor
`z` of degree `4`. -/
lemma exists_deg4_common_neighbor_of_l2_adj {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDeg : G.minDegree ≥ 3) (hNo : ¬ HasPow2Cycle G)
    (hMin : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V < Fintype.card W ∨
        (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset)) :
    let L₂ : Finset V :=
      {v ∈ univ | G.degree v = 3 ∧ #{w ∈ G.neighborFinset v | 4 ≤ G.degree w} = 2}
    ∀ u ∈ L₂, ∀ v ∈ L₂, G.Adj u v →
      ∃ z : V, G.degree z = 4 ∧ G.Adj u z ∧ G.Adj v z := by
  intro L₂ u hu v hv huv
  have hstruct := (l2_neighbor_structure (G := G)).2
  by_contra hnone
  push Not at hnone
  classical
  let S : Set V := {x : V | x ≠ u ∧ x ≠ v}
  -- `S` is nonempty because `u` has `2` neighbors of degree `≥ 4`, neither of which is `u` or `v`
  have hhigh_u : #{w ∈ G.neighborFinset u | 4 ≤ G.degree w} = 2 := (Finset.mem_filter.mp hu).2.2
  have hne_high : ({w ∈ G.neighborFinset u | 4 ≤ G.degree w}).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hne_high with ⟨w₀, hw₀⟩
  have hdw₀ : 4 ≤ G.degree w₀ := (Finset.mem_filter.mp hw₀).2
  have hdu : G.degree u = 3 := (Finset.mem_filter.mp hu).2.1
  have hdv : G.degree v = 3 := (Finset.mem_filter.mp hv).2.1
  have hw₀S : w₀ ∈ S := ⟨by intro h; subst h; omega, by intro h; subst h; omega⟩
  have : Nonempty S := ⟨⟨w₀, hw₀S⟩⟩
  have hu_notS : u ∉ S := fun h ↦ h.1 rfl
  -- Check `(G.induce S).degree x ≥ 3` for every `x : S`
  have hdegS : 3 ≤ (G.induce S).minDegree := by
    refine le_minDegree_of_forall_le_degree _ 3 fun x ↦ ?_
    rw [degree_induce_eq_card_filter]
    have hdx_ge3 : 3 ≤ #(G.neighborFinset x.1) := by
      rw [card_neighborFinset_eq_degree]
      exact hDeg.trans (G.minDegree_le_degree x.1)
    by_cases hxu : G.Adj x.1 u
    · have hdx_ge4 : 4 ≤ G.degree x.1 := hstruct u hu v hv huv x.1 hxu.symm x.2.2
      by_cases hxv : G.Adj x.1 v
      · -- `x.1` is a common neighbor of `u` and `v`, so `G.degree x.1 ≠ 4`, hence `≥ 5`!
        have hne4 : G.degree x.1 ≠ 4 := fun h4 ↦ hnone x.1 h4 hxu.symm hxv.symm
        have hdx_ge5 : 5 ≤ #(G.neighborFinset x.1) := by
          rw [card_neighborFinset_eq_degree]; omega
        have hsub : ((G.neighborFinset x.1).erase u).erase v ⊆
            {y ∈ G.neighborFinset x.1 | y ∈ S} := by
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hyv, hy1⟩
          rcases Finset.mem_erase.mp hy1 with ⟨hyu, hyn⟩
          exact Finset.mem_filter.mpr ⟨hyn, ⟨hyu, hyv⟩⟩
        have hc1 : #((G.neighborFinset x.1).erase u) - 1 ≤
            #(((G.neighborFinset x.1).erase u).erase v) := Finset.pred_card_le_card_erase
        have hc2 : #(G.neighborFinset x.1) - 1 ≤ #((G.neighborFinset x.1).erase u) :=
          Finset.pred_card_le_card_erase
        have hle := Finset.card_le_card hsub
        omega
      · -- `x.1` is adjacent to `u` but not `v`
        have hdx_ge4' : 4 ≤ #(G.neighborFinset x.1) := by
          rw [card_neighborFinset_eq_degree]; exact hdx_ge4
        have hsub : (G.neighborFinset x.1).erase u ⊆ {y ∈ G.neighborFinset x.1 | y ∈ S} := by
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hyu, hyn⟩
          have hyv : y ≠ v := fun h ↦ by
            subst h; exact hxv ((G.mem_neighborFinset x.1 y).mp hyn)
          exact Finset.mem_filter.mpr ⟨hyn, ⟨hyu, hyv⟩⟩
        have hc1 : #(G.neighborFinset x.1) - 1 ≤ #((G.neighborFinset x.1).erase u) :=
          Finset.pred_card_le_card_erase
        have hle := Finset.card_le_card hsub
        omega
    · by_cases hxv : G.Adj x.1 v
      · -- `x.1` is adjacent to `v` but not `u`
        have hdx_ge4 : 4 ≤ #(G.neighborFinset x.1) := by
          rw [card_neighborFinset_eq_degree]
          exact hstruct v hv u hu huv.symm x.1 hxv.symm x.2.1
        have hsub : (G.neighborFinset x.1).erase v ⊆ {y ∈ G.neighborFinset x.1 | y ∈ S} := by
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hyv, hyn⟩
          have hyu : y ≠ u := fun h ↦ by
            subst h; exact hxu ((G.mem_neighborFinset x.1 y).mp hyn)
          exact Finset.mem_filter.mpr ⟨hyn, ⟨hyu, hyv⟩⟩
        have hc1 : #(G.neighborFinset x.1) - 1 ≤ #((G.neighborFinset x.1).erase v) :=
          Finset.pred_card_le_card_erase
        have hle := Finset.card_le_card hsub
        omega
      · -- `x.1` is adjacent to neither `u` nor `v`
        have hsub : G.neighborFinset x.1 ⊆ {y ∈ G.neighborFinset x.1 | y ∈ S} := by
          intro y hyn
          have hadj_xy : G.Adj x.1 y := (G.mem_neighborFinset x.1 y).mp hyn
          exact Finset.mem_filter.mpr ⟨hyn,
            ⟨fun h ↦ by subst h; exact hxu hadj_xy,
             fun h ↦ by subst h; exact hxv hadj_xy⟩⟩
        have hle := Finset.card_le_card hsub
        omega
  exact not_three_le_minDegree_proper_induce_lex hNo hMin S hu_notS hdegS

/-- No two vertex-disjoint `L₂`-edges `{u₁, v₁}` and `{u₂, v₂}` can share a common degree-`4`
neighbor `z`, since deleting `{z, u₁, v₁, u₂, v₂}` would leave a smaller counterexample. -/
lemma not_two_disjoint_l2_edges_same_deg4_center {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDeg : G.minDegree ≥ 3) (hNo : ¬ HasPow2Cycle G)
    (hMin : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V < Fintype.card W ∨
        (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset)) :
    let L₂ : Finset V :=
      {v ∈ univ | G.degree v = 3 ∧ #{w ∈ G.neighborFinset v | 4 ≤ G.degree w} = 2}
    ∀ {z u₁ v₁ u₂ v₂ : V},
      G.degree z = 4 →
      u₁ ∈ L₂ → v₁ ∈ L₂ → u₂ ∈ L₂ → v₂ ∈ L₂ →
      G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      G.Adj u₁ z → G.Adj v₁ z → G.Adj u₂ z → G.Adj v₂ z → False := by
  intro L₂ z u₁ v₁ u₂ v₂ hdz hu₁ hv₁ hu₂ hv₂ huv₁ huv₂ h12 h12' h21 h22 hz1 hz2 hz3 hz4
  have hstruct := (l2_neighbor_structure (G := G)).2
  have hu₁_ne_v₁ : u₁ ≠ v₁ := G.ne_of_adj huv₁
  have hu₂_ne_v₂ : u₂ ≠ v₂ := G.ne_of_adj huv₂
  let Q : Finset V := {u₁, v₁, u₂, v₂}
  have hcardQ : #Q = 4 := by
    have hm1 : u₁ ∉ ({v₁, u₂, v₂} : Finset V) := by simp [hu₁_ne_v₁, h12, h12']
    have hm2 : v₁ ∉ ({u₂, v₂} : Finset V) := by simp [h21, h22]
    have hm3 : u₂ ∉ ({v₂} : Finset V) := by simp [hu₂_ne_v₂]
    simp [Q, hm1, hm2, hm3]
  have hQ_sub : Q ⊆ G.neighborFinset z := by
    intro w hw
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [G.mem_neighborFinset z w]
    rcases hw with rfl | rfl | rfl | rfl
    · exact hz1.symm
    · exact hz2.symm
    · exact hz3.symm
    · exact hz4.symm
  have hNz_eq : G.neighborFinset z = Q :=
    (Finset.eq_of_subset_of_card_le hQ_sub (by rw [card_neighborFinset_eq_degree, hdz, hcardQ])).symm
  classical
  let D : Finset V := insert z Q
  let S₅ : Set V := {x : V | x ∉ D}
  -- Show `S₅` is nonempty: `u₁` has `2` neighbors of degree `≥ 4`, so one of them `w₀ ≠ z`
  have hhigh_u₁ : #{w ∈ G.neighborFinset u₁ | 4 ≤ G.degree w} = 2 :=
    (Finset.mem_filter.mp hu₁).2.2
  have hex_other : ∃ w₀ ∈ {w ∈ G.neighborFinset u₁ | 4 ≤ G.degree w}, w₀ ≠ z := by
    by_contra hall
    push Not at hall
    have hsubz : {w ∈ G.neighborFinset u₁ | 4 ≤ G.degree w} ⊆ {z} := fun w hw ↦
      Finset.mem_singleton.mpr (hall w hw)
    have hle1 := Finset.card_le_card hsubz
    rw [Finset.card_singleton] at hle1
    omega
  rcases hex_other with ⟨w₀, hw₀, hw₀_nez⟩
  have hdw₀ : 4 ≤ G.degree w₀ := (Finset.mem_filter.mp hw₀).2
  have hdu₁ : G.degree u₁ = 3 := (Finset.mem_filter.mp hu₁).2.1
  have hdv₁ : G.degree v₁ = 3 := (Finset.mem_filter.mp hv₁).2.1
  have hdu₂ : G.degree u₂ = 3 := (Finset.mem_filter.mp hu₂).2.1
  have hdv₂ : G.degree v₂ = 3 := (Finset.mem_filter.mp hv₂).2.1
  have hw₀S₅ : w₀ ∈ S₅ := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | hmem1
    · exact hw₀_nez h1
    rcases Finset.mem_insert.mp hmem1 with h2 | hmem2
    · subst h2; omega
    rcases Finset.mem_insert.mp hmem2 with h3 | hmem3
    · subst h3; omega
    rcases Finset.mem_insert.mp hmem3 with h4 | hmem4
    · subst h4; omega
    have h5 := Finset.mem_singleton.mp hmem4
    subst h5; omega
  have : Nonempty S₅ := ⟨⟨w₀, hw₀S₅⟩⟩
  have hz_notS₅ : z ∉ S₅ := fun h ↦ h (Finset.mem_insert_self z Q)
  -- Check `(G.induce S₅).degree x ≥ 3` for every `x : S₅`
  have hdegS₅ : 3 ≤ (G.induce S₅).minDegree := by
    refine le_minDegree_of_forall_le_degree _ 3 fun x ↦ ?_
    rw [degree_induce_eq_card_filter]
    have hx_notD : x.1 ∉ D := x.2
    have hx_nez : x.1 ≠ z := fun h ↦ hx_notD (h ▸ Finset.mem_insert_self z Q)
    have hx_notQ : x.1 ∉ Q := fun h ↦ hx_notD (Finset.mem_insert_of_mem h)
    have hnot_adj_z : ¬ G.Adj x.1 z := by
      intro hxz
      have hmem : x.1 ∈ G.neighborFinset z := (G.mem_neighborFinset z x.1).mpr hxz.symm
      rw [hNz_eq] at hmem
      exact hx_notQ hmem
    let K : Finset V := G.neighborFinset x.1 ∩ Q
    -- `x.1` cannot be adjacent to `2` vertices of `Q`, else `C_4` with `z`!
    have hK_le1 : #K ≤ 1 := by
      by_contra hgt1
      have hlt1 : 1 < #K := by omega
      rcases Finset.one_lt_card.mp hlt1 with ⟨a, haK, b, hbK, hab⟩
      rcases Finset.mem_inter.mp haK with ⟨hxa_nb, haQ⟩
      rcases Finset.mem_inter.mp hbK with ⟨hxb_nb, hbQ⟩
      have hxa : G.Adj x.1 a := (G.mem_neighborFinset x.1 a).mp hxa_nb
      have hxb : G.Adj x.1 b := (G.mem_neighborFinset x.1 b).mp hxb_nb
      have haz : G.Adj a z := ((G.mem_neighborFinset z a).mp (hNz_eq ▸ haQ)).symm
      have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (hNz_eq ▸ hbQ)
      exact not_c4_of_not_hasPow2Cycle hNo hx_nez hab hxa haz hzb hxb.symm
    have hsub_sdiff : G.neighborFinset x.1 \ K ⊆ {y ∈ G.neighborFinset x.1 | y ∈ S₅} := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyn, hynotK⟩
      refine Finset.mem_filter.mpr ⟨hyn, fun hyD ↦ ?_⟩
      rcases Finset.mem_insert.mp hyD with rfl | hyQ
      · exact hnot_adj_z ((G.mem_neighborFinset x.1 y).mp hyn)
      · exact hynotK (Finset.mem_inter.mpr ⟨hyn, hyQ⟩)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK_le1 with hK0 | hK1
    · have hKempty : K = ∅ := Finset.card_eq_zero.mp hK0
      rw [hKempty, Finset.sdiff_empty] at hsub_sdiff
      have hle := Finset.card_le_card hsub_sdiff
      have hdx3 : 3 ≤ #(G.neighborFinset x.1) := by
        rw [card_neighborFinset_eq_degree]
        exact hDeg.trans (G.minDegree_le_degree x.1)
      omega
    · rcases Finset.card_eq_one.mp hK1 with ⟨a, ha_eq⟩
      have haK : a ∈ K := by rw [ha_eq]; exact Finset.mem_singleton_self a
      rcases Finset.mem_inter.mp haK with ⟨hxa_nb, haQ⟩
      have hxa : G.Adj a x.1 := ((G.mem_neighborFinset x.1 a).mp hxa_nb).symm
      -- Since `a ∈ Q` and `x.1 ∉ Q`, `x.1` is a non-mate neighbor of `a ∈ L₂`, so `4 ≤ G.degree x.1`!
      have hdx4 : 4 ≤ G.degree x.1 := by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at haQ
        rcases haQ with rfl | rfl | rfl | rfl
        · exact hstruct a hu₁ v₁ hv₁ huv₁ x.1 hxa
            (fun h ↦ hx_notQ (by simp [Q, h]))
        · exact hstruct a hv₁ u₁ hu₁ huv₁.symm x.1 hxa
            (fun h ↦ hx_notQ (by simp [Q, h]))
        · exact hstruct a hu₂ v₂ hv₂ huv₂ x.1 hxa
            (fun h ↦ hx_notQ (by simp [Q, h]))
        · exact hstruct a hv₂ u₂ hu₂ huv₂.symm x.1 hxa
            (fun h ↦ hx_notQ (by simp [Q, h]))
      have hsdiff_eq : #(G.neighborFinset x.1 \ K) = #(G.neighborFinset x.1) - #K :=
        Finset.card_sdiff_of_subset Finset.inter_subset_left
      have hle := Finset.card_le_card hsub_sdiff
      rw [card_neighborFinset_eq_degree] at hsdiff_eq
      omega
  exact not_three_le_minDegree_proper_induce_lex hNo hMin S₅ hz_notS₅ hdegS₅

/-- Complete proof of Theorem 3 in `Challenge.lean`. -/
theorem min_counterexample_l2_internal_matching_injection_proof :
    ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type v) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V < Fintype.card W ∨
          (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset)) →
      let L₂ : Finset V :=
        {v ∈ univ | G.degree v = 3 ∧ #{w ∈ G.neighborFinset v | 4 ≤ G.degree w} = 2}
      (∀ u ∈ L₂, #{v ∈ L₂ | G.Adj u v} ≤ 1) ∧
        #(G.induce (L₂ : Set V)).edgeFinset ≤ #{z ∈ univ | G.degree z = 4} := by
  intro V G _ _ _ hDeg hNo hMin L₂
  have hMinSame := same_univ_lex_min (G := G) hMin
  have hmax1 := (l2_neighbor_structure (G := G)).1
  refine ⟨hmax1, ?_⟩
  let H₄ : Finset V := {z ∈ univ | G.degree z = 4}
  let E₂ : Finset (Sym2 (L₂ : Set V)) := (G.induce (L₂ : Set V)).edgeFinset
  -- Map `E₂` injectively into `G`-edges with both endpoints in `L₂`, then pick a common `H₄` center
  have hex_center : ∀ e ∈ E₂, ∃ z ∈ H₄,
      ∀ x : (L₂ : Set V), x ∈ e → G.Adj x.1 z := by
    intro e he
    have he_set : e ∈ (G.induce (L₂ : Set V)).edgeSet :=
      (SimpleGraph.mem_edgeFinset).mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u.1 v.1 := he_set
      rcases exists_deg4_common_neighbor_of_l2_adj hDeg hNo hMinSame u.1 u.2 v.1 v.2 huv with
        ⟨z, hdz, huz, hvz⟩
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hdz⟩, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact huz
      · exact hvz
  classical
  let center : {e // e ∈ E₂} → V := fun e ↦ Classical.choose (hex_center e.1 e.2)
  have hcenter_mem : ∀ e : {e // e ∈ E₂}, center e ∈ H₄ :=
    fun e ↦ (Classical.choose_spec (hex_center e.1 e.2)).1
  have hcenter_adj : ∀ (e : {e // e ∈ E₂}) (x : (L₂ : Set V)), x ∈ e.1 → G.Adj x.1 (center e) :=
    fun e ↦ (Classical.choose_spec (hex_center e.1 e.2)).2
  have hinj : Injective (fun e : {e // e ∈ E₂} ↦ (⟨center e, hcenter_mem e⟩ : {z // z ∈ H₄})) := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    by_contra hne
    have hne_val : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext h)
    have hzc : center ⟨e₁, he₁⟩ = center ⟨e₂, he₂⟩ := congrArg Subtype.val hEq
    have he₁_set : e₁ ∈ (G.induce (L₂ : Set V)).edgeSet := (SimpleGraph.mem_edgeFinset).mp he₁
    have he₂_set : e₂ ∈ (G.induce (L₂ : Set V)).edgeSet := (SimpleGraph.mem_edgeFinset).mp he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have huv₁ : G.Adj u₁.1 v₁.1 := he₁_set
        have huv₂ : G.Adj u₂.1 v₂.1 := he₂_set
        let z := center ⟨s(u₁, v₁), he₁⟩
        have hdz : G.degree z = 4 :=
          (Finset.mem_filter.mp (hcenter_mem ⟨s(u₁, v₁), he₁⟩)).2
        have hz1 : G.Adj u₁.1 z := hcenter_adj ⟨s(u₁, v₁), he₁⟩ u₁ (Sym2.mem_mk_left u₁ v₁)
        have hz2 : G.Adj v₁.1 z := hcenter_adj ⟨s(u₁, v₁), he₁⟩ v₁ (Sym2.mem_mk_right u₁ v₁)
        have hz3 : G.Adj u₂.1 z := by
          change G.Adj u₂.1 (center ⟨s(u₁, v₁), he₁⟩)
          rw [hzc]
          exact hcenter_adj ⟨s(u₂, v₂), he₂⟩ u₂ (Sym2.mem_mk_left u₂ v₂)
        have hz4 : G.Adj v₂.1 z := by
          change G.Adj v₂.1 (center ⟨s(u₁, v₁), he₁⟩)
          rw [hzc]
          exact hcenter_adj ⟨s(u₂, v₂), he₂⟩ v₂ (Sym2.mem_mk_right u₂ v₂)
        -- Helper: if two `L₂`-neighbors of `x ∈ L₂` exist, they are equal!
        have uniq_l2_nb : ∀ {a b c : (L₂ : Set V)}, G.Adj a.1 b.1 → G.Adj a.1 c.1 → b = c := by
          intro a b c hab hac
          by_contra hbc
          have hb_in : b.1 ∈ {w ∈ L₂ | G.Adj a.1 w} := Finset.mem_filter.mpr ⟨b.2, hab⟩
          have hc_in : c.1 ∈ {w ∈ L₂ | G.Adj a.1 w} := Finset.mem_filter.mpr ⟨c.2, hac⟩
          have hsub_pair : ({b.1, c.1} : Finset V) ⊆ {w ∈ L₂ | G.Adj a.1 w} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hb_in
            · rw [Finset.mem_singleton.mp hw']; exact hc_in
          have hcard2 : #({b.1, c.1} : Finset V) = 2 :=
            Finset.card_pair (fun h ↦ hbc (Subtype.ext h))
          have hle1 : #{w ∈ L₂ | G.Adj a.1 w} ≤ 1 := hmax1 a.1 a.2
          have h2le1 := hcard2 ▸ Finset.card_le_card hsub_pair
          omega
        have h12 : u₁.1 ≠ u₂.1 := by
          intro h
          have huEq : u₁ = u₂ := Subtype.ext h
          subst huEq
          have hvEq : v₁ = v₂ := uniq_l2_nb huv₁ huv₂
          subst hvEq
          exact hne_val rfl
        have h12' : u₁.1 ≠ v₂.1 := by
          intro h
          have huEq : u₁ = v₂ := Subtype.ext h
          subst huEq
          have hvEq : v₁ = u₂ := uniq_l2_nb huv₁ huv₂.symm
          subst hvEq
          exact hne_val (Sym2.eq_swap)
        have h21 : v₁.1 ≠ u₂.1 := by
          intro h
          have hvEq : v₁ = u₂ := Subtype.ext h
          subst hvEq
          have huEq : u₁ = v₂ := uniq_l2_nb huv₁.symm huv₂
          subst huEq
          exact hne_val (Sym2.eq_swap)
        have h22 : v₁.1 ≠ v₂.1 := by
          intro h
          have hvEq : v₁ = v₂ := Subtype.ext h
          subst hvEq
          have huEq : u₁ = u₂ := uniq_l2_nb huv₁.symm huv₂.symm
          subst huEq
          exact hne_val rfl
        exact not_two_disjoint_l2_edges_same_deg4_center hDeg hNo hMinSame
          hdz u₁.2 v₁.2 u₂.2 v₂.2 huv₁ huv₂ h12 h12' h21 h22 hz1 hz2 hz3 hz4
  have hcard_le := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_coe] using hcard_le

end L2Matching

end Erdos64Structural
