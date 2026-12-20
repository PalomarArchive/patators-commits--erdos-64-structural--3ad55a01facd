/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos64Structural.CliqueSum

/-!
# Connectivity of Minimal Bipartite Counterexamples to Erdős Problem #64

Proves:
1. **`bipartite_min_counterexample_connected_and_bridgeless_proof`**:
   Resolves the open conjecture of Ducoffe and Dumitru (*arXiv:2609.28594*, Section 6, 2026):
   every minimal-order finite bipartite counterexample to `Erdős #64` is connected and
   `2`-edge-connected (bridgeless).
2. **`bipartite_min_counterexample_even_biconnected_proof`**:
   Establishes the bipartite analog of Ducoffe and Dumitru's Corollary 2.4 (*arXiv:2609.28594*,
   Section 2): every minimal-order finite bipartite counterexample of even order is
   `2`-vertex-connected (biconnected).
-/

@[expose] public section

open Finset Function SimpleGraph

universe u v

namespace Erdos64Structural

section BipartiteConnectivity

/-- No proper induced subgraph of an order-minimal bipartite counterexample can have
`minDegree ≥ 3`. -/
lemma not_three_le_minDegree_proper_induce {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (hNo : ¬ HasPow2Cycle G)
    (hMin : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.IsBipartite → H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V ≤ Fintype.card W)
    (S : Set V) [DecidablePred (· ∈ S)] {z : V} (hz : z ∉ S) :
    ¬ (3 ≤ (G.induce S).minDegree) := by
  intro hdegS
  have hle := hMin S (G.induce S) (isBipartite_induce hBip S) hdegS (not_hasPow2Cycle_induce hNo S)
  have hlt := card_subtype_lt_of_not_mem (V := V) hz
  omega

/-- Every order-minimal finite bipartite counterexample is connected. -/
lemma connected_of_bipartite_order_min {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (hDeg : G.minDegree ≥ 3)
    (hNo : ¬ HasPow2Cycle G)
    (hMin : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.IsBipartite → H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V ≤ Fintype.card W) :
    G.Connected := by
  classical
  have : Nonempty V := nonempty_of_minDegree_ge_three hDeg
  refine ⟨fun u w ↦ ?_⟩
  by_contra hnr
  let S : Set V := {x : V | G.Reachable u x}
  have huS : u ∈ S := Reachable.rfl
  have hwS : w ∉ S := hnr
  have : Nonempty S := ⟨⟨u, huS⟩⟩
  have hdegS : 3 ≤ (G.induce S).minDegree := by
    refine le_minDegree_of_forall_le_degree _ 3 fun x ↦ ?_
    have hsub : G.neighborSet x.1 ⊆ S := fun y hxy ↦ x.2.trans hxy.reachable
    rw [G.degree_induce_of_neighborSet_subset hsub]
    exact hDeg.trans (G.minDegree_le_degree x.1)
  exact not_three_le_minDegree_proper_induce hBip hNo hMin S hwS hdegS

/-- Every order-minimal finite bipartite counterexample is bridgeless (`2`-edge-connected). -/
lemma bridgeless_of_bipartite_order_min {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (hDeg : G.minDegree ≥ 3)
    (hNo : ¬ HasPow2Cycle G)
    (hMin : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.IsBipartite → H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V ≤ Fintype.card W) :
    ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  classical
  intro e he hbr
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he
    have hab_ne : a ≠ b := G.ne_of_adj hab
    rw [isBridge_iff] at hbr
    let G' := G.deleteEdges {s(a, b)}
    have hnr : ¬ G'.Reachable a b := hbr
    let A : Set V := {x : V | G'.Reachable a x}
    let B : Set V := {x : V | ¬ G'.Reachable a x}
    have haA : a ∈ A := Reachable.rfl
    have hbA : b ∉ A := hnr
    have hbB : b ∈ B := hnr
    have haB : a ∉ B := fun h ↦ h Reachable.rfl
    -- Closedness of `A \ {a}` under `G`-neighbors
    have hclosedA : ∀ x ∈ A, x ≠ a → G.neighborSet x ⊆ A := by
      intro x hxA hxa y hxy
      have hne_edge : s(x, y) ≠ s(a, b) := by
        intro hEq
        have hxmem : x ∈ (s(a, b) : Sym2 V) := hEq ▸ Sym2.mem_mk_left x y
        rcases Sym2.mem_iff.mp hxmem with rfl | rfl
        · exact hxa rfl
        · exact hbA hxA
      have hxy' : G'.Adj x y := deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hne_edge⟩
      exact hxA.trans hxy'.reachable
    -- Closedness of `B \ {b}` under `G`-neighbors
    have hclosedB : ∀ x ∈ B, x ≠ b → G.neighborSet x ⊆ B := by
      intro x hxB hxb y hxy hyA
      have hne_edge : s(x, y) ≠ s(a, b) := by
        intro hEq
        have hxmem : x ∈ (s(a, b) : Sym2 V) := hEq ▸ Sym2.mem_mk_left x y
        rcases Sym2.mem_iff.mp hxmem with rfl | rfl
        · exact haB hxB
        · exact hxb rfl
      have hyx' : G'.Adj y x :=
        (deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hne_edge⟩).symm
      exact hxB (hyA.trans hyx'.reachable)
    -- `a` has at least `2` neighbors in `A` (all neighbors except `b`)
    have ha_deg : 2 ≤ #{y ∈ G.neighborFinset a | y ∈ A} := by
      have hsub : (G.neighborFinset a).erase b ⊆ {y ∈ G.neighborFinset a | y ∈ A} := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyb, hya_adj⟩
        rw [Finset.mem_filter]
        refine ⟨hya_adj, ?_⟩
        have hadj_ay : G.Adj a y := (G.mem_neighborFinset a y).mp hya_adj
        have hne_edge : s(a, y) ≠ s(a, b) := by
          intro hEq
          have hymem : y ∈ (s(a, b) : Sym2 V) := hEq ▸ Sym2.mem_mk_right a y
          rcases Sym2.mem_iff.mp hymem with hya | hyb'
          · subst hya; exact G.loopless.irrefl y hadj_ay
          · exact hyb hyb'
        have hay' : G'.Adj a y :=
          deleteEdges_adj.mpr ⟨hadj_ay, Set.mem_singleton_iff.not.mpr hne_edge⟩
        exact hay'.reachable
      have hcard_erase : #(G.neighborFinset a) - 1 ≤ #((G.neighborFinset a).erase b) :=
        Finset.pred_card_le_card_erase
      have hle_sub : #((G.neighborFinset a).erase b) ≤ #{y ∈ G.neighborFinset a | y ∈ A} :=
        Finset.card_le_card hsub
      have hda : 3 ≤ #(G.neighborFinset a) := by
        rw [card_neighborFinset_eq_degree]
        exact hDeg.trans (G.minDegree_le_degree a)
      omega
    -- `b` has at least `2` neighbors in `B` (all neighbors except `a`)
    have hb_deg : 2 ≤ #{y ∈ G.neighborFinset b | y ∈ B} := by
      have hsub : (G.neighborFinset b).erase a ⊆ {y ∈ G.neighborFinset b | y ∈ B} := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hya, hyb_adj⟩
        rw [Finset.mem_filter]
        refine ⟨hyb_adj, fun hyA ↦ ?_⟩
        have hadj_by : G.Adj b y := (G.mem_neighborFinset b y).mp hyb_adj
        have hne_edge : s(y, b) ≠ s(a, b) := by
          intro hEq
          have hymem : y ∈ (s(a, b) : Sym2 V) := hEq ▸ Sym2.mem_mk_left y b
          rcases Sym2.mem_iff.mp hymem with hya' | hyb
          · exact hya hya'
          · subst hyb; exact G.loopless.irrefl y hadj_by
        have hyb' : G'.Adj y b :=
          deleteEdges_adj.mpr ⟨hadj_by.symm, Set.mem_singleton_iff.not.mpr hne_edge⟩
        exact hnr (hyA.trans hyb'.reachable)
      have hcard_erase : #(G.neighborFinset b) - 1 ≤ #((G.neighborFinset b).erase a) :=
        Finset.pred_card_le_card_erase
      have hle_sub : #((G.neighborFinset b).erase a) ≤ #{y ∈ G.neighborFinset b | y ∈ B} :=
        Finset.card_le_card hsub
      have hdb : 3 ≤ #(G.neighborFinset b) := by
        rw [card_neighborFinset_eq_degree]
        exact hDeg.trans (G.minDegree_le_degree b)
      omega
    -- Build both `1`-clique-sums and compare total cardinalities
    have hminA : Fintype.card V ≤ Fintype.card (CliqueSumVert A a) :=
      hMin _ (oneCliqueSum G A a)
        (oneCliqueSum_isBipartite A a hBip)
        (three_le_minDegree_oneCliqueSum A a haA hDeg hclosedA ha_deg)
        (not_hasPow2Cycle_oneCliqueSum A a hNo)
    have hminB : Fintype.card V ≤ Fintype.card (CliqueSumVert B b) :=
      hMin _ (oneCliqueSum G B b)
        (oneCliqueSum_isBipartite B b hBip)
        (three_le_minDegree_oneCliqueSum B b hbB hDeg hclosedB hb_deg)
        (not_hasPow2Cycle_oneCliqueSum B b hNo)
    have hcA := card_cliqueSumVert_add_one (V := V) A a haA
    have hcB := card_cliqueSumVert_add_one (V := V) B b hbB
    have hsum : Fintype.card A + Fintype.card B = Fintype.card V := by
      rw [← Set.toFinset_card A, ← Set.toFinset_card B]
      have hdisj : Disjoint A.toFinset B.toFinset := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rw [Set.mem_toFinset] at hxA hxB
        exact hxB hxA
      have hunion : A.toFinset ∪ B.toFinset = (univ : Finset V) := by
        ext x
        simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
        exact em (x ∈ A)
      have hcardU := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ] at hcardU
      exact hcardU
    omega

/-- Complete proof of Theorem 1 in `Challenge.lean`. -/
theorem bipartite_min_counterexample_connected_and_bridgeless_proof :
    ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsBipartite →
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type v) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.IsBipartite →
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V ≤ Fintype.card W) →
      G.Connected ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  intro V G _ _ hBip hDeg hNo hMin
  have hMinSame := same_univ_bipartite_order_min (G := G) hMin
  exact ⟨connected_of_bipartite_order_min hBip hDeg hNo hMinSame,
    bridgeless_of_bipartite_order_min hBip hDeg hNo hMinSame⟩

/-! ### Cut-Vertex Parity and `2`-Vertex-Connectivity of Even-Order Minimal Bipartite Counterexamples -/

/-- If `X ⊆ {v | v ≠ c}` is nonempty and has no `G`-edges to `{v | v ≠ c} \ X` in an order-minimal
bipartite counterexample `G`, then `c` must have at least `2` neighbors in `X` (`0` neighbors would
make `G.induce X` a smaller counterexample; `1` neighbor would yield a bridge in `G`). -/
lemma two_le_neighbors_in_cut_side {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (hDeg : G.minDegree ≥ 3)
    (hNo : ¬ HasPow2Cycle G)
    (hMin : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      H.IsBipartite → H.minDegree ≥ 3 → ¬ HasPow2Cycle H →
      Fintype.card V ≤ Fintype.card W)
    (hBr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (c : V) (X : Set V) [DecidablePred (· ∈ X)]
    (hcX : c ∉ X) (hXne : ∃ x₀, x₀ ∈ X)
    (hsep : ∀ x ∈ X, ∀ y, G.Adj x y → y = c ∨ y ∈ X) :
    2 ≤ #{z ∈ G.neighborFinset c | z ∈ insert c X} := by
  have hEqFilter : {z ∈ G.neighborFinset c | z ∈ insert c X} =
      {z ∈ G.neighborFinset c | z ∈ X} := by
    ext z
    simp only [Finset.mem_filter, mem_neighborFinset, Set.mem_insert_iff]
    refine ⟨fun ⟨hcz, h⟩ ↦ ⟨hcz, h.resolve_left (G.ne_of_adj hcz).symm⟩,
      fun ⟨hcz, hzX⟩ ↦ ⟨hcz, Or.inr hzX⟩⟩
  rw [hEqFilter]
  let N_X := {z ∈ G.neighborFinset c | z ∈ X}
  by_contra hlt
  change ¬ (2 ≤ #N_X) at hlt
  have hle1 : #N_X ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · -- Case `#N_X = 0`: `X` is completely closed under `G`-neighbors!
    have hempty : N_X = ∅ := Finset.card_eq_zero.mp h0
    rcases hXne with ⟨x₀, hx₀⟩
    have : Nonempty X := ⟨⟨x₀, hx₀⟩⟩
    have hdegX : 3 ≤ (G.induce X).minDegree := by
      refine le_minDegree_of_forall_le_degree _ 3 fun x ↦ ?_
      have hsub : G.neighborSet x.1 ⊆ X := by
        intro y hxy
        rcases hsep x.1 x.2 y hxy with hyc | hyX
        · subst hyc
          exfalso
          have hxN : x.1 ∈ N_X := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y x.1).mpr hxy.symm, x.2⟩
          rw [hempty] at hxN
          exact Finset.notMem_empty _ hxN
        · exact hyX
      rw [G.degree_induce_of_neighborSet_subset hsub]
      exact hDeg.trans (G.minDegree_le_degree x.1)
    exact not_three_le_minDegree_proper_induce hBip hNo hMin X hcX hdegX
  · -- Case `#N_X = 1`: the single edge `s(c, a₁)` into `X` is a bridge of `G`!
    rcases Finset.card_eq_one.mp h1 with ⟨a₁, ha₁_eq⟩
    have ha₁_mem : a₁ ∈ N_X := by rw [ha₁_eq]; exact Finset.mem_singleton_self a₁
    rcases Finset.mem_filter.mp ha₁_mem with ⟨ha₁_nb, ha₁_X⟩
    have hca₁ : G.Adj c a₁ := (G.mem_neighborFinset c a₁).mp ha₁_nb
    let G' := G.deleteEdges {s(c, a₁)}
    -- Show `X` is closed under `G'`-adjacency, so `c ∉ X` is unreachable from `a₁ ∈ X` in `G'`
    have hclosedG' : ∀ x ∈ X, ∀ y, G'.Adj x y → y ∈ X := by
      intro x hxX y hxy'
      rcases deleteEdges_adj.mp hxy' with ⟨hxy, hne_s⟩
      rcases hsep x hxX y hxy with hyc | hyX
      · subst hyc
        exfalso
        have hxN : x ∈ N_X := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxX⟩
        rw [ha₁_eq, Finset.mem_singleton] at hxN
        subst hxN
        apply hne_s
        rw [Set.mem_singleton_iff, Sym2.eq_swap]
      · exact hyX
    have walk_stays : ∀ {u w : V}, G'.Walk u w → u ∈ X → w ∈ X := by
      intro u w p hu
      induction p with
      | nil => exact hu
      | cons hadj q ih => exact ih (hclosedG' _ hu _ hadj)
    have hbridge : G.IsBridge s(c, a₁) := by
      rw [isBridge_iff]
      rintro ⟨p⟩
      exact hcX (walk_stays p.reverse ha₁_X)
    exact hBr s(c, a₁) (G.mem_edgeSet.mpr hca₁) hbridge

/-- Complete proof of Theorem 2 in `Challenge.lean`: every even-order minimal bipartite
counterexample is `2`-vertex-connected. -/
theorem bipartite_min_counterexample_even_biconnected_proof :
    ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsBipartite →
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type v) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.IsBipartite →
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V ≤ Fintype.card W) →
      Even (Fintype.card V) →
      G.Connected ∧ ∀ u : V, (G.induce {v : V | v ≠ u}).Connected := by
  intro V G _ _ hBip hDeg hNo hMin hEven
  classical
  have hMinSame := same_univ_bipartite_order_min (G := G) hMin
  have hConn := connected_of_bipartite_order_min hBip hDeg hNo hMinSame
  have hBr := bridgeless_of_bipartite_order_min hBip hDeg hNo hMinSame
  refine ⟨hConn, fun c ↦ ?_⟩
  let S_c : Set V := {v : V | v ≠ c}
  have hcard4 : 4 ≤ Fintype.card V := four_le_card_of_minDegree_ge_three hDeg
  have hneSc : Nonempty S_c := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have hsub : Subsingleton V := ⟨fun x y ↦ by
      have hx : x = c := by by_contra hxc; exact hE.false ⟨x, hxc⟩
      have hy : y = c := by by_contra hyc; exact hE.false ⟨y, hyc⟩
      rw [hx, hy]⟩
    have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  refine ⟨fun u₀ w₀ ↦ ?_⟩
  by_contra hnr
  let H_c := G.induce S_c
  let A_open : Set V := {v : V | ∃ hv : v ≠ c, H_c.Reachable u₀ ⟨v, hv⟩}
  let B_open : Set V := {v : V | v ≠ c ∧ v ∉ A_open}
  have hcA : c ∉ A_open := fun ⟨hne, _⟩ ↦ hne rfl
  have hcB : c ∉ B_open := fun ⟨hne, _⟩ ↦ hne rfl
  have huA : u₀.1 ∈ A_open := ⟨u₀.2, Reachable.rfl⟩
  have hwB : w₀.1 ∈ B_open := by
    refine ⟨w₀.2, ?_⟩
    rintro ⟨hw, hr⟩
    exact hnr hr
  have hsepA : ∀ x ∈ A_open, ∀ y, G.Adj x y → y = c ∨ y ∈ A_open := by
    intro x ⟨hxc, hrx⟩ y hxy
    by_cases hyc : y = c
    · exact Or.inl hyc
    · right
      refine ⟨hyc, hrx.trans ?_⟩
      exact Adj.reachable (G := H_c) hxy
  have hsepB : ∀ x ∈ B_open, ∀ y, G.Adj x y → y = c ∨ y ∈ B_open := by
    intro x ⟨hxc, hxnotA⟩ y hxy
    by_cases hyc : y = c
    · exact Or.inl hyc
    · right
      refine ⟨hyc, fun ⟨hyc', hry⟩ ↦ hxnotA ⟨hxc, hry.trans ?_⟩⟩
      exact Adj.reachable (G := H_c) hxy.symm
  let A : Set V := insert c A_open
  let B : Set V := insert c B_open
  have hclosedA : ∀ x ∈ A, x ≠ c → G.neighborSet x ⊆ A := by
    intro x hxA hxc y hxy
    have hxAo : x ∈ A_open := hxA.resolve_left hxc
    exact hsepA x hxAo y hxy
  have hclosedB : ∀ x ∈ B, x ≠ c → G.neighborSet x ⊆ B := by
    intro x hxB hxc y hxy
    have hxBo : x ∈ B_open := hxB.resolve_left hxc
    exact hsepB x hxBo y hxy
  have hc_degA : 2 ≤ #{z ∈ G.neighborFinset c | z ∈ A} :=
    two_le_neighbors_in_cut_side hBip hDeg hNo hMinSame hBr c A_open hcA ⟨u₀.1, huA⟩ hsepA
  have hc_degB : 2 ≤ #{z ∈ G.neighborFinset c | z ∈ B} :=
    two_le_neighbors_in_cut_side hBip hDeg hNo hMinSame hBr c B_open hcB ⟨w₀.1, hwB⟩ hsepB
  have hc_memA : c ∈ A := Set.mem_insert c A_open
  have hc_memB : c ∈ B := Set.mem_insert c B_open
  have hminA : Fintype.card V ≤ Fintype.card (CliqueSumVert A c) :=
    hMinSame _ (oneCliqueSum G A c)
      (oneCliqueSum_isBipartite A c hBip)
      (three_le_minDegree_oneCliqueSum A c hc_memA hDeg hclosedA hc_degA)
      (not_hasPow2Cycle_oneCliqueSum A c hNo)
  have hminB : Fintype.card V ≤ Fintype.card (CliqueSumVert B c) :=
    hMinSame _ (oneCliqueSum G B c)
      (oneCliqueSum_isBipartite B c hBip)
      (three_le_minDegree_oneCliqueSum B c hc_memB hDeg hclosedB hc_degB)
      (not_hasPow2Cycle_oneCliqueSum B c hNo)
  have hcSumA := card_cliqueSumVert_add_one (V := V) A c hc_memA
  have hcSumB := card_cliqueSumVert_add_one (V := V) B c hc_memB
  have hcardA : @Fintype.card A _ = #A_open.toFinset + 1 := by
    rw [← Set.toFinset_card A]
    have hEqA : A.toFinset = insert c A_open.toFinset := by ext x; simp [A]
    rw [hEqA, Finset.card_insert_of_notMem (by simpa using hcA)]
  have hcardB : @Fintype.card B _ = #B_open.toFinset + 1 := by
    rw [← Set.toFinset_card B]
    have hEqB : B.toFinset = insert c B_open.toFinset := by ext x; simp [B]
    rw [hEqB, Finset.card_insert_of_notMem (by simpa using hcB)]
  have hcSumA' : Fintype.card (CliqueSumVert A c) + 1 = 2 * (#A_open.toFinset + 1) := by
    rw [hcSumA, ← hcardA]
    congr 2
    exact Subsingleton.elim _ _
  have hcSumB' : Fintype.card (CliqueSumVert B c) + 1 = 2 * (#B_open.toFinset + 1) := by
    rw [hcSumB, ← hcardB]
    congr 2
    exact Subsingleton.elim _ _
  -- Partition `univ` into `{c}`, `A_open`, and `B_open`
  have hpart : #A_open.toFinset + #B_open.toFinset + 1 = Fintype.card V := by
    have hdisjAB : Disjoint A_open.toFinset B_open.toFinset := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [Set.mem_toFinset] at hxA hxB
      exact hxB.2 hxA
    have hc_not_union : c ∉ A_open.toFinset ∪ B_open.toFinset := by
      simp [hcA, hcB]
    have hunion : insert c (A_open.toFinset ∪ B_open.toFinset) = (univ : Finset V) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      by_cases hxc : x = c
      · exact Or.inl hxc
      · right
        by_cases hxA : x ∈ A_open
        · exact Or.inl hxA
        · exact Or.inr ⟨hxc, hxA⟩
    have hcardU := congrArg Finset.card hunion
    rw [Finset.card_insert_of_notMem hc_not_union,
      Finset.card_union_of_disjoint hdisjAB, Finset.card_univ] at hcardU
    omega
  rcases hEven with ⟨m, hm⟩
  omega

end BipartiteConnectivity

end Erdos64Structural
