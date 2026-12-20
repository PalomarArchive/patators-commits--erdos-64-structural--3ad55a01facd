/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos64Structural.BipartiteConnectivity
public import Erdos64Structural.GarciaGadgets
public import Erdos64Structural.L2MatchingInjection

/-!
# Structural Theorems on Erdős Problem #64 (Root Library)

Assembles the seven complete, zero-`sorry`, zero-`native_decide` proofs of the declarations in
`Challenge.lean` inside `namespace Erdos64`.
-/

@[expose] public section

open Finset

universe u

namespace Erdos64

theorem erdos_64.variants.bipartite_min_counterexample_connected_and_bridgeless :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsBipartite →
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type*) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.IsBipartite →
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V ≤ Fintype.card W) →
      G.Connected ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e :=
  Erdos64Structural.bipartite_min_counterexample_connected_and_bridgeless_proof

theorem erdos_64.variants.bipartite_min_counterexample_even_biconnected :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsBipartite →
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type*) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.IsBipartite →
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V ≤ Fintype.card W) →
      Even (Fintype.card V) →
      G.Connected ∧ ∀ u : V, (G.induce {v : V | v ≠ u}).Connected :=
  Erdos64Structural.bipartite_min_counterexample_even_biconnected_proof

theorem erdos_64.variants.min_counterexample_l2_internal_matching_injection :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type*) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V < Fintype.card W ∨
          (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset)) →
      let L₂ : Finset V :=
        {v ∈ univ | G.degree v = 3 ∧ #{w ∈ G.neighborFinset v | 4 ≤ G.degree w} = 2}
      (∀ u ∈ L₂, #{v ∈ L₂ | G.Adj u v} ≤ 1) ∧
        #(G.induce (L₂ : Set V)).edgeFinset ≤ #{z ∈ univ | G.degree z = 4} :=
  Erdos64Structural.min_counterexample_l2_internal_matching_injection_proof

theorem erdos_64.variants.garcia_cubic_two_attachment_strict_of_cubic_erdos_64 :
    (∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      p ≠ q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v = 3) →
      H.Reachable p q →
      (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      ∃ (P_min P_max : H.Walk p q),
        P_min.IsPath ∧ P_max.IsPath ∧
        (∀ P : H.Walk p q, P.IsPath → P_min.length ≤ P.length ∧ P.length ≤ P_max.length) ∧
        2 * P_min.length + 1 ≤ P_max.length :=
  Erdos64Structural.garcia_cubic_two_attachment_strict_of_cubic_erdos_64_proof

theorem erdos_64.variants.iff_garcia_general_two_attachment :
    (∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) ↔
    (∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      p ≠ q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v ≥ 3) →
      H.Reachable p q →
      (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      ∃ (P_min P_max : H.Walk p q),
        P_min.IsPath ∧ P_max.IsPath ∧
        (∀ P : H.Walk p q, P.IsPath → P_min.length ≤ P.length ∧ P.length ≤ P_max.length) ∧
        2 * P_min.length ≤ P_max.length) :=
  Erdos64Structural.iff_garcia_general_two_attachment_proof

theorem erdos_64.variants.iff_garcia_general_two_attachment_strict :
    (∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) ↔
    (∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      p ≠ q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v ≥ 3) →
      H.Reachable p q →
      (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      ∃ (P_min P_max : H.Walk p q),
        P_min.IsPath ∧ P_max.IsPath ∧
        (∀ P : H.Walk p q, P.IsPath → P_min.length ≤ P.length ∧ P.length ≤ P_max.length) ∧
        2 * P_min.length + 1 ≤ P_max.length) :=
  Erdos64Structural.iff_garcia_general_two_attachment_strict_proof

theorem erdos_64.variants.biconnected_two_attachment_adj_max_path_ge_three :
    ∀ (W : Type*) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      H.Adj p q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v ≥ 3) →
      H.Connected →
      (∀ u : W, (H.induce {v : W | v ≠ u}).Connected) →
      ∃ P : H.Walk p q, P.IsPath ∧ 3 ≤ P.length :=
  Erdos64Structural.biconnected_two_attachment_adj_max_path_ge_three_proof

end Erdos64
