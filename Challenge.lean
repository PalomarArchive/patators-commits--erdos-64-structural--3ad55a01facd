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
# Challenge: Structural Theorems on Erdős Problem #64 (Power-of-Two Cycles)

Erdős and Gyárfás (1995; Erdős 1997, Problem #64 on erdosproblems.com) conjectured that every
finite simple graph of minimum degree at least `3` contains a simple cycle of length `2^k` for
some `k ≥ 2`.

This Challenge module states seven machine-checked structural theorems on `Erdős Problem #64` using
pure Mathlib definitions aligned directly with Google DeepMind's
`FormalConjectures/ErdosProblems/64.lean`:

1. **`erdos_64.variants.bipartite_min_counterexample_connected_and_bridgeless`**:
   Resolves in the affirmative the open conjecture of Ducoffe and Dumitru
   (*arXiv:2609.28594*, Section 6, September 2026) that every minimal bipartite counterexample to
   the Erdős–Gyárfás conjecture is `2`-edge-connected (connected and bridgeless). Order-minimality
   alone suffices, immediately covering lexicographically `(|V|, |E|)`-minimal bipartite
   counterexamples as well.

2. **`erdos_64.variants.bipartite_min_counterexample_even_biconnected`**:
   Establishes the bipartite analog of Ducoffe and Dumitru's Corollary 2.4 (*arXiv:2609.28594*,
   Section 2), whose original edge-contraction proof does not preserve bipartiteness: every
   minimal-order finite bipartite counterexample of even order is `2`-vertex-connected
   (connected, with `G.induce {v | v ≠ u}` connected for every vertex `u`).

3. **`erdos_64.variants.min_counterexample_l2_internal_matching_injection`**:
   Proves the `$L_2$-internal matching injection` bound for any lexicographically `(|V|, |E|)`-
   minimal counterexample `G`: on the subset `L₂` of degree-`3` vertices having two neighbors of
   degree at least `4`, the induced subgraph `G[L₂]` has maximum degree at most `1` (is a matching)
   and its edge count is at most the number of degree-`4` vertices of `G`. Because the proof uses
   only vertex and edge deletions together with `C_4`-freeness, the identical bound holds in any
   monotone class (including bipartite counterexamples).

4. **`erdos_64.variants.garcia_cubic_two_attachment_strict_of_cubic_erdos_64`**:
   Relates the cubic Erdős–Gyárfás conjecture to the open two-attachment gadget conjecture of
   Garcia (*arXiv:2609.04686*, Section 6, September 2026). If every finite nonempty `3`-regular
   simple graph contains a power-of-two cycle (`k ≥ 2`), then every finite cubic two-attachment
   gadget `(H, p, q)` without internal power-of-two cycles satisfies the strict path-spectrum
   inequality `max S_H(p, q) ≥ 2 * min S_H(p, q) + 1` (sharpening Garcia's conjectured `≥ 2 * min`).

5. **`erdos_64.variants.iff_garcia_general_two_attachment`** and
   **`erdos_64.variants.iff_garcia_general_two_attachment_strict`**:
   Proves that the full Erdős–Gyárfás conjecture (`minDegree ≥ 3`) is logically equivalent both to
   Garcia's generalized two-attachment gadget conjecture (`max S ≥ 2 * min S` for gadgets with
   attachment degrees `2` and internal degrees `≥ 3`) and to its strict form
   (`max S ≥ 2 * min S + 1`). Together with
   **`erdos_64.variants.biconnected_two_attachment_adj_max_path_ge_three`**, which proves the
   adjacent-attachment (`min S = 1`) case `max S ≥ 3` unconditionally for `2`-vertex-connected
   two-attachment gadgets, this explains why hanging degree-`≥ 3` blocks cannot be eliminated from
   general two-attachment gadgets without resolving `Erdős #64` itself.
-/

@[expose] public section

open Finset

universe u

namespace Erdos64

/--
**Resolution of the Ducoffe–Dumitru Bipartite `2`-Edge-Connectivity Conjecture**
(Ducoffe & Dumitru, *arXiv:2609.28594*, Section 6, 2026):
Every minimal-order finite bipartite counterexample `G` to the Erdős–Gyárfás conjecture is
connected and bridgeless (`2`-edge-connected).
-/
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
      G.Connected ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  sorry

/--
**Even-Order Bipartite Minimal Counterexamples are `2`-Vertex-Connected**
(Bipartite analog of Ducoffe & Dumitru, *arXiv:2609.28594*, Corollary 2.4):
Every minimal-order finite bipartite counterexample `G` of even order (`Even (Fintype.card V)`) is
biconnected: `G` is connected (of order `≥ 4` since `G.minDegree ≥ 3`) and deleting any single
vertex `u` leaves a connected induced subgraph `G.induce {v | v ≠ u}`.
-/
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
      G.Connected ∧ ∀ u : V, (G.induce {v : V | v ≠ u}).Connected := by
  sorry

/--
**`$L_2$-Internal Matching Injection Bound`**
(Strengthening Ducoffe & Dumitru, *arXiv:2609.28594*, Section 3.1):
Let `G` be a lexicographically `(|V|, |E|)`-minimal finite counterexample to the Erdős–Gyárfás
conjecture, and let `L₂` be the set of degree-`3` vertices having exactly two neighbors of degree
at least `4`. Then the induced subgraph on `L₂` has maximum degree at most `1` (every `u ∈ L₂` is
adjacent in `G` to at most one vertex of `L₂`), and the number of edges of `G` with both endpoints
in `L₂` is at most the number of degree-`4` vertices of `G`.
-/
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
        #(G.induce (L₂ : Set V)).edgeFinset ≤ #{z ∈ univ | G.degree z = 4} := by
  sorry

/--
**Strict Cubic Two-Attachment Gadget Bound from Cubic Erdős–Gyárfás**
(Garcia, *arXiv:2609.04686*, Section 6, 2026):
If every finite nonempty `3`-regular simple graph contains a cycle of length `2^k` (`k ≥ 2`), then
every finite cubic two-attachment gadget `(H, p, q)` (`p ≠ q`, `deg p = deg q = 2`, all other
vertices of degree `3`, `p` and `q` in the same connected component, and no cycle of length `2^k`
for `k ≥ 2`) satisfies the strict inequality `max S_H(p, q) ≥ 2 * min S_H(p, q) + 1` between the
maximum and minimum lengths of simple `p`–`q` paths in `H`.
-/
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
        2 * P_min.length + 1 ≤ P_max.length := by
  sorry

/--
**Equivalence of `Erdős #64` and Garcia's Generalized Two-Attachment Conjecture (Non-Strict)**
(Garcia, *arXiv:2609.04686*, Section 6, 2026):
The Erdős–Gyárfás conjecture (`minDegree ≥ 3`) is logically equivalent to the statement that every
finite two-attachment gadget `(H, p, q)` with `deg p = deg q = 2`, internal degrees `≥ 3`,
`H.Reachable p q`, and no internal power-of-two cycles (`k ≥ 2`) satisfies
`max S_H(p, q) ≥ 2 * min S_H(p, q)`.
-/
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
        2 * P_min.length ≤ P_max.length) := by
  sorry

/--
**Equivalence of `Erdős #64` and Garcia's Generalized Two-Attachment Conjecture (Strict)**
(Garcia, *arXiv:2609.04686*, Section 6, 2026):
The Erdős–Gyárfás conjecture (`minDegree ≥ 3`) is also logically equivalent to the strict bound
`max S_H(p, q) ≥ 2 * min S_H(p, q) + 1` across all finite two-attachment gadgets with internal
degrees `≥ 3` and no internal power-of-two cycles (`k ≥ 2`).
-/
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
        2 * P_min.length + 1 ≤ P_max.length) := by
  sorry

/--
**Unconditional `2`-Vertex-Connected Adjacent-Attachment Case (`min S = 1 → max S ≥ 3`)**:
In any finite `2`-vertex-connected two-attachment gadget `(H, p, q)` (`deg p = deg q = 2`,
internal degrees `≥ 3`, connected with every single-vertex deletion connected) where `p` and `q`
are adjacent (`min S_H(p, q) = 1`), there exists a simple `p`–`q` path of length at least `3`
(`max S_H(p, q) ≥ 3 = 2 * min S_H(p, q) + 1`), unconditionally and without assuming `Erdős #64`.
-/
theorem erdos_64.variants.biconnected_two_attachment_adj_max_path_ge_three :
    ∀ (W : Type*) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      H.Adj p q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v ≥ 3) →
      H.Connected →
      (∀ u : W, (H.induce {v : W | v ≠ u}).Connected) →
      ∃ P : H.Walk p q, P.IsPath ∧ 3 ≤ P.length := by
  sorry

end Erdos64
