# Structural Theorems on Erdős Problem #64 (Power-of-Two Cycles) in Lean 4

Machine-checked Lean 4 proofs (`leanprover/lean4:v4.37.0`, `Mathlib v4.37.0`, **0 `sorry`**, **0 `native_decide`**) establishing seven structural theorems on **[Erdős Problem #64](https://www.erdosproblems.com/64)** (the 1995 Erdős–Gyárfás conjecture), aligned directly with Google DeepMind's [`FormalConjectures/ErdosProblems/64.lean`](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/ErdosProblems/64.lean).

- **Author & Responsible Maintainer:** Aleksei Voskresenskii (ORCID: `0009-0001-8385-9704`)
- **License:** Apache-2.0 (`LICENSE`)
- **Toolchain:** `leanprover/lean4:v4.37.0` (`Mathlib v4.37.0`, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`)
- **Permitted Axioms (`comparator.json`):** `propext`, `Quot.sound`, `Classical.choice`

---

## 1. Mathematical Context and Prior Art (as of 2026-12-20)

Erdős and Gyárfás (1995; Erdős 1997) conjectured that every finite simple graph $G$ with minimum degree $\delta(G) \ge 3$ contains a simple cycle of length $2^k$ for some $k \ge 2$ ($4, 8, 16, 32, \dots$). The unrestricted conjecture remains open.

Recent partial and structural work includes:
- **Small diameter (`ediam ≤ 3`):** Carr (*arXiv:2508.19302*, 2025) proved the conjecture for $\delta(G) \ge 3$ and diameter $\le 2$; Temeller (*PALOMAR-2026-11-28-000017*, 2026) proved it for $\delta(G) \ge 4$ and diameter $\le 3$; Bethencourt (*PALOMAR-2026-12-15-000055*, December 2026) closed the sharp diameter-$3$ threshold $\delta(G) \ge 3, \operatorname{ediam}(G) \le 3 \implies C_4 \text{ or } C_8$.
- **Minimal counterexamples — Ducoffe & Dumitru (*arXiv:2609.28594*, September 2026):** For minimal counterexamples across all graphs, edge contraction shows $2$-edge-connectivity (Corollary 2.2) and biconnectivity for even orders (Theorem 2.3, Corollary 2.4), while the doubling reduction on $L_2$ yields $|L| \ge 2n/3 + 1$ (Theorem 3.6). However, because **bipartite graphs are not closed under edge contraction**, Ducoffe and Dumitru proved only a weaker single-bridge dichotomy for bipartite minimal counterexamples (Theorem 2.5) and **explicitly conjectured in Section 6** that *every minimal bipartite counterexample is $2$-edge-connected*.
- **Window calculus and two-attachment gadgets — Garcia (*arXiv:2609.04686*, September 2026):** Studying vertex- and edge-replacement gadgets without internal power-of-two cycles, Garcia **conjectured in Section 6** that for every two-attachment gadget $(H, p, q)$ ($\deg_H(p) = \deg_H(q) = 2$, internal degrees $3$, no $2^k$-cycles for $k \ge 2$), the set $S_H(p, q)$ of lengths of simple $p$–$q$ paths satisfies $\max S_H(p, q) \ge 2 \min S_H(p, q)$.

---

## 2. Main Proved Theorems (`Challenge.lean` / `Solution.lean`)

`Challenge.lean` imports only `Mathlib.Combinatorics.SimpleGraph.{Bipartite, Connectivity.Connected, Finite, Paths}` and defines **zero custom predicates or wrapper types**, stating every theorem directly in standard Mathlib `SimpleGraph` terms inside `namespace Erdos64`.

### A. Resolution of the Ducoffe–Dumitru Bipartite Connectivity Conjecture and Even-Order Biconnectivity

1. **`Erdos64.erdos_64.variants.bipartite_min_counterexample_connected_and_bridgeless`**  
   *Every minimal-order finite bipartite counterexample $G$ to the Erdős–Gyárfás conjecture (`G.IsBipartite`, `G.minDegree ≥ 3`, and no simple cycle of length $2^k$ for $k \ge 2$) is connected and $2$-edge-connected (`∀ e ∈ G.edgeSet, ¬ G.IsBridge e`).*  
   Resolves Ducoffe & Dumitru's Section 6 bipartite $2$-edge-connectivity conjecture in the affirmative. Because order-minimality (`|V(G)| ≤ |V(H)|`) is a weaker hypothesis on $G$ than lexicographic `(|V|, |E|)`-minimality, the result holds immediately for lexicographically minimal bipartite counterexamples as well.

2. **`Erdos64.erdos_64.variants.bipartite_min_counterexample_even_biconnected`**  
   *Every minimal-order finite bipartite counterexample $G$ of even order (`Even (Fintype.card V)`) is $2$-vertex-connected (`G.Connected ∧ ∀ u : V, (G.induce {v | v ≠ u}).Connected`).*  
   Establishes the bipartite analog of Ducoffe & Dumitru's Corollary 2.4 without edge contractions. (Note that `G.minDegree ≥ 3` automatically implies `Fintype.card V ≥ 4`, excluding degenerate graphs on $\le 2$ vertices.)

### B. `$L_2$-Internal Matching Injection` for Minimal Counterexamples

3. **`Erdos64.erdos_64.variants.min_counterexample_l2_internal_matching_injection`**  
   *In any lexicographically `(|V|, |E|)`-minimal finite counterexample $G$, let $L_2 = \{v \in V : \deg_G(v) = 3 \land \#\{w \in N_G(v) : \deg_G(w) \ge 4\} = 2\}$. Then every $u \in L_2$ has at most one neighbor in $L_2$ ($G[L_2]$ is a matching), and $\#E(G[L_2]) \le \#\{z \in V : \deg_G(z) = 4\}$.*  
   The proof uses only vertex deletions (`G - {u, v}` and `G - {z, u₁, v₁, u₂, v₂}`) and $C_4$-freeness, requiring no edge contractions.

### C. Garcia's Two-Attachment Gadget Conjecture and Logical Equivalence with `Erdős #64`

4. **`Erdos64.erdos_64.variants.garcia_cubic_two_attachment_strict_of_cubic_erdos_64`**  
   *If every finite nonempty $3$-regular simple graph contains a simple cycle of length $2^k$ ($k \ge 2$), then every finite cubic two-attachment gadget $(H, p, q)$ ($p \ne q$, $\deg(p) = \deg(q) = 2$, $\deg(v) = 3$ for $v \notin \{p, q\}$, `H.Reachable p q`, and no internal $2^k$-cycles for $k \ge 2$) satisfies the strict inequality $\max S_H(p, q) \ge 2 \min S_H(p, q) + 1$.*  
   Contrapositively, any cubic two-attachment gadget with $\max S \le 2 \min S$ explicitly constructs a finite $3$-regular counterexample to `Erdős #64` via cyclic $m$-ring closure.

5. **`Erdos64.erdos_64.variants.iff_garcia_general_two_attachment`**  
   *The unrestricted Erdős–Gyárfás conjecture ($\delta(G) \ge 3$) is logically equivalent to Garcia's generalized two-attachment gadget conjecture ($\max S_H(p, q) \ge 2 \min S_H(p, q)$ for all finite reachable gadgets with $\deg(p) = \deg(q) = 2$, internal degrees $\ge 3$, and no $2^k$-cycles for $k \ge 2$).*

6. **`Erdos64.erdos_64.variants.iff_garcia_general_two_attachment_strict`**  
   *The unrestricted Erdős–Gyárfás conjecture is also logically equivalent to the strict bound $\max S_H(p, q) \ge 2 \min S_H(p, q) + 1$ for all such generalized two-attachment gadgets.*

7. **`Erdos64.erdos_64.variants.biconnected_two_attachment_adj_max_path_ge_three`**  
   *Unconditionally (without assuming `Erdős #64`), every finite $2$-vertex-connected two-attachment gadget $(H, p, q)$ ($\deg(p) = \deg(q) = 2$, internal degrees $\ge 3$) in which $p$ and $q$ are adjacent ($\min S = 1$) contains a simple $p$–$q$ path of length at least $3$ ($\max S \ge 3 = 2 \min S + 1$).*

---

## 3. Lean 4 Proof Architecture

The proof development is organized modularly under `Erdos64Structural/`:

- `Erdos64Structural/Basic.lean`: $C_4$-elimination (`not_c4_of_not_hasPow2Cycle`), homomorphism/induced-subgraph preservation of `IsBipartite` and `¬ HasPow2Cycle`, and universe-level equivalence transport (`transportEquiv` via `ULift (Fin n)`), enabling full `Type*` universe polymorphism in `Challenge.lean`.
- `Erdos64Structural/CliqueSum.lean`: Constructs the $1$-clique-sum `oneCliqueSum G A a` on `Option (InnerVert A a ⊕ InnerVert A a)` duplicating $G[A]$ across a single identified vertex $a$. Proves that the canonical fold `cliqueProjHom : oneCliqueSum G A a →g G` is a graph homomorphism (giving $2$-colorability in one line), computes exact vertex degrees and order $2|A| - 1$, and proves via cycle rotation and cut-vertex separation (`cycle_not_both_sides`) that every simple cycle in `oneCliqueSum G A a` stays inside one half and embeds injectively into $G$.
- `Erdos64Structural/BipartiteConnectivity.lean`:
  - Applies `oneCliqueSum` simultaneously to BOTH sides $(A, a)$ and $(A^c, b)$ of a putative bridge $s(a, b)$ in an order-minimal bipartite counterexample $G$, obtaining $|V| + 1 \le 2|A|$ and $|V| + 1 \le 2|A^c|$, summing to the contradiction $2|V| + 2 \le 2|V|$.
  - Applies the same simultaneous $1$-clique-sum argument to $(A_{\text{open}} \cup \{c\}, c)$ and $(B_{\text{open}} \cup \{c\}, c)$ at any cut-vertex $c$ (using already-established bridgelessness to prove $c$ has at least $2$ neighbors in each separated part), forcing $|A_{\text{open}}| = |B_{\text{open}}|$ and $|V| = 2|A_{\text{open}}| + 1$, contradicting `Even (Fintype.card V)`.
- `Erdos64Structural/L2MatchingInjection.lean`: Proves that each $u \in L_2$ has exactly one neighbor of degree $< 4$ (bounding maximum degree in $G[L_2]$ by $1$), constructs a degree-$4$ common neighbor $z(e) \in H_4$ for each $L_2$-edge $e = \{u, v\}$ by deleting $\{u, v\}$, and proves injectivity of $e \mapsto z(e)$ by deleting the $5$-vertex cluster $\{z, u_1, v_1, u_2, v_2\}$ and using $C_4$-freeness to show every remaining vertex loses at most one neighbor (and only if its degree in $G$ was $\ge 4$).
- `Erdos64Structural/GarciaGadgets.lean`:
  - Proves Theorem 7 by deleting $r$ to rule out a shared triangle neighbor $N(p) \setminus \{q\} = N(q) \setminus \{p\} = \{r\}$, then concatenating $p \to r$, a simple $r$–$s$ path in $H - q$ (which avoids the degree-$1$ leaf $p$ by `Walk.IsTrail.notMem_support_of_subsingleton_neighborSet`), and $s \to q$.
  - Constructs the cyclic $m$-ring `ringGraph H p q hm` on `Fin m × W` ($m \ge 3$) and proves `ringGraph_cycle_dichotomy`: any simple cycle missing at least one inter-copy link edge `linkEdge j₀` must miss all link edges (as each remaining link edge is a bridge of the open chain) and projects into a single copy of $H$; any cycle using all $m$ link edges unrolls after dropping `linkEdge (m - 1)` into a simple path along the open linear bridge-chain of length in $[m a + m - 1, m b + m - 1]$, giving cycle length in $[m(a+1), m(b+1)]$. Choosing $t = (a+1)(b+4)$ and $m = \lfloor 2^t / (a+1) \rfloor + 1$ places $[m(a+1), m(b+1)]$ strictly inside $(2^t, 2^{t+1})$ whenever $b \le 2a$.
  - Constructs the dumbbell bridge gadget `dumbbellGraph G x₀` ($G_1 - p - q - G_2$ on `Bool ⊕ (Bool × V)`) from any counterexample $G$, proving all three connecting edges are bridges so no power-of-two cycles arise and every simple $p$–$q$ path has length $1$.

---

## 4. Scope and Open Questions

- The unrestricted **Erdős–Gyárfás conjecture (`erdos_64`)** remains open.
- For **odd-order** minimal bipartite counterexamples, our cut-vertex proof forces $|A_{\text{open}}| = |B_{\text{open}}|$ ($n = 2|A_{\text{open}}| + 1$); ruling out that balanced odd-order $1$-clique-sum configuration (as well as single-bridge/cut-vertex configurations in minimal *cubic* counterexamples, where $1$-clique-sums create a vertex of degree $4$) remains open.
- In Theorem 4, whether a counterexample to the *cubic* Erdős–Gyárfás conjecture conversely yields a *strictly cubic* two-attachment gadget violating $\max S \ge 2 \min S + 1$ (without vertices of degree $4$ at the attachment points of hanging blocks) remains open.

---

## 5. Building and Auditing Locally

```bash
lake exe cache get
lake build
```

All `.lean` source files use Lean 4's `module` system, contain zero `sorry` outside `Challenge.lean`, and use zero `native_decide`.

---

## 6. Authorship, Process, and License

Authored and maintained by **Aleksei Voskresenskii**, using an AI-assisted multi-agent mathematical research and Lean 4 formalization workflow (disclosed in `formalization.yaml` under `automation.methods`). Released under the **Apache License, Version 2.0** (`LICENSE`).
