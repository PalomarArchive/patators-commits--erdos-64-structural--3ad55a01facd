/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos64Structural.Basic

/-!
# Garcia's Two-Attachment Gadget Conjecture and `Erdős Problem #64`

Formalizes the complete structural analysis of the two-attachment gadget conjecture of Garcia
(*arXiv:2609.04686*, Section 6, September 2026):

1. **`biconnected_two_attachment_adj_max_path_ge_three_proof`**:
   Unconditional proof of the adjacent-attachment (`min S = 1`) case `max S ≥ 3` for every finite
   `2`-vertex-connected two-attachment gadget (`deg p = deg q = 2`, internal degrees `≥ 3`).
2. **Cyclic `m`-Ring Gadget Closure (`ringGraph H p q hm`)**:
   If `(H, p, q)` is a finite two-attachment gadget without internal power-of-two cycles whose
   shortest and longest simple `p`–`q` paths have lengths `a = min S ≥ 1` and `b = max S ≤ 2 * a`,
   choosing `t = (a + 1) * (b + 4)` and `m = 2 ^ t / (a + 1) + 1 ≥ 3` and linking `m` copies of
   `H` in a cyclic ring via edges `(i, q) — (i + 1, p)` yields a finite graph without power-of-two
   cycles (which is `3`-regular whenever `H` is cubic outside `{p, q}`, and has `minDegree ≥ 3`
   whenever `H` has internal degrees `≥ 3`), since every non-internal simple cycle traverses all
   `m` copies with length in `[m * (a + 1), m * (b + 1)] ⊂ (2^t, 2^(t + 1))`.
3. **Dumbbell Bridge Gadget (`dumbbellGraph G x₀`)**:
   Conversely, any counterexample `G` (`minDegree ≥ 3`) to `Erdős #64` produces a connected finite
   two-attachment gadget `G₁ — p — q — G₂` without power-of-two cycles whose unique simple `p`–`q`
   path has length `1` (`min S = max S = 1`), establishing full logical equivalence between
   `Erdős #64` and both the non-strict (`max S ≥ 2 * min S`) and strict (`max S ≥ 2 * min S + 1`)
   generalized two-attachment gadget conjectures.
-/

@[expose] public section

open Finset Function SimpleGraph

universe u

namespace Erdos64Structural

/-! ### Walk helper lemmas -/

lemma mem_support_append_left {V : Type*} {G : SimpleGraph V} {u v w z : V}
    (p : G.Walk u v) (q : G.Walk v w) (hz : z ∈ p.support) :
    z ∈ (p.append q).support := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
    exact Walk.start_mem_support _
  | cons _ _ ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · exact Walk.start_mem_support _
    · exact List.mem_cons_of_mem _ (ih q hrest)

lemma mem_support_append_right {V : Type*} {G : SimpleGraph V} {u v w z : V}
    (p : G.Walk u v) (q : G.Walk v w) (hz : z ∈ q.support) :
    z ∈ (p.append q).support := by
  induction p with
  | nil => exact hz
  | cons _ _ ih => exact List.mem_cons_of_mem _ (ih q hz)

lemma last_edge_notMem_dropLast_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsTrail) (hnn : ¬ p.Nil) :
    s(p.penultimate, v) ∉ p.dropLast.edges := by
  have hnd := hp.edges_nodup
  rw [← Walk.concat_dropLast (p.adj_penultimate hnn), Walk.edges_concat,
    List.concat_eq_append, List.nodup_append'] at hnd
  intro hmem
  exact hnd.2.2 hmem (List.mem_singleton_self _)

/-! ### Part 1: Unconditional `2`-Vertex-Connected Case (`min S = 1 → max S ≥ 3`) -/

/-- If `deg p = 2` and `H.Adj p q`, then `(H.neighborFinset p).erase q` is a singleton `{r}`. -/
lemma exists_unique_other_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {p q : W} (hpq : H.Adj p q) (hdp : H.degree p = 2) :
    ∃ r : W, r ≠ q ∧ H.Adj p r ∧ H.neighborFinset p = {q, r} := by
  have hq_mem : q ∈ H.neighborFinset p := (H.mem_neighborFinset p q).mpr hpq
  have hcard_erase : #((H.neighborFinset p).erase q) = 1 := by
    rw [Finset.card_erase_of_mem hq_mem, card_neighborFinset_eq_degree, hdp]
  rcases Finset.card_eq_one.mp hcard_erase with ⟨r, hr_eq⟩
  have hr_mem : r ∈ (H.neighborFinset p).erase q := by
    rw [hr_eq]; exact Finset.mem_singleton_self r
  rcases Finset.mem_erase.mp hr_mem with ⟨hrq, hpr_nb⟩
  refine ⟨r, hrq, (H.mem_neighborFinset p r).mp hpr_nb, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxq : x = q
    · subst hxq; simp
    · have hx_er : x ∈ (H.neighborFinset p).erase q := Finset.mem_erase.mpr ⟨hxq, hx⟩
      rw [hr_eq, Finset.mem_singleton] at hx_er
      subst hx_er; simp
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hq_mem
    · rw [Finset.mem_singleton.mp hx']; exact hpr_nb

/-- Proof of Theorem 7 in `Challenge.lean`. -/
theorem biconnected_two_attachment_adj_max_path_ge_three_proof :
    ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      H.Adj p q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v ≥ 3) →
      H.Connected →
      (∀ u : W, (H.induce {v : W | v ≠ u}).Connected) →
      ∃ P : H.Walk p q, P.IsPath ∧ 3 ≤ P.length := by
  intro W H _ _ p q hpq hdp hdq hdint _ hBiconn
  classical
  have hp_ne_q : p ≠ q := H.ne_of_adj hpq
  rcases exists_unique_other_neighbor hpq hdp with ⟨r, hrq, hpr, hNp⟩
  rcases exists_unique_other_neighbor hpq.symm hdq with ⟨s, hsp, hqs, hNq⟩
  have hrp : r ≠ p := (H.ne_of_adj hpr).symm
  have hsq : s ≠ q := (H.ne_of_adj hqs).symm
  -- First rule out `r = s`: otherwise `r` would separate `{p, q}` from `N(r) \ {p, q}`!
  have hr_ne_s : r ≠ s := by
    intro hrs
    subst hrs
    have hdr : 3 ≤ #(H.neighborFinset r) := by
      rw [card_neighborFinset_eq_degree]
      exact hdint r hrp hrq
    have hex_z : ∃ z ∈ H.neighborFinset r, z ≠ p ∧ z ≠ q := by
      by_contra hall
      push Not at hall
      have hsub : H.neighborFinset r ⊆ {p, q} := by
        intro z hz
        by_cases hzp : z = p
        · subst hzp; simp
        · simp [hall z hz hzp]
      have hle2 : #(H.neighborFinset r) ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    rcases hex_z with ⟨z, hzr_nb, hzp, hzq⟩
    have hrz : H.Adj r z := (H.mem_neighborFinset r z).mp hzr_nb
    have hzr : z ≠ r := (H.ne_of_adj hrz).symm
    let S_r : Set W := {v : W | v ≠ r}
    have hConn_r := (hBiconn r).preconnected ⟨p, hrp.symm⟩ ⟨z, hzr⟩
    rcases hConn_r with ⟨W_pz⟩
    have walk_pq : ∀ {a b : S_r}, (H.induce S_r).Walk a b →
        (a.1 = p ∨ a.1 = q) → (b.1 = p ∨ b.1 = q) := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons x y _ hxy rest ih =>
        have hxyH : H.Adj x.1 y.1 := hxy
        have hy_pq : y.1 = p ∨ y.1 = q := by
          rcases ha with hxp | hxq
          · have hmem : y.1 ∈ H.neighborFinset p := (H.mem_neighborFinset p y.1).mpr (hxp ▸ hxyH)
            rw [hNp] at hmem
            rcases Finset.mem_insert.mp hmem with rfl | hyr
            · exact Or.inr rfl
            · exfalso; exact y.2 (Finset.mem_singleton.mp hyr)
          · have hmem : y.1 ∈ H.neighborFinset q := (H.mem_neighborFinset q y.1).mpr (hxq ▸ hxyH)
            rw [hNq] at hmem
            rcases Finset.mem_insert.mp hmem with rfl | hyr
            · exact Or.inl rfl
            · exfalso; exact y.2 (Finset.mem_singleton.mp hyr)
        exact ih hy_pq
    rcases walk_pq W_pz (Or.inl rfl) with hzp' | hzq'
    · exact hzp hzp'
    · exact hzq hzq'
  -- Now `r ≠ s`! Take a simple path `Q` from `r` to `s` in `H - q`.
  let S_q : Set W := {v : W | v ≠ q}
  rcases ((hBiconn q).preconnected ⟨r, hrq⟩ ⟨s, hsq⟩).exists_isPath with ⟨Q, hQ⟩
  have hp_sub : ((H.induce S_q).neighborSet ⟨p, hp_ne_q⟩).Subsingleton := by
    intro a ha b hb
    have haH : a.1 ∈ H.neighborFinset p := (H.mem_neighborFinset p a.1).mpr ha
    have hbH : b.1 ∈ H.neighborFinset p := (H.mem_neighborFinset p b.1).mpr hb
    rw [hNp] at haH hbH
    have ha_r : a.1 = r := by
      rcases Finset.mem_insert.mp haH with haq | har
      · exfalso; exact a.2 haq
      · exact Finset.mem_singleton.mp har
    have hb_r : b.1 = r := by
      rcases Finset.mem_insert.mp hbH with hbq | hbr
      · exfalso; exact b.2 hbq
      · exact Finset.mem_singleton.mp hbr
    exact Subtype.ext (ha_r.trans hb_r.symm)
  have hp_not_Q : (⟨p, hp_ne_q⟩ : S_q) ∉ Q.support :=
    hQ.isTrail.notMem_support_of_subsingleton_neighborSet
      (fun h ↦ hrp (congrArg Subtype.val h).symm)
      (fun h ↦ hsp (congrArg Subtype.val h).symm)
      hp_sub
  let embSq : H.induce S_q →g H := ⟨Subtype.val, fun h ↦ h⟩
  let Q₀ : H.Walk r s := Q.map embSq
  have hQ₀_path : Q₀.IsPath := hQ.map Subtype.val_injective
  have hp_not_Q₀ : p ∉ Q₀.support := by
    dsimp [Q₀]
    rw [Walk.support_map, List.mem_map]
    rintro ⟨x, hx, hxp⟩
    have hEq : x = ⟨p, hp_ne_q⟩ := Subtype.ext hxp
    exact hp_not_Q (hEq ▸ hx)
  have hq_not_Q₀ : q ∉ Q₀.support := by
    dsimp [Q₀]
    rw [Walk.support_map, List.mem_map]
    rintro ⟨x, -, hxq⟩
    exact x.2 hxq
  have hQ₀_len_ge1 : 1 ≤ Q₀.length := by
    have hnn : ¬ Q₀.Nil := Walk.not_nil_of_ne hr_ne_s
    rwa [Walk.not_nil_iff_lt_length] at hnn
  let P₁ : H.Walk r q := Q₀.concat hqs.symm
  have hP₁_path : P₁.IsPath := hQ₀_path.concat hq_not_Q₀ hqs.symm
  have hp_not_P₁ : p ∉ P₁.support := by
    dsimp [P₁]
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hpQ | hpq_eq)
    · exact hp_not_Q₀ hpQ
    · exact hp_ne_q hpq_eq
  let P : H.Walk p q := Walk.cons hpr P₁
  have hP_path : P.IsPath := hP₁_path.cons hp_not_P₁
  refine ⟨P, hP_path, ?_⟩
  dsimp [P, P₁]
  rw [Walk.length_concat]
  omega

/-! ### Part 2: Extrema of Simple `p`–`q` Path Lengths on Finite Reachable Gadgets -/

lemma exists_min_max_isPath {W : Type u} [Fintype W] {H : SimpleGraph W} {p q : W}
    (hpq : p ≠ q) (hReach : H.Reachable p q) :
    ∃ (P_min P_max : H.Walk p q),
      P_min.IsPath ∧ P_max.IsPath ∧
      (∀ P : H.Walk p q, P.IsPath → P_min.length ≤ P.length ∧ P.length ≤ P_max.length) ∧
      1 ≤ P_min.length := by
  classical
  rcases hReach.exists_isPath with ⟨P₀, hP₀⟩
  let Lset : Finset ℕ :=
    (Finset.Ico 1 (Fintype.card W)).filter (fun n ↦ ∃ P : H.Walk p q, P.IsPath ∧ P.length = n)
  have hmem_of_isPath : ∀ P : H.Walk p q, P.IsPath → P.length ∈ Lset := by
    intro P hP
    have hlt : P.length < Fintype.card W := hP.length_lt
    have hnn : ¬ P.Nil := Walk.not_nil_of_ne hpq
    have hge1 : 1 ≤ P.length := by
      have := Walk.not_nil_iff_lt_length.mp hnn; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge1, hlt⟩, ⟨P, hP, rfl⟩⟩
  have hne : Lset.Nonempty := ⟨P₀.length, hmem_of_isPath P₀ hP₀⟩
  have hmin_mem : Lset.min' hne ∈ Lset := Finset.min'_mem Lset hne
  have hmax_mem : Lset.max' hne ∈ Lset := Finset.max'_mem Lset hne
  rcases (Finset.mem_filter.mp hmin_mem).2 with ⟨P_min, hP_min, hlen_min⟩
  rcases (Finset.mem_filter.mp hmax_mem).2 with ⟨P_max, hP_max, hlen_max⟩
  have hge1_min : 1 ≤ P_min.length := by
    rw [hlen_min]
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hmin_mem).1).1
  refine ⟨P_min, P_max, hP_min, hP_max, fun P hP ↦ ?_, hge1_min⟩
  have hPL := hmem_of_isPath P hP
  rw [hlen_min, hlen_max]
  exact ⟨Finset.min'_le Lset P.length hPL, Finset.le_max' Lset P.length hPL⟩

/-! ### Part 3: Cyclic `m`-Ring Gadget Construction (`ringGraph`) -/

section RingConstruction

variable {W : Type u}

/-- Next index modulo `m` on `Fin m` (`(i.val + 1) % m`), for `m ≥ 3`. -/
def finNext {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Previous index modulo `m` on `Fin m` (`(i.val + m - 1) % m`). -/
def finPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩

lemma finNext_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : finNext hm i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finNext] at hv
  have hi := i.2
  by_cases hlast : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have heq : i.1 + 1 = m := by omega
    rw [heq, Nat.mod_self] at hv; omega

lemma finNext_finPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finNext hm (finPrev hm i) = i := by
  ext
  dsimp [finNext, finPrev]
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega : m - 1 < m),
      show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.1 - 1 < m),
      show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

lemma finPrev_finNext {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finPrev hm (finNext hm i) = i := by
  ext
  dsimp [finNext, finPrev]
  have hi := i.2
  by_cases hlast : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlast, show i.1 + 1 + m - 1 = i.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = m := by omega
    rw [heq, Nat.mod_self, show 0 + m - 1 = m - 1 by omega,
      Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega

/-- Cyclic ring of `m ≥ 3` copies of `(H, p, q)`, linking `(i, q)` to `(finNext hm i, p)`. -/
def ringGraph (H : SimpleGraph W) (p q : W) {m : ℕ} (hm : 3 ≤ m) :
    SimpleGraph (Fin m × W) where
  Adj u v :=
    (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨
    (v.1 = finNext hm u.1 ∧ u.2 = q ∧ v.2 = p) ∨
    (u.1 = finNext hm v.1 ∧ u.2 = p ∧ v.2 = q)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact H.loopless.irrefl _ h2
    · exact finNext_ne_self hm u.1 h1.symm
    · exact finNext_ne_self hm u.1 h1.symm⟩

instance instDecidableRelRingGraph (H : SimpleGraph W) [DecidableEq W] [DecidableRel H.Adj]
    (p q : W) {m : ℕ} (hm : 3 ≤ m) : DecidableRel (ringGraph H p q hm).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨
    (v.1 = finNext hm u.1 ∧ u.2 = q ∧ v.2 = p) ∨
    (u.1 = finNext hm v.1 ∧ u.2 = p ∧ v.2 = q)))

/-- The `i`-th inter-copy link edge `s((i, q), (finNext hm i, p))`. -/
def linkEdge (p q : W) {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Sym2 (Fin m × W) :=
  s((i, q), (finNext hm i, p))

section RingDegrees

variable [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
variable (p q : W) {m : ℕ} (hm : 3 ≤ m)

lemma degree_ringGraph_internal (i : Fin m) {v : W} (hvp : v ≠ p) (hvq : v ≠ q) :
    (ringGraph H p q hm).degree (i, v) = H.degree v := by
  let emb : W ↪ Fin m × W := ⟨fun w ↦ (i, w), fun w₁ w₂ h ↦ (Prod.mk.inj h).2⟩
  have hEq : (ringGraph H p q hm).neighborFinset (i, v) = (H.neighborFinset v).map emb := by
    ext ⟨j, w⟩
    rw [mem_neighborFinset, Finset.mem_map]
    constructor
    · rintro (⟨hji, hvw⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩)
      · exact ⟨w, (H.mem_neighborFinset v w).mpr hvw, Prod.ext hji rfl⟩
      · exfalso; exact hvq h2
      · exfalso; exact hvp h2
    · rintro ⟨w', hvw', hEq'⟩
      rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, (H.mem_neighborFinset v w').mp hvw'⟩
  rw [← card_neighborFinset_eq_degree, hEq, Finset.card_map, card_neighborFinset_eq_degree]

lemma degree_ringGraph_p (hpq : p ≠ q) (i : Fin m) :
    (ringGraph H p q hm).degree (i, p) = H.degree p + 1 := by
  let emb : W ↪ Fin m × W := ⟨fun w ↦ (i, w), fun w₁ w₂ h ↦ (Prod.mk.inj h).2⟩
  have hnot_mem : (finPrev hm i, q) ∉ (H.neighborFinset p).map emb := by
    rw [Finset.mem_map]
    rintro ⟨w, -, hEq⟩
    have h1 : i = finPrev hm i := (Prod.mk.inj hEq).1
    have hnext := congrArg (finNext hm) h1
    rw [finNext_finPrev] at hnext
    exact finNext_ne_self hm i hnext
  have hEq : (ringGraph H p q hm).neighborFinset (i, p) =
      insert (finPrev hm i, q) ((H.neighborFinset p).map emb) := by
    ext ⟨j, w⟩
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (⟨hji, hpw⟩ | ⟨_, h2, _⟩ | ⟨h1, _, hwq⟩)
      · exact Or.inr ⟨w, (H.mem_neighborFinset p w).mpr hpw, Prod.ext hji rfl⟩
      · exfalso; exact hpq h2
      · left
        have hprev := congrArg (finPrev hm) h1
        rw [finPrev_finNext] at hprev
        exact Prod.ext hprev.symm hwq
    · rintro (hEq1 | ⟨w', hpw', hEq2⟩)
      · rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨(finNext_finPrev hm i).symm, rfl, rfl⟩)
      · rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, (H.mem_neighborFinset p w').mp hpw'⟩
  rw [← card_neighborFinset_eq_degree, hEq, Finset.card_insert_of_notMem hnot_mem,
    Finset.card_map, card_neighborFinset_eq_degree]

lemma degree_ringGraph_q (hpq : p ≠ q) (i : Fin m) :
    (ringGraph H p q hm).degree (i, q) = H.degree q + 1 := by
  let emb : W ↪ Fin m × W := ⟨fun w ↦ (i, w), fun w₁ w₂ h ↦ (Prod.mk.inj h).2⟩
  have hnot_mem : (finNext hm i, p) ∉ (H.neighborFinset q).map emb := by
    rw [Finset.mem_map]
    rintro ⟨w, -, hEq⟩
    have h1 : i = finNext hm i := (Prod.mk.inj hEq).1
    exact finNext_ne_self hm i h1.symm
  have hEq : (ringGraph H p q hm).neighborFinset (i, q) =
      insert (finNext hm i, p) ((H.neighborFinset q).map emb) := by
    ext ⟨j, w⟩
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (⟨hji, hqw⟩ | ⟨h1, _, hwp⟩ | ⟨_, h2, _⟩)
      · exact Or.inr ⟨w, (H.mem_neighborFinset q w).mpr hqw, Prod.ext hji rfl⟩
      · exact Or.inl (Prod.ext h1 hwp)
      · exfalso; exact hpq.symm h2
    · rintro (hEq1 | ⟨w', hqw', hEq2⟩)
      · rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, (H.mem_neighborFinset q w').mp hqw'⟩
  rw [← card_neighborFinset_eq_degree, hEq, Finset.card_insert_of_notMem hnot_mem,
    Finset.card_map, card_neighborFinset_eq_degree]

end RingDegrees

/-! ### Cycle and chain analysis in `ringGraph H p q hm` -/

/-- Cyclic distance (rank) from `j₀ + 1` in `Fin m`: `(k.val + m - finNext hm j₀) % m ∈ [0, m)`. -/
def chainRank {m : ℕ} (hm : 3 ≤ m) (j₀ k : Fin m) : ℕ :=
  (k.1 + m - (finNext hm j₀).1) % m

lemma chainRank_finNext_self {m : ℕ} (hm : 3 ≤ m) (j₀ : Fin m) :
    chainRank hm j₀ (finNext hm j₀) = 0 := by
  dsimp [chainRank]
  have hlt := (finNext hm j₀).2
  rw [show (finNext hm j₀).1 + m - (finNext hm j₀).1 = m by omega, Nat.mod_self]

lemma chainRank_last {m : ℕ} (hm : 3 ≤ m) (j₀ : Fin m) :
    chainRank hm j₀ j₀ = m - 1 := by
  dsimp [chainRank, finNext]
  have hj := j₀.2
  by_cases hlast : j₀.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlast, show j₀.1 + m - (j₀.1 + 1) = m - 1 by omega,
      Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  · have heq : j₀.1 + 1 = m := by omega
    rw [heq, Nat.mod_self, Nat.sub_zero, show j₀.1 + m = (m - 1) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m - 1 < m)]

lemma chainRank_step {m : ℕ} (hm : 3 ≤ m) (j₀ k : Fin m) (hk : k ≠ j₀) :
    chainRank hm j₀ (finNext hm k) = chainRank hm j₀ k + 1 := by
  have hk_lt_last : chainRank hm j₀ k < m - 1 := by
    have hlt_m : chainRank hm j₀ k < m := Nat.mod_lt _ (by omega)
    suffices hne : chainRank hm j₀ k ≠ m - 1 by omega
    intro hEq
    apply hk
    ext
    dsimp [chainRank, finNext] at hEq
    have hk_bound := k.2
    have hj_bound := j₀.2
    by_cases hlast : j₀.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlast] at hEq
      by_cases hkj : j₀.1 + 1 ≤ k.1
      · rw [show k.1 + m - (j₀.1 + 1) = (k.1 - (j₀.1 + 1)) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq
        omega
      · rw [Nat.mod_eq_of_lt (by omega : k.1 + m - (j₀.1 + 1) < m)] at hEq
        omega
    · have heq : j₀.1 + 1 = m := by omega
      rw [heq, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk_bound] at hEq
      omega
  dsimp [chainRank, finNext] at hk_lt_last ⊢
  set s := (j₀.1 + 1) % m
  have hs : s < m := Nat.mod_lt _ (by omega)
  have hk_b := k.2
  by_cases hklast : k.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hklast]
    by_cases hks : s ≤ k.1
    · rw [show k.1 + m - s = (k.1 - s) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.1 - s < m)] at hk_lt_last ⊢
      rw [show k.1 + 1 + m - s = (k.1 - s + 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.1 - s + 1 < m)]
    · rw [Nat.mod_eq_of_lt (by omega : k.1 + m - s < m)] at hk_lt_last ⊢
      rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 + m - s < m)]
      omega
  · have heq_k : k.1 + 1 = m := by omega
    rw [heq_k, Nat.mod_self, Nat.zero_add]
    by_cases hs0 : s = 0
    · rw [hs0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk_b] at hk_lt_last
      omega
    · rw [show k.1 + m - s = (m - 1 - s) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : m - 1 - s < m)] at hk_lt_last ⊢
      rw [Nat.mod_eq_of_lt (by omega : m - s < m)]
      omega

lemma eq_of_chainRank_eq {m : ℕ} (hm : 3 ≤ m) (j₀ x y : Fin m)
    (h : chainRank hm j₀ x = chainRank hm j₀ y) : x = y := by
  ext
  dsimp [chainRank] at h
  set s := (finNext hm j₀).1
  have hs := (finNext hm j₀).2
  have hx := x.2
  have hy := y.2
  by_cases hxs : s ≤ x.1 <;> by_cases hys : s ≤ y.1
  · rw [show x.1 + m - s = (x.1 - s) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), show y.1 + m - s = (y.1 - s) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [show x.1 + m - s = (x.1 - s) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : y.1 + m - s < m)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x.1 + m - s < m),
      show y.1 + m - s = (y.1 - s) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x.1 + m - s < m),
      Nat.mod_eq_of_lt (by omega : y.1 + m - s < m)] at h
    omega

/-- Any adjacency in `ringGraph` either stays in the same copy or crosses `linkEdge`. -/
lemma ringGraph_adj_cases {H : SimpleGraph W} {p q : W} {m : ℕ} {hm : 3 ≤ m}
    {u v : Fin m × W} (h : (ringGraph H p q hm).Adj u v) :
    (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨
    (s(u, v) = linkEdge p q hm u.1 ∧ v.1 = finNext hm u.1 ∧ u.2 = q ∧ v.2 = p) ∨
    (s(u, v) = linkEdge p q hm v.1 ∧ u.1 = finNext hm v.1 ∧ u.2 = p ∧ v.2 = q) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2⟩
  · right; left
    refine ⟨?_, h1, h2, h3⟩
    rcases u with ⟨iu, xu⟩; rcases v with ⟨iv, xv⟩
    dsimp at h1 h2 h3
    subst h1 h2 h3; rfl
  · right; right
    refine ⟨?_, h1, h2, h3⟩
    rcases u with ⟨iu, xu⟩; rcases v with ⟨iv, xv⟩
    dsimp at h1 h2 h3
    subst h1 h2 h3
    exact Sym2.eq_swap

/-- Deleting both `linkEdge j₀` and `linkEdge i` traps every walk starting at
`chainRank ≤ chainRank j₀ i` inside `chainRank ≤ chainRank j₀ i`. -/
lemma walk_trapped_below_cut {H : SimpleGraph W} {p q : W} {m : ℕ} (hm : 3 ≤ m)
    (j₀ i : Fin m) {u v : Fin m × W}
    (w : ((ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀, linkEdge p q hm i}).Walk u v)
    (hu : chainRank hm j₀ u.1 ≤ chainRank hm j₀ i) :
    chainRank hm j₀ v.1 ≤ chainRank hm j₀ i := by
  induction w with
  | nil => exact hu
  | @cons x y _ hadj rest ih =>
    rcases deleteEdges_adj.mp hadj with ⟨hxy, hnot_mem⟩
    have hy : chainRank hm j₀ y.1 ≤ chainRank hm j₀ i := by
      rcases ringGraph_adj_cases hxy with ⟨h1, _⟩ | ⟨he, h1, _, _⟩ | ⟨he, h1, _, _⟩
      · rw [← h1]; exact hu
      · have hx_ne_j₀ : x.1 ≠ j₀ := fun h ↦ hnot_mem (by simp [he, h])
        have hx_ne_i : x.1 ≠ i := fun h ↦ hnot_mem (by simp [he, h])
        have hstep := chainRank_step hm j₀ x.1 hx_ne_j₀
        rw [h1, hstep]
        have hne_rank : chainRank hm j₀ x.1 ≠ chainRank hm j₀ i :=
          fun hr ↦ hx_ne_i (eq_of_chainRank_eq hm j₀ _ _ hr)
        omega
      · have hy_ne_j₀ : y.1 ≠ j₀ := fun h ↦ hnot_mem (by simp [he, h])
        have hstep := chainRank_step hm j₀ y.1 hy_ne_j₀
        rw [h1] at hu
        omega
    exact ih hy

/-- In `G_chain = (ringGraph H p q hm).deleteEdges {linkEdge j₀}`, every remaining `linkEdge i`
separates `chainRank ≤ chainRank i` from `chainRank > chainRank i`. -/
lemma not_reachable_across_chain_cut {H : SimpleGraph W} {p q : W}
    {m : ℕ} (hm : 3 ≤ m) (j₀ i : Fin m) {u v : Fin m × W}
    (hu : chainRank hm j₀ u.1 ≤ chainRank hm j₀ i)
    (hv : chainRank hm j₀ i < chainRank hm j₀ v.1) :
    ¬ (((ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀}).deleteEdges
        {linkEdge p q hm i}).Reachable u v := by
  rintro ⟨w⟩
  have htr : ((ringGraph H p q hm).deleteEdges
      {linkEdge p q hm j₀, linkEdge p q hm i}).Reachable u v := by
    refine ⟨w.transfer _ fun e he ↦ ?_⟩
    have he1 := w.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at he1 ⊢
    rw [edgeSet_deleteEdges] at he1
    refine ⟨he1.1.1, ?_⟩
    rintro (rfl | hsingle)
    · exact he1.1.2 (Set.mem_singleton _)
    · exact he1.2 hsingle
  rcases htr with ⟨w'⟩
  have hle := walk_trapped_below_cut hm j₀ i w' hu
  omega

/-- Every `linkEdge i` (`i ≠ j₀`) is a bridge of `(ringGraph H p q hm).deleteEdges {linkEdge j₀}`. -/
lemma isBridge_linkEdge_in_chain {H : SimpleGraph W} {p q : W}
    {m : ℕ} (hm : 3 ≤ m) (j₀ i : Fin m) (hi : i ≠ j₀) :
    ((ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀}).IsBridge (linkEdge p q hm i) := by
  dsimp [linkEdge]
  rw [isBridge_iff]
  apply not_reachable_across_chain_cut hm j₀ i (le_refl _)
  rw [chainRank_step hm j₀ i hi]
  omega

/-- Any simple cycle in `ringGraph` avoiding at least one `linkEdge j₀` must avoid all `linkEdge`s
and projects to a simple cycle of the same length in `H`. -/
lemma cycle_avoiding_one_link_projects_to_H {H : SimpleGraph W} {p q : W}
    {m : ℕ} (hm : 3 ≤ m) {u₀ : Fin m × W} {c : (ringGraph H p q hm).Walk u₀ u₀}
    (hc : c.IsCycle) {j₀ : Fin m} (hj₀ : linkEdge p q hm j₀ ∉ c.edges) :
    ∃ (w₀ : W) (cH : H.Walk w₀ w₀), cH.IsCycle ∧ cH.length = c.length := by
  let G_chain := (ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀}
  have hp_del : ∀ e ∈ c.edges, e ∉ ({linkEdge p q hm j₀} : Set (Sym2 (Fin m × W))) :=
    fun e he hmem ↦ hj₀ ((Set.mem_singleton_iff.mp hmem) ▸ he)
  let c_ch : G_chain.Walk u₀ u₀ := c.toDeleteEdges {linkEdge p q hm j₀} hp_del
  have hc_ch : c_ch.IsCycle := hc.transfer _
  have hno_links : ∀ i : Fin m, linkEdge p q hm i ∉ c.edges := by
    intro i hi_mem
    by_cases hij : i = j₀
    · subst hij; exact hj₀ hi_mem
    · have hbr := isBridge_linkEdge_in_chain (H := H) (p := p) (q := q) hm j₀ i hij
      have hi_ch : linkEdge p q hm i ∈ c_ch.edges := by
        dsimp [c_ch, Walk.toDeleteEdges]
        rwa [Walk.edges_transfer]
      exact hbr.notMem_edges_of_isCycle hc_ch hi_ch
  have hsame_copy : ∀ {x y : Fin m × W} (w : (ringGraph H p q hm).Walk x y),
      (∀ i : Fin m, linkEdge p q hm i ∉ w.edges) →
      ∀ z ∈ w.support, z.1 = x.1 := by
    intro x y w hw z hz
    induction w with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hz
      rw [hz]
    | @cons x₁ x₂ _ hadj rest ih =>
      have hw_rest : ∀ i, linkEdge p q hm i ∉ rest.edges :=
        fun i hi ↦ hw i (List.mem_cons_of_mem _ hi)
      have hx₁₂ : x₂.1 = x₁.1 := by
        rcases ringGraph_adj_cases hadj with ⟨h1, _⟩ | ⟨he, _, _, _⟩ | ⟨he, _, _, _⟩
        · exact h1.symm
        · exfalso; exact hw x₁.1 (by simp [Walk.edges_cons, he])
        · exfalso; exact hw x₂.1 (by simp [Walk.edges_cons, he])
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz_rest
      · rfl
      · rw [ih hw_rest hz_rest, hx₁₂]
  let S_copy : Set (Fin m × W) := {z | z.1 = u₀.1}
  have hsub : ∀ z ∈ c.support, z ∈ S_copy := hsame_copy c hno_links
  let c_ind := c.induce S_copy hsub
  have hc_ind : c_ind.IsCycle := (Walk.isCycle_induce).mpr hc
  let projHom : (ringGraph H p q hm).induce S_copy →g H :=
    { toFun := fun z ↦ z.1.2
      map_rel' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab' : (ringGraph H p q hm).Adj a b := hab
        have heq_idx : a.1 = b.1 := ha.trans hb.symm
        rcases hab' with ⟨_, hH⟩ | ⟨hnext, _, _⟩ | ⟨hnext, _, _⟩
        · exact hH
        · exfalso; exact finNext_ne_self hm a.1 (hnext.symm.trans heq_idx.symm)
        · exfalso; exact finNext_ne_self hm b.1 (hnext.symm.trans heq_idx) }
  have hinj : Injective projHom := by
    rintro ⟨⟨i₁, w₁⟩, hi₁⟩ ⟨⟨i₂, w₂⟩, hi₂⟩ hEq
    dsimp [projHom] at hEq
    dsimp [S_copy] at hi₁ hi₂
    subst hEq
    have : i₁ = i₂ := hi₁.trans hi₂.symm
    subst this; rfl
  exact ⟨u₀.2, c_ind.map projHom, hc_ind.map hinj, by simp [c_ind]⟩

/-- Any simple path inside a single copy `{i₀} × W` from `(i₀, p)` to `(i₀, q)` has length in
`[a, b]`. -/
lemma single_copy_path_bounds {H : SimpleGraph W} {p q : W} {m : ℕ} (hm : 3 ≤ m)
    {a b : ℕ}
    (hbounds : ∀ P : H.Walk p q, P.IsPath → a ≤ P.length ∧ P.length ≤ b)
    (j₀ i₀ : Fin m)
    (Q : ((ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀}).Walk (i₀, p) (i₀, q))
    (hQ : Q.IsPath)
    (hstay : ∀ z ∈ Q.support, z.1 = i₀) :
    a ≤ Q.length ∧ Q.length ≤ b := by
  let G_ch := (ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀}
  let S_copy : Set (Fin m × W) := {z | z.1 = i₀}
  let Q_ind := Q.induce S_copy hstay
  have hQ_ind : Q_ind.IsPath := (Walk.isPath_induce).mpr hQ
  let projHom : G_ch.induce S_copy →g H :=
    { toFun := fun z ↦ z.1.2
      map_rel' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        have hxy' : (ringGraph H p q hm).Adj x y := (deleteEdges_adj.mp hxy).1
        have heq_idx : x.1 = y.1 := hx.trans hy.symm
        rcases hxy' with ⟨_, hH⟩ | ⟨hnext, _, _⟩ | ⟨hnext, _, _⟩
        · exact hH
        · exfalso; exact finNext_ne_self hm x.1 (hnext.symm.trans heq_idx.symm)
        · exfalso; exact finNext_ne_self hm y.1 (hnext.symm.trans heq_idx) }
  have hinj : Injective projHom := by
    rintro ⟨⟨i₁, w₁⟩, hi₁⟩ ⟨⟨i₂, w₂⟩, hi₂⟩ hEq
    dsimp [projHom] at hEq
    dsimp [S_copy] at hi₁ hi₂
    subst hEq
    have : i₁ = i₂ := hi₁.trans hi₂.symm
    subst this; rfl
  let P_H : H.Walk p q := Q_ind.map projHom
  have hP_H : P_H.IsPath := hQ_ind.map hinj
  have hlen : P_H.length = Q.length := by simp [P_H, Q_ind]
  rw [← hlen]
  exact hbounds P_H hP_H

/-- Index at chain rank `r < m` after `j₀`. -/
def vertAtRank {m : ℕ} (hm : 3 ≤ m) (j₀ : Fin m) (r : ℕ) : Fin m :=
  ⟨((finNext hm j₀).1 + r) % m, Nat.mod_lt _ (by omega)⟩

lemma vertAtRank_zero {m : ℕ} (hm : 3 ≤ m) (j₀ : Fin m) :
    vertAtRank hm j₀ 0 = finNext hm j₀ := by
  ext; dsimp [vertAtRank]; exact Nat.mod_eq_of_lt (finNext hm j₀).2

lemma vertAtRank_succ {m : ℕ} (hm : 3 ≤ m) (j₀ : Fin m) (r : ℕ) :
    vertAtRank hm j₀ (r + 1) = finNext hm (vertAtRank hm j₀ r) := by
  ext; dsimp [vertAtRank, finNext]
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_assoc ((j₀.1 + 1) % m) r 1, Nat.mod_add_mod]

lemma chainRank_vertAtRank {m : ℕ} (hm : 3 ≤ m) (j₀ : Fin m) {r : ℕ} (hr : r < m) :
    chainRank hm j₀ (vertAtRank hm j₀ r) = r := by
  induction r with
  | zero =>
    rw [vertAtRank_zero, chainRank_finNext_self]
  | succ r ih =>
    have hr' : r < m := by omega
    have hne : vertAtRank hm j₀ r ≠ j₀ := by
      intro hEq
      have hcr := ih hr'
      rw [hEq, chainRank_last] at hcr
      omega
    rw [vertAtRank_succ, chainRank_step hm j₀ _ hne, ih hr']

lemma vertAtRank_last {m : ℕ} (hm : 3 ≤ m) (j₀ : Fin m) :
    vertAtRank hm j₀ (m - 1) = j₀ := by
  apply eq_of_chainRank_eq hm j₀
  rw [chainRank_vertAtRank hm j₀ (by omega), chainRank_last]

/-- Induction along the open linear bridge-chain `G_chain`. -/
lemma chain_path_length_bounds {H : SimpleGraph W} {p q : W}
    {m : ℕ} (hm : 3 ≤ m) {a b : ℕ}
    (hbounds : ∀ P : H.Walk p q, P.IsPath → a ≤ P.length ∧ P.length ≤ b)
    (j₀ : Fin m) :
    ∀ (r : ℕ), r < m →
      ∀ (Q : ((ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀}).Walk
        (vertAtRank hm j₀ 0, p) (vertAtRank hm j₀ r, q)),
      Q.IsPath →
      (∀ z ∈ Q.support, chainRank hm j₀ z.1 ≤ r) →
      (r + 1) * a + r ≤ Q.length ∧ Q.length ≤ (r + 1) * b + r := by
  classical
  let G_ch := (ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀}
  intro r
  induction r with
  | zero =>
    intro _hr Q hQ hle
    have hstay : ∀ z ∈ Q.support, z.1 = vertAtRank hm j₀ 0 := by
      intro z hz
      have h0 : chainRank hm j₀ z.1 = 0 := Nat.eq_zero_of_le_zero (hle z hz)
      apply eq_of_chainRank_eq hm j₀
      rw [h0, chainRank_vertAtRank hm j₀ _hr]
    have hb0 := single_copy_path_bounds hm hbounds j₀ (vertAtRank hm j₀ 0) Q hQ hstay
    omega
  | succ r ih =>
    intro hr1 Q hQ hle
    have hr : r < m := by omega
    let i_r := vertAtRank hm j₀ r
    let i_s := vertAtRank hm j₀ (r + 1)
    have his_eq : i_s = finNext hm i_r := vertAtRank_succ hm j₀ r
    have hir_rank : chainRank hm j₀ i_r = r := chainRank_vertAtRank hm j₀ hr
    have his_rank : chainRank hm j₀ i_s = r + 1 := chainRank_vertAtRank hm j₀ hr1
    have h0_rank : chainRank hm j₀ (vertAtRank hm j₀ 0) = 0 :=
      chainRank_vertAtRank hm j₀ (by omega)
    have hsep : ¬ (G_ch.deleteEdges {linkEdge p q hm i_r}).Reachable
        (vertAtRank hm j₀ 0, p) (i_s, q) := by
      apply not_reachable_across_chain_cut hm j₀ i_r
      · rw [h0_rank, hir_rank]; omega
      · rw [hir_rank, his_rank]; omega
    have hlink_in_Q : linkEdge p q hm i_r ∈ Q.edges :=
      Q.mem_edges_of_not_reachable_deleteEdges hsep
    have his_p_in_Q : (i_s, p) ∈ Q.support := by
      have hmem : linkEdge p q hm i_r = s((i_r, q), (i_s, p)) := by
        dsimp [linkEdge]; rw [his_eq]
      rw [hmem] at hlink_in_Q
      exact Q.snd_mem_support_of_mem_edges hlink_in_Q
    let Q₁ := Q.takeUntil (i_s, p) his_p_in_Q
    let Q₂ := Q.dropUntil (i_s, p) his_p_in_Q
    have hQ_eq : Q₁.append Q₂ = Q := Walk.take_spec Q his_p_in_Q
    have hQ₁_path : Q₁.IsPath := hQ.takeUntil his_p_in_Q
    have hQ₂_path : Q₂.IsPath := hQ.dropUntil his_p_in_Q
    have hlen_sum : Q.length = Q₁.length + Q₂.length := by
      rw [← hQ_eq, Walk.length_append]
    have hnot_link_Q₂ : linkEdge p q hm i_r ∉ Q₂.edges := by
      have heq_link : linkEdge p q hm i_r = s((i_s, p), (i_r, q)) := by
        rw [Sym2.eq_swap]; dsimp [linkEdge]; rw [his_eq]
      rw [heq_link]
      apply hQ₂_path.isTrail.notMem_edges_of_not_reachable
      · intro hreach
        apply not_reachable_across_chain_cut (H := H) (p := p) (q := q) hm j₀ i_r
          (u := (i_r, q)) (v := (i_s, p)) (le_refl _) (by rw [hir_rank, his_rank]; omega)
        have hEqSet : ({s((i_s, p), (i_r, q))} : Set (Sym2 (Fin m × W))) =
            {linkEdge p q hm i_r} := by rw [← heq_link]
        rw [← hEqSet]
        exact hreach.symm
      · intro hreach
        apply not_reachable_across_chain_cut (H := H) (p := p) (q := q) hm j₀ i_r
          (u := (i_r, q)) (v := (i_s, q)) (le_refl _) (by rw [hir_rank, his_rank]; omega)
        have hEqSet : ({s((i_s, p), (i_r, q))} : Set (Sym2 (Fin m × W))) =
            {linkEdge p q hm i_r} := by rw [← heq_link]
        rw [← hEqSet]
        exact hreach.symm
    have hQ₂_stay : ∀ z ∈ Q₂.support, z.1 = i_s := by
      have hQ₂_sub : ∀ z ∈ Q₂.support, z ∈ Q.support := by
        intro z hz
        rw [← hQ_eq]
        exact mem_support_append_right Q₁ Q₂ hz
      suffices hwalk : ∀ {u v : Fin m × W} (w : G_ch.Walk u v),
          (∀ z ∈ w.support, chainRank hm j₀ z.1 ≤ r + 1) →
          linkEdge p q hm i_r ∉ w.edges →
          chainRank hm j₀ u.1 = r + 1 →
          ∀ z ∈ w.support, z.1 = i_s by
        exact hwalk Q₂ (fun z hz ↦ hle z (hQ₂_sub z hz)) hnot_link_Q₂ his_rank
      intro u v w hw_le hw_no hu_rk z hz
      induction w with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        rw [hz]
        apply eq_of_chainRank_eq hm j₀
        rw [hu_rk, his_rank]
      | @cons x y _ hadj rest ih_w =>
        have hy_le : chainRank hm j₀ y.1 ≤ r + 1 :=
          hw_le y (List.mem_cons_of_mem _ (Walk.start_mem_support _))
        have hy_rk : chainRank hm j₀ y.1 = r + 1 := by
          rcases deleteEdges_adj.mp hadj with ⟨hxy, hnot_j₀⟩
          rcases ringGraph_adj_cases hxy with ⟨h1, _⟩ | ⟨he, h1, _, _⟩ | ⟨he, h1, _, _⟩
          · rw [← h1]; exact hu_rk
          · have hxj₀ : x.1 ≠ j₀ := fun h ↦ hnot_j₀ (by simp [he, h])
            have hst := chainRank_step hm j₀ x.1 hxj₀
            rw [h1, hst, hu_rk] at hy_le
            omega
          · have hyj₀ : y.1 ≠ j₀ := fun h ↦ hnot_j₀ (by simp [he, h])
            have hst := chainRank_step hm j₀ y.1 hyj₀
            have hy_rk_r : chainRank hm j₀ y.1 = r := by rw [h1, hst] at hu_rk; omega
            have hy_eq_ir : y.1 = i_r :=
              eq_of_chainRank_eq hm j₀ _ _ (hy_rk_r.trans hir_rank.symm)
            exfalso
            apply hw_no
            rw [Walk.edges_cons, List.mem_cons]
            left
            rw [he, hy_eq_ir]
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz_rest
        · apply eq_of_chainRank_eq hm j₀; rw [hu_rk, his_rank]
        · exact ih_w (fun w hw ↦ hw_le w (List.mem_cons_of_mem _ hw))
            (fun h ↦ hw_no (List.mem_cons_of_mem _ h)) hy_rk hz_rest
    have hQ₂_bounds := single_copy_path_bounds hm hbounds j₀ i_s Q₂ hQ₂_path hQ₂_stay
    have hlink_in_Q₁ : linkEdge p q hm i_r ∈ Q₁.edges := by
      rw [← hQ_eq, Walk.edges_append, List.mem_append] at hlink_in_Q
      exact hlink_in_Q.resolve_right hnot_link_Q₂
    have heq_link_end : s((i_s, p), (i_r, q)) ∈ Q₁.edges := by
      have h1 : linkEdge p q hm i_r = s((i_s, p), (i_r, q)) := by
        rw [Sym2.eq_swap]; dsimp [linkEdge]; rw [his_eq]
      rwa [← h1]
    have hpen : Q₁.penultimate = (i_r, q) :=
      (hQ₁_path.eq_penultimate_of_mem_edges heq_link_end).symm
    have hQ₁_not_nil : ¬ Q₁.Nil := by
      intro hnil
      have hEq := hnil.eq
      have hrkEq := congrArg (fun z : Fin m × W ↦ chainRank hm j₀ z.1) hEq
      dsimp at hrkEq
      rw [h0_rank, his_rank] at hrkEq
      omega
    let Q₁' : G_ch.Walk (vertAtRank hm j₀ 0, p) (i_r, q) :=
      Q₁.dropLast.copy rfl hpen
    have hQ₁'_path : Q₁'.IsPath := (Walk.isPath_copy _ _ _).mpr hQ₁_path.dropLast
    have hQ₁'_len : Q₁'.length + 1 = Q₁.length := by
      dsimp [Q₁']
      rw [Walk.length_copy, Walk.length_dropLast_add_one hQ₁_not_nil]
    have his_p_not_Q₁' : (i_s, p) ∉ Q₁'.support := by
      dsimp [Q₁']
      rw [Walk.support_copy]
      have hsup_eq : Q₁.dropLast.support ++ [(i_s, p)] = Q₁.support :=
        Walk.support_dropLast_concat hQ₁_not_nil
      have hnd := hQ₁_path.support_nodup
      rw [← hsup_eq, List.nodup_append'] at hnd
      intro hmem
      exact hnd.2.2 hmem (List.mem_singleton_self _)
    have hQ₁'_le_r : ∀ z ∈ Q₁'.support, chainRank hm j₀ z.1 ≤ r := by
      have hQ₁'_le_r1 : ∀ z ∈ Q₁'.support, chainRank hm j₀ z.1 ≤ r + 1 := by
        intro z hz
        dsimp [Q₁'] at hz
        rw [Walk.support_copy] at hz
        have hz_Q₁ : z ∈ Q₁.support := by
          rw [Walk.support_dropLast hQ₁_not_nil] at hz
          exact List.dropLast_subset _ hz
        have hz_Q : z ∈ Q.support := by
          rw [← hQ_eq]
          exact mem_support_append_left Q₁ Q₂ hz_Q₁
        exact hle z hz_Q
      suffices hwalk_r : ∀ {u v : Fin m × W} (w : G_ch.Walk u v),
          (∀ z ∈ w.support, chainRank hm j₀ z.1 ≤ r + 1) →
          (i_s, p) ∉ w.support →
          chainRank hm j₀ u.1 ≤ r →
          ∀ z ∈ w.support, chainRank hm j₀ z.1 ≤ r by
        exact hwalk_r Q₁' hQ₁'_le_r1 his_p_not_Q₁' (by rw [h0_rank]; omega)
      intro u v w hw_r1 hw_no_isp hu_le z hz
      induction w with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        rw [hz]; exact hu_le
      | @cons x y _ hadj rest ih_w =>
        have hy_r1 : chainRank hm j₀ y.1 ≤ r + 1 :=
          hw_r1 y (List.mem_cons_of_mem _ (Walk.start_mem_support _))
        have hy_ne_isp : y ≠ (i_s, p) :=
          fun h ↦ hw_no_isp (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support _))
        have hy_le : chainRank hm j₀ y.1 ≤ r := by
          rcases deleteEdges_adj.mp hadj with ⟨hxy, hnot_j₀⟩
          rcases ringGraph_adj_cases hxy with ⟨h1, _⟩ | ⟨he, h1, _, h3⟩ | ⟨he, h1, _, _⟩
          · rw [← h1]; exact hu_le
          · have hxj₀ : x.1 ≠ j₀ := fun h ↦ hnot_j₀ (by simp [he, h])
            have hst := chainRank_step hm j₀ x.1 hxj₀
            by_cases hlt_r : chainRank hm j₀ x.1 < r
            · rw [h1, hst]; omega
            · have hx_rk_r : chainRank hm j₀ x.1 = r := by omega
              have hx_eq_ir : x.1 = i_r :=
                eq_of_chainRank_eq hm j₀ _ _ (hx_rk_r.trans hir_rank.symm)
              have hy_eq_is : y.1 = i_s := by rw [h1, hx_eq_ir, his_eq]
              exfalso
              exact hy_ne_isp (Prod.ext hy_eq_is h3)
          · have hyj₀ : y.1 ≠ j₀ := fun h ↦ hnot_j₀ (by simp [he, h])
            have hst := chainRank_step hm j₀ y.1 hyj₀
            rw [h1, hst] at hu_le
            omega
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz_rest
        · exact hu_le
        · exact ih_w (fun w hw ↦ hw_r1 w (List.mem_cons_of_mem _ hw))
            (fun h ↦ hw_no_isp (List.mem_cons_of_mem _ h)) hy_le hz_rest
    have hQ₁'_bounds := ih hr Q₁' hQ₁'_path hQ₁'_le_r
    have hma_step : (r + 1 + 1) * a = (r + 1) * a + a := Nat.succ_mul (r + 1) a
    have hmb_step : (r + 1 + 1) * b = (r + 1) * b + b := Nat.succ_mul (r + 1) b
    omega

/-- Every simple cycle `c` in `ringGraph H p q hm` either projects to a simple cycle of the same
length in `H`, or traverses all `m` copies and has length in `[m * (a + 1), m * (b + 1)]`. -/
lemma ringGraph_cycle_dichotomy {H : SimpleGraph W} {p q : W}
    {m : ℕ} (hm : 3 ≤ m) {a b : ℕ}
    (hbounds : ∀ P : H.Walk p q, P.IsPath → a ≤ P.length ∧ P.length ≤ b)
    {u₀ : Fin m × W} {c : (ringGraph H p q hm).Walk u₀ u₀} (hc : c.IsCycle) :
    (∃ (w₀ : W) (cH : H.Walk w₀ w₀), cH.IsCycle ∧ cH.length = c.length) ∨
    (m * (a + 1) ≤ c.length ∧ c.length ≤ m * (b + 1)) := by
  classical
  by_cases hex_miss : ∃ j₀ : Fin m, linkEdge p q hm j₀ ∉ c.edges
  · rcases hex_miss with ⟨j₀, hj₀⟩
    exact Or.inl (cycle_avoiding_one_link_projects_to_H hm hc hj₀)
  · push Not at hex_miss
    right
    let j₀ : Fin m := ⟨m - 1, by omega⟩
    have hlink_j₀ : linkEdge p q hm j₀ ∈ c.edges := hex_miss j₀
    let v_start : Fin m × W := (vertAtRank hm j₀ 0, p)
    have hv_start_eq : (finNext hm j₀, p) = v_start := by
      dsimp [v_start]; rw [vertAtRank_zero]
    have hv_start_mem : v_start ∈ c.support := by
      have he : s((j₀, q), v_start) ∈ c.edges := by
        dsimp [linkEdge] at hlink_j₀; rwa [hv_start_eq] at hlink_j₀
      exact c.snd_mem_support_of_mem_edges he
    let c₀ := c.rotate v_start hv_start_mem
    have hc₀ : c₀.IsCycle := hc.rotate hv_start_mem
    have hlen₀ : c₀.length = c.length := by
      have hperm := c.rotate_edges v_start hv_start_mem
      rw [← Walk.length_edges, ← Walk.length_edges, hperm.perm.length_eq]
    have he_c₀ : s(v_start, (j₀, q)) ∈ c₀.edges := by
      rw [Sym2.eq_swap, (c.rotate_edges v_start hv_start_mem).mem_iff]
      dsimp [linkEdge] at hlink_j₀; rwa [hv_start_eq] at hlink_j₀
    have hex_oriented : ∃ c₁ : (ringGraph H p q hm).Walk v_start v_start,
        c₁.IsCycle ∧ c₁.length = c.length ∧ c₁.penultimate = (j₀, q) := by
      rcases hc₀.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he_c₀ with
        hsnd | hpen
      · refine ⟨c₀.reverse, hc₀.reverse, by rw [Walk.length_reverse, hlen₀], ?_⟩
        rw [Walk.penultimate_reverse]
        exact hsnd.symm
      · exact ⟨c₀, hc₀, hlen₀, hpen.symm⟩
    rcases hex_oriented with ⟨c₁, hc₁, hlen₁, hpen₁⟩
    have hv_last_eq : (vertAtRank hm j₀ (m - 1), q) = (j₀, q) := by
      rw [vertAtRank_last]
    let P_raw : (ringGraph H p q hm).Walk v_start (vertAtRank hm j₀ (m - 1), q) :=
      c₁.dropLast.copy rfl (hpen₁.trans hv_last_eq.symm)
    have hP_raw_path : P_raw.IsPath := (Walk.isPath_copy _ _ _).mpr hc₁.isPath_dropLast
    have hP_raw_len : P_raw.length + 1 = c.length := by
      dsimp [P_raw]
      rw [Walk.length_copy, Walk.length_dropLast_add_one hc₁.not_nil, hlen₁]
    have hnot_j₀_Praw : linkEdge p q hm j₀ ∉ P_raw.edges := by
      dsimp [P_raw]
      rw [Walk.edges_copy]
      have hlast_edge : s(c₁.penultimate, v_start) = linkEdge p q hm j₀ := by
        rw [hpen₁]; dsimp [linkEdge]; rw [hv_start_eq]
      rw [← hlast_edge]
      exact last_edge_notMem_dropLast_edges c₁ hc₁.isTrail hc₁.not_nil
    let G_ch := (ringGraph H p q hm).deleteEdges {linkEdge p q hm j₀}
    have hp_del : ∀ e ∈ P_raw.edges, e ∉ ({linkEdge p q hm j₀} : Set (Sym2 (Fin m × W))) :=
      fun e he hmem ↦ hnot_j₀_Praw ((Set.mem_singleton_iff.mp hmem) ▸ he)
    let Q_full : G_ch.Walk (vertAtRank hm j₀ 0, p) (vertAtRank hm j₀ (m - 1), q) :=
      P_raw.toDeleteEdges {linkEdge p q hm j₀} hp_del
    have hQ_full_path : Q_full.IsPath := hP_raw_path.transfer _
    have hQ_full_len : Q_full.length = P_raw.length := by
      dsimp [Q_full, Walk.toDeleteEdges]
      exact Walk.length_transfer _ _
    have hQ_full_le : ∀ z ∈ Q_full.support, chainRank hm j₀ z.1 ≤ m - 1 := by
      intro z _
      have hlt : chainRank hm j₀ z.1 < m := Nat.mod_lt _ (by omega)
      omega
    have hbounds_full :=
      chain_path_length_bounds hm hbounds j₀ (m - 1) (by omega) Q_full hQ_full_path hQ_full_le
    rw [show m - 1 + 1 = m by omega, hQ_full_len] at hbounds_full
    have hma : m * (a + 1) = m * a + m := Nat.mul_succ m a
    have hmb : m * (b + 1) = m * b + m := Nat.mul_succ m b
    omega

/-- Arithmetic dyadic gap lemma: if `1 ≤ a` and `b ≤ 2 * a`, there exists `m ≥ 3` such that
`[m * (a + 1), m * (b + 1)]` contains no power of two `2 ^ k`. -/
lemma exists_ring_size_avoiding_powers_of_two {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ 2 * a) :
    ∃ m : ℕ, 3 ≤ m ∧ ∀ (k L : ℕ), m * (a + 1) ≤ L → L ≤ m * (b + 1) → L ≠ 2 ^ k := by
  let A := a + 1
  let B := b + 1
  have hA : 2 ≤ A := by omega
  have hB_le : B + 1 ≤ 2 * A := by omega
  let t := A * (B + 3)
  have ht_pow : A * (B + 3) < 2 ^ t := Nat.lt_two_pow_self
  let q_div := 2 ^ t / A
  let m := q_div + 1
  have hdiv_mod : A * q_div + 2 ^ t % A = 2 ^ t := Nat.div_add_mod (2 ^ t) A
  have hmod_lt : 2 ^ t % A < A := Nat.mod_lt _ (by omega)
  have hq_ge : B + 3 ≤ q_div := by
    by_contra hlt
    have hle : q_div ≤ B + 2 := by omega
    have hmul : A * q_div ≤ A * (B + 2) := Nat.mul_le_mul_left A hle
    have hsum : A * (B + 2) + A = A * (B + 3) := (Nat.mul_succ A (B + 2)).symm
    omega
  have hm3 : 3 ≤ m := by omega
  have hlow : 2 ^ t < m * A := by
    have h1 : m * A = A * q_div + A := by
      dsimp [m]
      rw [Nat.succ_mul, Nat.mul_comm q_div A]
    omega
  have hhigh : m * B < 2 ^ (t + 1) := by
    have h1 : q_div * (B + 1) ≤ q_div * (2 * A) := Nat.mul_le_mul_left q_div hB_le
    have h2 : q_div * (2 * A) = 2 * (A * q_div) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q_div 2, Nat.mul_assoc, Nat.mul_comm q_div A]
    have h3 : A * q_div ≤ 2 ^ t := by omega
    have h4 : 2 * 2 ^ t = 2 ^ (t + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h5 : q_div * (B + 1) = q_div * B + q_div := Nat.mul_succ q_div B
    have h6 : m * B = q_div * B + B := Nat.succ_mul q_div B
    omega
  refine ⟨m, hm3, fun k L hL1 hL2 hEq ↦ ?_⟩
  change m * A ≤ L at hL1
  change L ≤ m * B at hL2
  by_cases hkt : k ≤ t
  · have hk_le : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hkt
    omega
  · have htk : t + 1 ≤ k := by omega
    have hk_ge : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) htk
    omega

end RingConstruction

/-! ### Part 4: Proofs of Theorems 4, 5, and 6 in `Challenge.lean` -/

/-- Complete proof of Theorem 4 (`garcia_cubic_two_attachment_strict_of_cubic_erdos_64`). -/
theorem garcia_cubic_two_attachment_strict_of_cubic_erdos_64_proof :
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
  intro hCubic W H _ _ p q hpq hdp hdq hd3 hReach hNo
  classical
  rcases exists_min_max_isPath hpq hReach with ⟨P_min, P_max, hP_min, hP_max, hbounds, ha1⟩
  refine ⟨P_min, P_max, hP_min, hP_max, hbounds, ?_⟩
  by_contra hlt
  have hba : P_max.length ≤ 2 * P_min.length := by omega
  rcases exists_ring_size_avoiding_powers_of_two ha1 hba with ⟨m, hm3, havoid⟩
  let G_ring := ringGraph H p q hm3
  have : Nonempty (Fin m × W) := ⟨(⟨0, by omega⟩, p)⟩
  have hreg : G_ring.IsRegularOfDegree 3 := by
    rintro ⟨i, v⟩
    by_cases hvp : v = p
    · rw [hvp, degree_ringGraph_p H p q hm3 hpq i, hdp]
    · by_cases hvq : v = q
      · rw [hvq, degree_ringGraph_q H p q hm3 hpq i, hdq]
      · rw [degree_ringGraph_internal H p q hm3 i hvp hvq, hd3 v hvp hvq]
  rcases hCubic (Fin m × W) G_ring hreg with ⟨k, u₀, c, hk, hc, hlen⟩
  rcases ringGraph_cycle_dichotomy hm3 hbounds hc with ⟨w₀, cH, hcH, hlenH⟩ | ⟨hL1, hL2⟩
  · exact hNo ⟨k, w₀, cH, hk, hcH, hlenH.trans hlen⟩
  · exact havoid k c.length hL1 hL2 hlen

/-- Forward implication from general `Erdős #64` (`minDegree ≥ 3`) to the strict generalized
Garcia two-attachment bound `max S ≥ 2 * min S + 1`. -/
lemma garcia_general_strict_of_erdos_64 :
    (∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      p ≠ q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v ≥ 3) →
      H.Reachable p q →
      (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      ∃ (P_min P_max : H.Walk p q),
        P_min.IsPath ∧ P_max.IsPath ∧
        (∀ P : H.Walk p q, P.IsPath → P_min.length ≤ P.length ∧ P.length ≤ P_max.length) ∧
        2 * P_min.length + 1 ≤ P_max.length := by
  intro hErdos W H _ _ p q hpq hdp hdq hdge3 hReach hNo
  classical
  rcases exists_min_max_isPath hpq hReach with ⟨P_min, P_max, hP_min, hP_max, hbounds, ha1⟩
  refine ⟨P_min, P_max, hP_min, hP_max, hbounds, ?_⟩
  by_contra hlt
  have hba : P_max.length ≤ 2 * P_min.length := by omega
  rcases exists_ring_size_avoiding_powers_of_two ha1 hba with ⟨m, hm3, havoid⟩
  let G_ring := ringGraph H p q hm3
  have : Nonempty (Fin m × W) := ⟨(⟨0, by omega⟩, p)⟩
  have hmindeg : 3 ≤ G_ring.minDegree := by
    refine le_minDegree_of_forall_le_degree _ 3 ?_
    rintro ⟨i, v⟩
    by_cases hvp : v = p
    · rw [hvp, degree_ringGraph_p H p q hm3 hpq i, hdp]
    · by_cases hvq : v = q
      · rw [hvq, degree_ringGraph_q H p q hm3 hpq i, hdq]
      · rw [degree_ringGraph_internal H p q hm3 i hvp hvq]; exact hdge3 v hvp hvq
  rcases hErdos (Fin m × W) G_ring hmindeg with ⟨k, u₀, c, hk, hc, hlen⟩
  rcases ringGraph_cycle_dichotomy hm3 hbounds hc with ⟨w₀, cH, hcH, hlenH⟩ | ⟨hL1, hL2⟩
  · exact hNo ⟨k, w₀, cH, hk, hcH, hlenH.trans hlen⟩
  · exact havoid k c.length hL1 hL2 hlen

/-! ### Part 5: Dumbbell Bridge Gadget `G₁ — p — q — G₂` (`Garcia → Erdős #64`) -/

section DumbbellGadget

variable {V : Type u}

/-- Vertex type `Bool ⊕ (Bool × V)` of the dumbbell two-attachment gadget. -/
abbrev DumbbellVert (V : Type u) : Type u := Bool ⊕ (Bool × V)

/-- Symmetric adjacency relation of `dumbbellGraph G x₀`. -/
def dumbbellAdj (G : SimpleGraph V) (x₀ : V) : DumbbellVert V → DumbbellVert V → Prop
  | .inl b₁, .inl b₂ => b₁ ≠ b₂
  | .inl b₁, .inr (b₂, v) => b₁ = b₂ ∧ v = x₀
  | .inr (b₁, v), .inl b₂ => b₁ = b₂ ∧ v = x₀
  | .inr (b₁, u), .inr (b₂, v) => b₁ = b₂ ∧ G.Adj u v

/-- The dumbbell two-attachment gadget `G₁ — p — q — G₂`. -/
def dumbbellGraph (G : SimpleGraph V) (x₀ : V) : SimpleGraph (DumbbellVert V) where
  Adj := dumbbellAdj G x₀
  symm := ⟨fun u w h ↦ by
    rcases u with (b₁ | ⟨b₁, x⟩) <;> rcases w with (b₂ | ⟨b₂, y⟩)
    · exact h.symm
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with (b | ⟨b, x⟩)
    · exact h rfl
    · exact G.loopless.irrefl x h.2⟩

instance instDecidableRelDumbbell (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (x₀ : V) : DecidableRel (dumbbellGraph G x₀).Adj := by
  intro u w
  rcases u with (b₁ | ⟨b₁, x⟩) <;> rcases w with (b₂ | ⟨b₂, y⟩)
  · exact inferInstanceAs (Decidable (b₁ ≠ b₂))
  · exact inferInstanceAs (Decidable (b₁ = b₂ ∧ y = x₀))
  · exact inferInstanceAs (Decidable (b₁ = b₂ ∧ x = x₀))
  · exact inferInstanceAs (Decidable (b₁ = b₂ ∧ G.Adj x y))

/-- Boolean side of any dumbbell vertex (`false` for `p` and `G₁`, `true` for `q` and `G₂`). -/
def dumbbellSide : DumbbellVert V → Bool
  | .inl b => b
  | .inr (b, _) => b

/-- `s(p, q)` is a bridge of `dumbbellGraph G x₀`. -/
lemma isBridge_dumbbell_pq (G : SimpleGraph V) (x₀ : V) :
    (dumbbellGraph G x₀).IsBridge s(.inl false, .inl true) := by
  rw [isBridge_iff]
  rintro ⟨w⟩
  have walk_side : ∀ {a b : DumbbellVert V},
      ((dumbbellGraph G x₀).deleteEdges {s(.inl false, .inl true)}).Walk a b →
      dumbbellSide a = false → dumbbellSide b = false := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons x y _ hxy rest ih =>
      rcases deleteEdges_adj.mp hxy with ⟨hadj, hne⟩
      have hy : dumbbellSide y = false := by
        rcases x with (b₁ | ⟨b₁, u⟩) <;> rcases y with (b₂ | ⟨b₂, v⟩)
        · dsimp [dumbbellSide] at ha ⊢
          subst ha
          rcases b₂ with (_ | _)
          · rfl
          · exfalso; exact hne (Set.mem_singleton _)
        · dsimp [dumbbellSide] at ha ⊢; rw [← hadj.1, ha]
        · dsimp [dumbbellSide] at ha ⊢; rw [← hadj.1, ha]
        · dsimp [dumbbellSide] at ha ⊢; rw [← hadj.1, ha]
      exact ih hy
  have hfalse : dumbbellSide (.inl true : DumbbellVert V) = false := walk_side w rfl
  nomatch hfalse

/-- `s(inl b, inr (b, x₀))` is a bridge of `dumbbellGraph G x₀` for each `b : Bool`. -/
lemma isBridge_dumbbell_attach (G : SimpleGraph V) (x₀ : V) (b : Bool) :
    (dumbbellGraph G x₀).IsBridge s(.inl b, .inr (b, x₀)) := by
  rw [isBridge_iff]
  rintro ⟨w⟩
  let isCopyB : DumbbellVert V → Bool
    | .inl _ => false
    | .inr (b', _) => b' == b
  have walk_trap : ∀ {u v : DumbbellVert V},
      ((dumbbellGraph G x₀).deleteEdges {s(.inl b, .inr (b, x₀))}).Walk u v →
      isCopyB u = true → isCopyB v = true := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons x y _ hxy rest ih =>
      rcases deleteEdges_adj.mp hxy with ⟨hadj, hne⟩
      have hy : isCopyB y = true := by
        rcases x with (b₁ | ⟨b₁, u₁⟩) <;> rcases y with (b₂ | ⟨b₂, v₁⟩)
        · nomatch hu
        · nomatch hu
        · exfalso
          dsimp [isCopyB] at hu
          have hb₁ : b₁ = b := of_decide_eq_true hu
          rcases hadj with ⟨hb₁₂, hu₁_eq⟩
          apply hne
          rw [Set.mem_singleton_iff, ← hb₁, hb₁₂, hu₁_eq, ← hb₁₂, Sym2.eq_swap]
        · dsimp [isCopyB] at hu ⊢
          rw [← hadj.1]; exact hu
      exact ih hy
  have hstart : isCopyB (.inr (b, x₀)) = true := by simp [isCopyB]
  have hend : isCopyB (.inl b) = true := walk_trap w.reverse hstart
  nomatch hend

/-- Predicate selecting copy `b₀` of `V` inside `DumbbellVert V` without existential witnesses. -/
def isInCopy (b₀ : Bool) : DumbbellVert V → Prop
  | .inl _ => False
  | .inr (b, _) => b = b₀

/-- `dumbbellGraph G x₀` contains no power-of-two cycles if `G` contains none. -/
lemma not_hasPow2Cycle_dumbbell (G : SimpleGraph V) (x₀ : V) (hNo : ¬ HasPow2Cycle G) :
    ¬ HasPow2Cycle (dumbbellGraph G x₀) := by
  rintro ⟨k, u₀, c, hk, hc, hlen⟩
  have hno_pq : s((.inl false : DumbbellVert V), .inl true) ∉ c.edges :=
    (isBridge_dumbbell_pq G x₀).notMem_edges_of_isCycle hc
  have hno_att : ∀ b : Bool, s((.inl b : DumbbellVert V), .inr (b, x₀)) ∉ c.edges :=
    fun b ↦ (isBridge_dumbbell_attach G x₀ b).notMem_edges_of_isCycle hc
  have hwalk_copy : ∀ {x y : DumbbellVert V} (w : (dumbbellGraph G x₀).Walk x y),
      s((.inl false : DumbbellVert V), .inl true) ∉ w.edges →
      (∀ b : Bool, s((.inl b : DumbbellVert V), .inr (b, x₀)) ∉ w.edges) →
      ¬ w.Nil →
      ∃ b₀ : Bool, ∀ z ∈ w.support, isInCopy b₀ z := by
    intro x y w h1 h2 hnnil
    match x, y, w with
    | _, _, .nil => exfalso; exact hnnil Walk.Nil.nil
    | x₁, _, @Walk.cons _ _ _ x₂ _ hadj rest =>
      have hx₁₂ : ∃ b₀ : Bool, isInCopy b₀ x₁ ∧ isInCopy b₀ x₂ := by
        rcases x₁ with (b₁ | ⟨b₁, v₁⟩) <;> rcases x₂ with (b₂ | ⟨b₂, v₂⟩)
        · exfalso
          rcases b₁ <;> rcases b₂
          · exact hadj rfl
          · exact h1 List.mem_cons_self
          · apply h1
            rw [Walk.edges_cons, List.mem_cons]
            exact Or.inl Sym2.eq_swap
          · exact hadj rfl
        · exfalso
          have hadj' : b₁ = b₂ ∧ v₂ = x₀ := hadj
          rcases hadj' with ⟨hbEq, hvEq⟩
          apply h2 b₁
          rw [Walk.edges_cons, List.mem_cons]
          left
          rw [hbEq, hvEq]
        · exfalso
          have hadj' : b₁ = b₂ ∧ v₁ = x₀ := hadj
          rcases hadj' with ⟨hbEq, hvEq⟩
          apply h2 b₂
          rw [Walk.edges_cons, List.mem_cons]
          left
          rw [hbEq, hvEq, Sym2.eq_swap]
        · exact ⟨b₁, rfl, hadj.1.symm⟩
      rcases hx₁₂ with ⟨b₀, hx₁_in, hx₂_in⟩
      refine ⟨b₀, ?_⟩
      suffices hrest : ∀ {a b : DumbbellVert V} (q : (dumbbellGraph G x₀).Walk a b),
          (∀ b' : Bool, s((.inl b' : DumbbellVert V), .inr (b', x₀)) ∉ q.edges) →
          isInCopy b₀ a →
          ∀ z ∈ q.support, isInCopy b₀ z by
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz_r
        · exact hx₁_in
        · exact hrest rest (fun b' hb' ↦ h2 b' (List.mem_cons_of_mem _ hb')) hx₂_in z hz_r
      intro a b q hq ha z hz
      induction q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        rw [hz]; exact ha
      | @cons a₁ a₂ _ hadj_q q_rest ih_q =>
        rcases a₁ with (b₁ | ⟨b₁, va⟩)
        · exfalso; exact ha
        · dsimp [isInCopy] at ha
          have ha₂ : isInCopy b₀ a₂ := by
            rcases a₂ with (b₂ | ⟨b₂, vb⟩)
            · exfalso
              have hadj_q' : b₁ = b₂ ∧ va = x₀ := hadj_q
              rcases hadj_q' with ⟨hbEq, hvEq⟩
              apply hq b₂
              rw [Walk.edges_cons, List.mem_cons]
              left
              rw [hbEq, hvEq, Sym2.eq_swap]
            · dsimp [isInCopy]
              exact hadj_q.1.symm.trans ha
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz_q
          · exact ha
          · exact ih_q (fun b' hb' ↦ hq b' (List.mem_cons_of_mem _ hb')) ha₂ hz_q
  rcases hwalk_copy c hno_pq hno_att hc.not_nil with ⟨b₀, hb₀⟩
  let S_b : Set (DumbbellVert V) := {z | isInCopy b₀ z}
  let c_ind := c.induce S_b hb₀
  have hc_ind : c_ind.IsCycle := (Walk.isCycle_induce).mpr hc
  let projG : (dumbbellGraph G x₀).induce S_b →g G :=
    { toFun := fun z ↦
        match z.1, z.2 with
        | .inr (_, v), _ => v
        | .inl _, h => False.elim h
      map_rel' := by
        rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hrel
        rcases z₁ with (_ | ⟨b₁, v₁⟩)
        · exfalso; exact hz₁
        · rcases z₂ with (_ | ⟨b₂, v₂⟩)
          · exfalso; exact hz₂
          · exact hrel.2 }
  have hinj : Injective projG := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hEq
    rcases z₁ with (_ | ⟨b₁, v₁⟩)
    · exfalso; exact hz₁
    · rcases z₂ with (_ | ⟨b₂, v₂⟩)
      · exfalso; exact hz₂
      · dsimp [projG] at hEq
        dsimp [S_b, isInCopy] at hz₁ hz₂
        subst hEq
        have hb : b₁ = b₂ := hz₁.trans hz₂.symm
        subst hb; rfl
  exact hNo ⟨k, projG ⟨u₀, hb₀ u₀ c.start_mem_support⟩, c_ind.map projG, hk, hc_ind.map hinj,
    by simpa [c_ind] using hlen⟩

lemma degree_dumbbell_inl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V) (b : Bool) :
    (dumbbellGraph G x₀).degree (.inl b) = 2 := by
  have hEq : (dumbbellGraph G x₀).neighborFinset (.inl b) = {.inl (!b), .inr (b, x₀)} := by
    ext w
    rw [mem_neighborFinset]
    rcases w with (b₂ | ⟨b₂, v⟩)
    · rcases b <;> rcases b₂ <;> simp [dumbbellGraph, dumbbellAdj]
    · simp [dumbbellGraph, dumbbellAdj, eq_comm]
  rw [← card_neighborFinset_eq_degree, hEq, Finset.card_pair (by simp)]

lemma three_le_degree_dumbbell_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hDeg : G.minDegree ≥ 3) (x₀ : V) (b : Bool) (v : V) :
    3 ≤ (dumbbellGraph G x₀).degree (.inr (b, v)) := by
  let emb : V ↪ DumbbellVert V :=
    ⟨fun w ↦ .inr (b, w), fun w₁ w₂ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hsub : (G.neighborFinset v).map emb ⊆
      (dumbbellGraph G x₀).neighborFinset (.inr (b, v)) := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨y, hy, rfl⟩
    rw [mem_neighborFinset]
    exact ⟨rfl, (G.mem_neighborFinset v y).mp hy⟩
  have hcard : #(G.neighborFinset v) ≤ (dumbbellGraph G x₀).degree (.inr (b, v)) := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb]
    exact Finset.card_le_card hsub
  have hdv : 3 ≤ #(G.neighborFinset v) := by
    rw [card_neighborFinset_eq_degree]
    exact hDeg.trans (G.minDegree_le_degree v)
  omega

/-- Reverse implication: Garcia's generalized non-strict two-attachment conjecture implies
`Erdős #64`. -/
lemma erdos_64_of_garcia_general_nonstrict :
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
        2 * P_min.length ≤ P_max.length) →
    ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  intro hGarcia V G _ _ hDeg
  classical
  by_contra hNo
  obtain ⟨x₀⟩ := nonempty_of_minDegree_ge_three hDeg
  let H := dumbbellGraph G x₀
  let p : DumbbellVert V := .inl false
  let q : DumbbellVert V := .inl true
  have hpq_adj : H.Adj p q := Bool.false_ne_true
  have hpq_ne : p ≠ q := H.ne_of_adj hpq_adj
  have hdp : H.degree p = 2 := degree_dumbbell_inl G x₀ false
  have hdq : H.degree q = 2 := degree_dumbbell_inl G x₀ true
  have hdint : ∀ z : DumbbellVert V, z ≠ p → z ≠ q → H.degree z ≥ 3 := by
    rintro (b | ⟨b, v⟩) hzp hzq
    · rcases b
      · exfalso; exact hzp rfl
      · exfalso; exact hzq rfl
    · exact three_le_degree_dumbbell_inr G hDeg x₀ b v
  rcases hGarcia (DumbbellVert V) H p q hpq_ne hdp hdq hdint hpq_adj.reachable
      (not_hasPow2Cycle_dumbbell G x₀ hNo) with
    ⟨P_min, P_max, hP_min, hP_max, _, h2le⟩
  have hbr := isBridge_dumbbell_pq G x₀
  rw [isBridge_iff] at hbr
  have hlen_min : P_min.length = 1 :=
    hP_min.length_eq_one_of_mem_edges (P_min.mem_edges_of_not_reachable_deleteEdges hbr)
  have hlen_max : P_max.length = 1 :=
    hP_max.length_eq_one_of_mem_edges (P_max.mem_edges_of_not_reachable_deleteEdges hbr)
  omega

end DumbbellGadget

/-- Complete proof of Theorem 5 (`iff_garcia_general_two_attachment`). -/
theorem iff_garcia_general_two_attachment_proof :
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
  refine ⟨fun hE W H _ _ p q hpq hdp hdq hdint hR hNo ↦ ?_,
    erdos_64_of_garcia_general_nonstrict⟩
  rcases garcia_general_strict_of_erdos_64 hE W H p q hpq hdp hdq hdint hR hNo with
    ⟨P_min, P_max, h1, h2, h3, hstrict⟩
  exact ⟨P_min, P_max, h1, h2, h3, by omega⟩

/-- Complete proof of Theorem 6 (`iff_garcia_general_two_attachment_strict`). -/
theorem iff_garcia_general_two_attachment_strict_proof :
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
  refine ⟨garcia_general_strict_of_erdos_64, fun hStrict ↦ ?_⟩
  apply erdos_64_of_garcia_general_nonstrict
  intro W H _ _ p q hpq hdp hdq hdint hR hNo
  rcases hStrict W H p q hpq hdp hdq hdint hR hNo with ⟨P_min, P_max, h1, h2, h3, hst⟩
  exact ⟨P_min, P_max, h1, h2, h3, by omega⟩

end Erdos64Structural
