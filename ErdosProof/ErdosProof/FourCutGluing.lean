/-
  Formal verification of the Generalized Edge-Cut Gluing Theorem for Strong Edge-Colorings
  and its 19-color specialization for Δ ≤ 4.

  Main results:
  1. `hall_gluing_perm`: For all d, t, M ∈ ℕ with d * (t + 1) ≤ M, any t pairs of ≤ d-element
     subsets A_i, B_i ⊆ Fin M admit a permutation π : Equiv.Perm (Fin M) such that
     π(B_i) ∩ A_i = ∅ for all i : Fin t.
  2. `hall_gluing_perm_sharp` and `sharpness_k18`: Exact combinatorial sharpness at
     M = d * (t + 1) - 1 for all d ≥ 1, t ≥ 1 (in particular k = 18, t = 4, d = 3).
  3. `gluing_strong_coloring_general` and `gluing_strong_coloring_Delta`:
     For any finite loopless multigraph G with Δ(G) ≤ Δ and any vertex cut S with
     t = |E(S, Sᶜ)| ≤ Δ and k ≥ (Δ - 1) * (t + 1) + t (in particular k ≥ Δ² + Δ - 1 for Δ ≥ 1),
     if the contractions G / Sᶜ and G / S admit strong k-edge-colorings, then so does G.
  4. `gluing_strong_coloring_19`: Specialization to Δ = 4, t ≤ 4, k ≥ 19.
  5. `contractCompl_maxDegreeLe`, `contractCompl_size_lt`, and
     `minimal_counterexample_no_nontrivial_4cut_19`:
     Strict descent of |V| + |E| for nontrivial cuts (|S| ≥ 2, |Sᶜ| ≥ 2) and absence of
     nontrivial ≤ 4-edge-cuts in any minimal counterexample for Δ ≤ 4, k ≥ 19.
-/

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

open Finset BigOperators

namespace ErdosProof

/-! ### Part 1: Generalized Combinatorial Hall-Matching Gluing Lemma & Sharpness -/

/-- Pure arithmetic contradiction for Hall violation at arbitrary `d, t, M` with `d * (t + 1) ≤ M`. -/
lemma hall_arith_contradiction_general {d t M s r : ℕ}
    (hd : 1 ≤ d)
    (hM : d * (t + 1) ≤ M)
    (hr_pos : 1 ≤ r)
    (hsum : M + 1 ≤ s + r)
    (hr_le : r ≤ d * t)
    (hB : s * ((r + d - 1) / d) ≤ d * t) : False := by
  set q := (r + d - 1) / d
  have hq_pos : 1 ≤ q := by
    change 1 ≤ (r + d - 1) / d
    exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
  have hq_le_t : q ≤ t := by
    change (r + d - 1) / d ≤ t
    have hmul : d * (t + 1) = d * t + d := by ring
    have hlt : r + d - 1 < d * (t + 1) := by omega
    have hdiv_lt : (r + d - 1) / d < t + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by linarith)
    omega
  have hr_le_dq : r ≤ d * q := by
    have hmod : (r + d - 1) % d < d := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod (r + d - 1) d
    change d * q + (r + d - 1) % d = r + d - 1 at hdiv
    omega
  -- Key convex-endpoint inequality: (q - 1) * (t - q) ≥ 0, i.e., t + q² ≤ q * (t + 1).
  have hconv : t + q * q ≤ q * (t + 1) := by
    have h1 : (q - 1) * (t - q) ≥ 0 := Nat.zero_le _
    zify [hq_pos, hq_le_t] at h1 ⊢
    nlinarith
  have hqsr : q * (s + r) ≤ q * (d * (t + 1)) := by
    calc q * (s + r)
        = s * q + q * r := by ring
      _ ≤ d * t + q * (d * q) := by
          have hqr : q * r ≤ q * (d * q) := Nat.mul_le_mul_left q hr_le_dq
          omega
      _ = d * (t + q * q) := by ring
      _ ≤ d * (q * (t + 1)) := Nat.mul_le_mul_left d hconv
      _ = q * (d * (t + 1)) := by ring
  have hsr_le : s + r ≤ d * (t + 1) := Nat.le_of_mul_le_mul_left hqsr (by omega)
  omega

/--
Generalized combinatorial Hall-matching gluing lemma:
Given `t` pairs of subsets `A i, B i ⊆ Fin M` each of cardinality `≤ d`, if `d * (t + 1) ≤ M`,
there exists a permutation `π : Equiv.Perm (Fin M)` such that `π b ∉ A i` for all `i` and `b ∈ B i`.
-/
theorem hall_gluing_perm {d t M : ℕ}
    (hM : d * (t + 1) ≤ M)
    (A B : Fin t → Finset (Fin M))
    (hA_card : ∀ i, (A i).card ≤ d)
    (hB_card : ∀ i, (B i).card ≤ d) :
    ∃ π : Equiv.Perm (Fin M), ∀ i : Fin t, ∀ b ∈ B i, π b ∉ A i := by
  by_cases hd0 : d = 0
  · refine ⟨Equiv.refl _, ?_⟩
    intro i b hb
    have hBi : (B i).card = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hB_card i)
    exact absurd hb (by simp [Finset.card_eq_zero.mp hBi])
  by_cases ht0 : t = 0
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    exact Fin.elim0 (ht0 ▸ i)
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let allowed : Fin M → Finset (Fin M) :=
    fun b => Finset.univ.filter (fun a => ∀ i : Fin t, ¬(b ∈ B i ∧ a ∈ A i))
  have hHall : ∀ S : Finset (Fin M), S.card ≤ (S.biUnion allowed).card := by
    intro S
    by_contra hlt
    push Not at hlt
    set T : Finset (Fin M) := Finset.univ \ (S.biUnion allowed)
    have hST_sum : M + 1 ≤ S.card + T.card := by
      have hTcard : T.card = M - (S.biUnion allowed).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hU_le : (S.biUnion allowed).card ≤ M := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (S.biUnion allowed)
      omega
    have hS_pos : 1 ≤ S.card := by
      by_contra h0
      have : S.card = 0 := by omega
      omega
    have hT_pos : 1 ≤ T.card := by
      have hS_le_M : S.card ≤ M := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      omega
    let μB : Fin M → ℕ := fun b => (Finset.univ.filter (fun i : Fin t => b ∈ B i)).card
    have hsumB : ∑ b ∈ S, μB b ≤ d * t := by
      calc ∑ b ∈ S, μB b
          ≤ ∑ b : Fin M, μB b := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ∑ i : Fin t, (B i).card := by
            simp only [μB, Finset.card_filter]
            rw [Finset.sum_comm]
            congr 1; ext i
            simp
        _ ≤ ∑ _i : Fin t, d := Finset.sum_le_sum (fun i _ => hB_card i)
        _ = d * t := by simp [mul_comm]
    have hT_le_dμB : ∀ b ∈ S, T.card ≤ d * μB b := by
      intro b hb
      have hsub : T ⊆ (Finset.univ.filter (fun i : Fin t => b ∈ B i)).biUnion A := by
        intro a ha
        have ha_not : a ∉ S.biUnion allowed := (Finset.mem_sdiff.mp ha).2
        have ha_not_b : a ∉ allowed b := fun h => ha_not (Finset.mem_biUnion.mpr ⟨b, hb, h⟩)
        simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at ha_not_b
        obtain ⟨i, hbi, hai⟩ := ha_not_b
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩, hai⟩
      calc T.card
          ≤ ((Finset.univ.filter (fun i : Fin t => b ∈ B i)).biUnion A).card := Finset.card_le_card hsub
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t => b ∈ B i), (A i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin t => b ∈ B i), d :=
            Finset.sum_le_sum (fun i _ => hA_card i)
        _ = d * μB b := by simp [μB, mul_comm]
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hμB_le : μB b0 ≤ t := by
      simpa [μB, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun i => b0 ∈ B i)
    have hT_le_dt : T.card ≤ d * t := le_trans (hT_le_dμB b0 hb0) (Nat.mul_le_mul_left d hμB_le)
    have hB_prod : S.card * ((T.card + d - 1) / d) ≤ d * t := by
      have h1 : ∀ b ∈ S, (T.card + d - 1) / d ≤ μB b := by
        intro b hb
        have hTd := hT_le_dμB b hb
        have hmul : d * (μB b + 1) = d * μB b + d := by ring
        have hlt' : T.card + d - 1 < d * (μB b + 1) := by omega
        have hdiv : (T.card + d - 1) / d < μB b + 1 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by linarith)
        omega
      calc S.card * ((T.card + d - 1) / d)
          = ∑ _b ∈ S, ((T.card + d - 1) / d) := by simp
        _ ≤ ∑ b ∈ S, μB b := Finset.sum_le_sum h1
        _ ≤ d * t := hsumB
    exact hall_arith_contradiction_general hd hM hT_pos hST_sum hT_le_dt hB_prod
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hHall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
  intro i b hb hfa
  have hmem := hf_mem b
  simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem i ⟨hb, hfa⟩

/-- Generalized sharpness of `hall_gluing_perm`: at `M = d * (t + 1) - 1` (for `d ≥ 1, t ≥ 1`),
    pairwise disjoint `d`-sets `A_0..A_{t-1}` and constant `B_i = {0, ..., d - 1}` admit no
    avoiding permutation `π : Equiv.Perm (Fin M)`. -/
theorem hall_gluing_perm_sharp {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    let M := d * (t + 1) - 1
    ∃ (A B : Fin t → Finset (Fin M)),
      (∀ i, (A i).card = d) ∧ (∀ i, (B i).card = d) ∧
      ¬ ∃ π : Equiv.Perm (Fin M), ∀ i : Fin t, ∀ b ∈ B i, π b ∉ A i := by
  intro M
  have hM_eq : M = d * t + d - 1 := by simp [M]; ring_nf
  have hdt_le_M : d * t ≤ M := by
    have : 1 ≤ d := hd
    have : d * t + d - 1 ≥ d * t := by omega
    omega
  have hd_le_M : d ≤ M := by
    have h1 : d * 1 ≤ d * t := Nat.mul_le_mul_left d ht
    omega
  let A : Fin t → Finset (Fin M) := fun i =>
    Finset.univ.filter (fun x : Fin M => d * i.val ≤ x.val ∧ x.val < d * (i.val + 1))
  let B : Fin t → Finset (Fin M) := fun _ =>
    Finset.univ.filter (fun x : Fin M => x.val < d)
  have hA_card : ∀ i : Fin t, (A i).card = d := by
    intro i
    have hbound : d * (i.val + 1) ≤ M := by
      have hi : i.val + 1 ≤ t := i.isLt
      have h1 : d * (i.val + 1) ≤ d * t := Nat.mul_le_mul_left d hi
      omega
    have heq : A i = (Finset.range d).attach.image
        (fun j => ⟨d * i.val + j.val, by
          have hj : j.val < d := Finset.mem_range.mp j.property
          have : d * i.val + j.val < d * (i.val + 1) := by nlinarith
          omega⟩) := by
      ext x
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro ⟨hlo, hhi⟩
        have hmul : d * (i.val + 1) = d * i.val + d := by ring
        refine ⟨x.val - d * i.val, Finset.mem_range.mpr (by omega), ?_⟩
        exact Fin.ext (by dsimp; omega)
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < d := Finset.mem_range.mp hj
        have hmul : d * (i.val + 1) = d * i.val + d := by ring
        exact ⟨by dsimp; omega, by dsimp; omega⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      apply Subtype.ext
      have := congrArg Fin.val hxy
      dsimp at this
      omega
  have hB_card : ∀ i : Fin t, (B i).card = d := by
    intro i
    have heq : B i = (Finset.range d).attach.image
        (fun j => ⟨j.val, by
          have hj : j.val < d := Finset.mem_range.mp j.property
          omega⟩) := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hx
        exact ⟨x.val, Finset.mem_range.mpr hx, Fin.ext rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact Finset.mem_range.mp hj
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      apply Subtype.ext
      exact congrArg Fin.val hxy
  refine ⟨A, B, hA_card, hB_card, ?_⟩
  rintro ⟨π, hπ⟩
  let i0 : Fin t := ⟨0, by omega⟩
  let R : Finset (Fin M) := Finset.univ.filter (fun x : Fin M => d * t ≤ x.val)
  have hsub : (B i0).image π ⊆ R := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    push Not at hlt
    have hi_lt : (π b).val / d < t :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by linarith)
    let i : Fin t := ⟨(π b).val / d, hi_lt⟩
    have hb' : b ∈ B i := hb
    have hmemA : π b ∈ A i := by
      simp only [A, i, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiv := Nat.div_add_mod (π b).val d
      have hmod := Nat.mod_lt (π b).val (by omega : 0 < d)
      constructor
      · omega
      · nlinarith
    exact hπ i b hb' hmemA
  have hR_card : R.card ≤ d - 1 := by
    have hsubR : R ⊆ (Finset.range (d - 1)).attach.image
        (fun j => ⟨d * t + j.val, by
          have hj : j.val < d - 1 := Finset.mem_range.mp j.property
          omega⟩) := by
      intro x hx
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      have hltM : x.val < M := x.isLt
      refine ⟨x.val - d * t, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
    calc R.card
        ≤ ((Finset.range (d - 1)).attach.image _).card := Finset.card_le_card hsubR
      _ ≤ (Finset.range (d - 1)).attach.card := Finset.card_image_le
      _ = d - 1 := by simp
  have himg_card : ((B i0).image π).card = d := by
    rw [Finset.card_image_of_injective _ π.injective, hB_card i0]
  have hle : ((B i0).image π).card ≤ d - 1 := le_trans (Finset.card_le_card hsub) hR_card
  omega

/-- Specialization of combinatorial sharpness to Δ = 4 (d = 3), t = 4, k = 18 (M = 14). -/
theorem sharpness_k18 :
    ∃ (A B : Fin 4 → Finset (Fin 14)),
      (∀ i, (A i).card = 3) ∧ (∀ i, (B i).card = 3) ∧
      ¬ ∃ π : Equiv.Perm (Fin 14), ∀ i : Fin 4, ∀ b ∈ B i, π b ∉ A i :=
  hall_gluing_perm_sharp (d := 3) (t := 4) (by omega) (by omega)

/-! ### Part 2: Finite Loopless Multigraphs, Strong Edge-Colorings, and Cut Contractions -/

/-- A loopless multigraph with vertex type `V`, edge type `E`, and endpoint map `ends`. -/
structure LooplessMultigraph (V E : Type*) where
  ends : E → V × V
  loopless : ∀ e, (ends e).1 ≠ (ends e).2

namespace LooplessMultigraph

variable {V E : Type*}

/-- Vertex `v` is incident to edge `e`. -/
def Incident (G : LooplessMultigraph V E) (v : V) (e : E) : Prop :=
  v = (G.ends e).1 ∨ v = (G.ends e).2

instance [DecidableEq V] (G : LooplessMultigraph V E) (v : V) (e : E) :
    Decidable (G.Incident v e) := by
  unfold Incident; infer_instance

/-- Vertices `u` and `v` are joined by an edge in `G`. -/
def Adj (G : LooplessMultigraph V E) (u v : V) : Prop :=
  ∃ e : E, (G.ends e = (u, v) ∨ G.ends e = (v, u))

lemma adj_symm (G : LooplessMultigraph V E) {u v : V} (h : G.Adj u v) : G.Adj v u := by
  obtain ⟨e, he | he⟩ := h
  · exact ⟨e, Or.inr he⟩
  · exact ⟨e, Or.inl he⟩

lemma adj_iff_exists_incident_ne (G : LooplessMultigraph V E) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ ∃ e : E, G.Incident u e ∧ G.Incident v e := by
  constructor
  · rintro ⟨e, he | he⟩
    · refine ⟨?_, e, ?_, ?_⟩
      · have hne := G.loopless e; rw [he] at hne; exact hne
      · simp [Incident, he]
      · simp [Incident, he]
    · refine ⟨?_, e, ?_, ?_⟩
      · have hne := G.loopless e; rw [he] at hne; exact hne.symm
      · simp [Incident, he]
      · simp [Incident, he]
  · rintro ⟨hne, e, hu, hv⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (hu.trans hv.symm) hne
    · exact ⟨e, Or.inl (Prod.ext hu.symm hv.symm)⟩
    · exact ⟨e, Or.inr (Prod.ext hv.symm hu.symm)⟩
    · exact absurd (hu.trans hv.symm) hne

/-- Two edges `e₁, e₂` conflict in `G` (distance ≤ 2 in `L(G)`): they share an endpoint,
    or some endpoint of `e₁` is adjacent to some endpoint of `e₂`. -/
def Conflict (G : LooplessMultigraph V E) (e₁ e₂ : E) : Prop :=
  ∃ u v : V, G.Incident u e₁ ∧ G.Incident v e₂ ∧ (u = v ∨ G.Adj u v)

lemma conflict_symm (G : LooplessMultigraph V E) {e₁ e₂ : E} (h : G.Conflict e₁ e₂) :
    G.Conflict e₂ e₁ := by
  obtain ⟨u, v, hu, hv, rfl | hadj⟩ := h
  · exact ⟨u, u, hv, hu, Or.inl rfl⟩
  · exact ⟨v, u, hv, hu, Or.inr (G.adj_symm hadj)⟩

/-- A strong `k`-edge-coloring of `G`. -/
def IsStrongColoring (G : LooplessMultigraph V E) {k : ℕ} (φ : E → Fin k) : Prop :=
  ∀ e₁ e₂ : E, e₁ ≠ e₂ → G.Conflict e₁ e₂ → φ e₁ ≠ φ e₂

/-- `G` admits a strong `k`-edge-coloring. -/
def HasStrongColoring (G : LooplessMultigraph V E) (k : ℕ) : Prop :=
  ∃ φ : E → Fin k, G.IsStrongColoring φ

/-- Composing a strong coloring with a permutation of colors preserves validity. -/
lemma isStrongColoring_comp_perm (G : LooplessMultigraph V E) {k : ℕ} {φ : E → Fin k}
    (hφ : G.IsStrongColoring φ) (σ : Equiv.Perm (Fin k)) :
    G.IsStrongColoring (σ ∘ φ) := by
  intro e₁ e₂ hne hconf heq
  exact hφ e₁ e₂ hne hconf (σ.injective heq)

/-- Degree of vertex `v` in a finite loopless multigraph `G`. -/
def degree [Fintype E] [DecidableEq V] (G : LooplessMultigraph V E) (v : V) : ℕ :=
  (Finset.univ.filter (fun e : E => G.Incident v e)).card

/-- Maximum degree at most `Δ`. -/
def MaxDegreeLe [Fintype E] [DecidableEq V] (G : LooplessMultigraph V E) (Δ : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ Δ

section EdgeCut

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Predicate that edge `e` crosses the cut `(S, Sᶜ)`. -/
def IsCutEdge (G : LooplessMultigraph V E) (S : Finset V) (e : E) : Prop :=
  ((G.ends e).1 ∈ S ∧ (G.ends e).2 ∉ S) ∨ ((G.ends e).1 ∉ S ∧ (G.ends e).2 ∈ S)

instance (G : LooplessMultigraph V E) (S : Finset V) (e : E) : Decidable (G.IsCutEdge S e) := by
  unfold IsCutEdge; infer_instance

/-- The set of cut edges `E(S, Sᶜ)`. -/
def edgeCut (G : LooplessMultigraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.IsCutEdge S e)

omit [Fintype E] [DecidableEq E] in
lemma isCutEdge_compl (G : LooplessMultigraph V E) (S : Finset V) (e : E) :
    G.IsCutEdge Sᶜ e ↔ G.IsCutEdge S e := by
  simp [IsCutEdge, Finset.mem_compl, or_comm]

omit [DecidableEq E] in
lemma edgeCut_compl (G : LooplessMultigraph V E) (S : Finset V) :
    G.edgeCut Sᶜ = G.edgeCut S := by
  ext e
  simp [edgeCut, isCutEdge_compl]

/-- Predicate that edge `e` has at least one endpoint in `S` (survives contracting `Sᶜ`). -/
def TouchesSet (G : LooplessMultigraph V E) (S : Finset V) (e : E) : Prop :=
  (G.ends e).1 ∈ S ∨ (G.ends e).2 ∈ S

instance (G : LooplessMultigraph V E) (S : Finset V) (e : E) : Decidable (G.TouchesSet S e) := by
  unfold TouchesSet; infer_instance

/-- Vertex type of the contraction `G / Sᶜ`: `some ⟨v, hv⟩` for `v ∈ S`, and `none` for `Sᶜ`. -/
abbrev ContractVertex (S : Finset V) := Option { v : V // v ∈ S }

/-- Edge type of the contraction `G / Sᶜ`: all edges not wholly inside `Sᶜ` (loops deleted,
    parallel edges preserved). -/
abbrev ContractEdge (G : LooplessMultigraph V E) (S : Finset V) :=
  { e : E // G.TouchesSet S e }

/-- Map a vertex of `G` into `G / Sᶜ`. -/
def mapVertex (S : Finset V) (v : V) : ContractVertex S :=
  if h : v ∈ S then some ⟨v, h⟩ else none

/-- The contracted loopless multigraph `G / Sᶜ` (contracting `Sᶜ` to a single vertex `none`,
    deleting resulting loops, preserving parallel edges). -/
def contractCompl (G : LooplessMultigraph V E) (S : Finset V) :
    LooplessMultigraph (ContractVertex S) (ContractEdge G S) where
  ends e := (mapVertex S (G.ends e.val).1, mapVertex S (G.ends e.val).2)
  loopless e := by
    dsimp [mapVertex]
    have ht := e.property
    have hne := G.loopless e.val
    split_ifs with h1 h2 h2
    · intro h
      have := Option.some.inj h
      exact hne (congrArg Subtype.val this)
    · simp
    · simp
    · exfalso; rcases ht with h | h <;> contradiction

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Vertex incidence in `G / Sᶜ` for `v ∈ S` matches incidence in `G`. -/
lemma contractCompl_incident_some (G : LooplessMultigraph V E) (S : Finset V)
    (v : { x : V // x ∈ S }) (e : ContractEdge G S) :
    (G.contractCompl S).Incident (some v) e ↔ G.Incident v.val e.val := by
  simp only [Incident, contractCompl, mapVertex]
  constructor
  · rintro (h | h)
    · split_ifs at h with h1
      left; exact congrArg Subtype.val (Option.some.inj h)
    · split_ifs at h with h2
      right; exact congrArg Subtype.val (Option.some.inj h)
  · rintro (h | h)
    · left
      have h1 : (G.ends e.val).1 ∈ S := h ▸ v.property
      simp only [h1, ↓reduceDIte]
      exact congrArg some (Subtype.ext h)
    · right
      have h2 : (G.ends e.val).2 ∈ S := h ▸ v.property
      simp only [h2, ↓reduceDIte]
      exact congrArg some (Subtype.ext h)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Vertex incidence in `G / Sᶜ` for the contracted vertex `none` matches `IsCutEdge`. -/
lemma contractCompl_incident_none (G : LooplessMultigraph V E) (S : Finset V)
    (e : ContractEdge G S) :
    (G.contractCompl S).Incident none e ↔ G.IsCutEdge S e.val := by
  simp only [Incident, contractCompl, mapVertex, IsCutEdge]
  have ht := e.property
  constructor
  · rintro (h | h)
    · split_ifs at h with h1
      rcases ht with h' | h'
      · exact absurd h' h1
      · exact Or.inr ⟨h1, h'⟩
    · split_ifs at h with h2
      rcases ht with h' | h'
      · exact Or.inl ⟨h', h2⟩
      · exact absurd h' h2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; simp [h2]
    · left; simp [h1]

omit [Fintype V] in
/-- Degree of `G / Sᶜ` is bounded by `Δ` whenever `G` has `MaxDegreeLe Δ` and `|E(S, Sᶜ)| ≤ Δ`. -/
theorem contractCompl_maxDegreeLe (G : LooplessMultigraph V E) (S : Finset V) {Δ : ℕ}
    (hΔ : G.MaxDegreeLe Δ) (ht : (G.edgeCut S).card ≤ Δ) :
    (G.contractCompl S).MaxDegreeLe Δ := by
  intro x
  cases x with
  | none =>
    unfold degree
    have hcard : (Finset.univ.filter (fun e : ContractEdge G S =>
        (G.contractCompl S).Incident none e)).card ≤ (G.edgeCut S).card := by
      have hinj : Function.Injective (Subtype.val : ContractEdge G S → E) := Subtype.val_injective
      rw [← Finset.card_image_of_injective _ hinj]
      apply Finset.card_le_card
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have hinc : (G.contractCompl S).Incident none e' := (Finset.mem_filter.mp he').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.contractCompl_incident_none S e').mp hinc⟩
    exact le_trans hcard ht
  | some v =>
    unfold degree
    have hcard : (Finset.univ.filter (fun e : ContractEdge G S =>
        (G.contractCompl S).Incident (some v) e)).card ≤ G.degree v.val := by
      unfold degree
      have hinj : Function.Injective (Subtype.val : ContractEdge G S → E) := Subtype.val_injective
      rw [← Finset.card_image_of_injective _ hinj]
      apply Finset.card_le_card
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have hinc : (G.contractCompl S).Incident (some v) e' := (Finset.mem_filter.mp he').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.contractCompl_incident_some S v e').mp hinc⟩
    exact le_trans hcard (hΔ v.val)

omit [DecidableEq E] in
/-- Strict size descent `|V(G / Sᶜ)| + |E(G / Sᶜ)| < |V(G)| + |E(G)|` whenever `|Sᶜ| ≥ 2`. -/
theorem contractCompl_size_lt (G : LooplessMultigraph V E) (S : Finset V)
    (hSc : 2 ≤ Sᶜ.card) :
    Fintype.card (ContractVertex S) + Fintype.card (ContractEdge G S) <
      Fintype.card V + Fintype.card E := by
  have hV : Fintype.card (ContractVertex S) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]
    have hcompl : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    omega
  have hE : Fintype.card (ContractEdge G S) ≤ Fintype.card E := by
    simpa using Fintype.card_subtype_le (fun e : E => G.TouchesSet S e)
  omega

end EdgeCut

end LooplessMultigraph

/-! ### Part 3: Auxiliary Permutation Extension Lemma -/

/-- Any injective function `f : Fin t → Fin k` (with `t ≤ k`) can be aligned with the standard
    inclusion `i ↦ ⟨i.val, ...⟩` by composing with a permutation `σ : Equiv.Perm (Fin k)`. -/
lemma exists_perm_align {t k : ℕ} (htk : t ≤ k) (f : Fin t → Fin k) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin t, σ (f i) = ⟨i.val, by omega⟩ := by
  let S : Finset (Fin k) := Finset.univ.image f
  let T : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => x.val < t)
  have hScard : S.card = t := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hTcard : T.card = t := by
    have heq : T = (Finset.univ : Finset (Fin t)).image (fun i : Fin t => (⟨i.val, by omega⟩ : Fin k)) := by
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact Fin.ext (by simpa using congrArg Fin.val h)
  have hcompl_card : (Sᶜ : Finset (Fin k)).card = (Tᶜ : Finset (Fin k)).card := by
    have h1 := Finset.card_add_card_compl S
    have h2 := Finset.card_add_card_compl T
    omega
  have hFintype_eq : Fintype.card { x : Fin k // x ∈ Sᶜ } = Fintype.card { x : Fin k // x ∈ Tᶜ } := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcompl_card
  obtain ⟨e_rest⟩ := Fintype.card_eq.mp hFintype_eq
  -- Build a bijection on Fin k sending f i ↦ ⟨i, ...⟩ and Sᶜ ↦ Tᶜ via e_rest.
  let eS : Fin t ≃ { x : Fin k // x ∈ S } :=
    Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) ⟨
      fun a b h => hf (congrArg Subtype.val h),
      fun ⟨x, hx⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨i, rfl⟩⟩
  let eT : Fin t ≃ { x : Fin k // x ∈ T } :=
    Equiv.ofBijective (fun i => ⟨⟨i.val, by omega⟩, by simp [T]⟩) ⟨
      fun a b h => Fin.ext (congrArg (fun z => z.val.val) h),
      fun ⟨x, hx⟩ => by
        have hx' : x.val < t := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x.val, hx'⟩, Subtype.ext (Fin.ext rfl)⟩⟩
  let splitS : Fin k ≃ { x : Fin k // x ∈ S } ⊕ { x : Fin k // x ∈ Sᶜ } :=
    (Equiv.sumCompl (· ∈ S)).symm.trans (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight (fun x => by simp)))
  let splitT : Fin k ≃ { x : Fin k // x ∈ T } ⊕ { x : Fin k // x ∈ Tᶜ } :=
    (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight (fun x => by simp)))
  let σ : Equiv.Perm (Fin k) :=
    splitS.trans ((Equiv.sumCongr (eS.symm.trans eT) e_rest).trans splitT.symm)
  refine ⟨σ, ?_⟩
  intro i
  have hmem : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
  have h1 : splitS (f i) = Sum.inl ⟨f i, hmem⟩ := by
    simp [splitS, hmem]
  have h2 : eS.symm ⟨f i, hmem⟩ = i := eS.symm_apply_apply i
  change splitT.symm (Equiv.sumCongr (eS.symm.trans eT) e_rest (splitS (f i))) = ⟨i.val, by omega⟩
  rw [h1]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, h2]
  simp only [splitT, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inl]
  rfl

/-! ### Part 4: Generalized Edge-Cut Gluing Theorem & 19-Color Specialization -/

open LooplessMultigraph

/--
**Generalized Edge-Cut Gluing Theorem for Strong Edge-Colorings:**
Let `G` be any finite loopless multigraph with maximum degree `≤ Δ`, and let `S : Finset V`
be any vertex subset with cut size `t = |E(S, Sᶜ)|`.
If `k ≥ (Δ - 1) * (t + 1) + t` and both contractions `G / Sᶜ` and `G / S` admit strong
`k`-edge-colorings, then `G` admits a strong `k`-edge-coloring.
(Note: no assumption `t ≤ Δ` is needed for gluing itself; `t ≤ Δ` is only needed when
preserving `MaxDegreeLe Δ` on the contractions in `gluing_strong_coloring_Delta`.)
-/
theorem gluing_strong_coloring_general
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {Δ k : ℕ}
    (hΔ : G.MaxDegreeLe Δ)
    (hk : (Δ - 1) * ((G.edgeCut S).card + 1) + (G.edgeCut S).card ≤ k)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k := by
  set t := (G.edgeCut S).card
  have htk : t ≤ k := by omega
  obtain ⟨φ₁₀, hφ₁₀⟩ := h1
  obtain ⟨φ₂₀, hφ₂₀⟩ := h2
  -- Enumerate the cut edges by `Fin t`
  let eCut : Fin t ≃ { e : E // e ∈ G.edgeCut S } :=
    (Fintype.equivFinOfCardEq (by simp [t])).symm
  -- Embed each cut edge into `ContractEdge G S` and `ContractEdge G Sᶜ`
  have hcut_touches_S : ∀ i : Fin t, G.TouchesSet S (eCut i).val := by
    intro i
    have hmem : G.IsCutEdge S (eCut i).val := (Finset.mem_filter.mp (eCut i).property).2
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hcut_touches_Sc : ∀ i : Fin t, G.TouchesSet Sᶜ (eCut i).val := by
    intro i
    have hmem : G.IsCutEdge S (eCut i).val := (Finset.mem_filter.mp (eCut i).property).2
    rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr (Finset.mem_compl.mpr h2)
    · exact Or.inl (Finset.mem_compl.mpr h1)
  let c₁ : Fin t → ContractEdge G S := fun i => ⟨(eCut i).val, hcut_touches_S i⟩
  let c₂ : Fin t → ContractEdge G Sᶜ := fun i => ⟨(eCut i).val, hcut_touches_Sc i⟩
  -- All cut edges share `none` in `G / Sᶜ` (and in `G / S`), so `φ₁₀ ∘ c₁` and `φ₂₀ ∘ c₂` are injective!
  have hinj₁ : Function.Injective (φ₁₀ ∘ c₁) := by
    intro i j hij
    by_contra hne
    have hcne : c₁ i ≠ c₁ j := by
      intro h
      have hv : (eCut i).val = (eCut j).val := congrArg (Subtype.val : ContractEdge G S → E) h
      exact hne (eCut.injective (Subtype.ext hv))
    have hconf : (G.contractCompl S).Conflict (c₁ i) (c₁ j) := by
      refine ⟨none, none, ?_, ?_, Or.inl rfl⟩
      · exact (G.contractCompl_incident_none S (c₁ i)).mpr (Finset.mem_filter.mp (eCut i).property).2
      · exact (G.contractCompl_incident_none S (c₁ j)).mpr (Finset.mem_filter.mp (eCut j).property).2
    exact hφ₁₀ (c₁ i) (c₁ j) hcne hconf hij
  have hinj₂ : Function.Injective (φ₂₀ ∘ c₂) := by
    intro i j hij
    by_contra hne
    have hcne : c₂ i ≠ c₂ j := by
      intro h
      have hv : (eCut i).val = (eCut j).val := congrArg (Subtype.val : ContractEdge G Sᶜ → E) h
      exact hne (eCut.injective (Subtype.ext hv))
    have hconf : (G.contractCompl Sᶜ).Conflict (c₂ i) (c₂ j) := by
      refine ⟨none, none, ?_, ?_, Or.inl rfl⟩
      · exact (G.contractCompl_incident_none Sᶜ (c₂ i)).mpr
          ((G.isCutEdge_compl S _).mpr (Finset.mem_filter.mp (eCut i).property).2)
      · exact (G.contractCompl_incident_none Sᶜ (c₂ j)).mpr
          ((G.isCutEdge_compl S _).mpr (Finset.mem_filter.mp (eCut j).property).2)
    exact hφ₂₀ (c₂ i) (c₂ j) hcne hconf hij
  -- Align both colorings so cut edge `i` gets color `⟨i.val, ...⟩`
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_align htk (φ₁₀ ∘ c₁) hinj₁
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_align htk (φ₂₀ ∘ c₂) hinj₂
  let φ₁ : ContractEdge G S → Fin k := σ₁ ∘ φ₁₀
  let φ₂ : ContractEdge G Sᶜ → Fin k := σ₂ ∘ φ₂₀
  have hφ₁ : (G.contractCompl S).IsStrongColoring φ₁ :=
    (G.contractCompl S).isStrongColoring_comp_perm hφ₁₀ σ₁
  have hφ₂ : (G.contractCompl Sᶜ).IsStrongColoring φ₂ :=
    (G.contractCompl Sᶜ).isStrongColoring_comp_perm hφ₂₀ σ₂
  -- Extract the unique endpoint `a i ∈ S` and `b i ∈ Sᶜ` of each cut edge `eCut i`
  let a : Fin t → { v : V // v ∈ S } := fun i =>
    if h : (G.ends (eCut i).val).1 ∈ S then ⟨(G.ends (eCut i).val).1, h⟩
    else ⟨(G.ends (eCut i).val).2, by
      have hcut := (Finset.mem_filter.mp (eCut i).property).2
      rcases hcut with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h
      · exact h2⟩
  let b : Fin t → { v : V // v ∈ Sᶜ } := fun i =>
    if h : (G.ends (eCut i).val).1 ∈ Sᶜ then ⟨(G.ends (eCut i).val).1, h⟩
    else ⟨(G.ends (eCut i).val).2, by
      have hcut := (Finset.mem_filter.mp (eCut i).property).2
      rcases hcut with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Finset.mem_compl.mpr h2
      · exact absurd (Finset.mem_compl.mpr h1) h⟩
  have ha_inc : ∀ i : Fin t, G.Incident (a i).val (eCut i).val := by
    intro i; dsimp [a, Incident]; split_ifs <;> simp
  have hb_inc : ∀ i : Fin t, G.Incident (b i).val (eCut i).val := by
    intro i; dsimp [b, Incident]; split_ifs <;> simp
  have ha_eq : ∀ (i : Fin t) (u : V), u ∈ S → G.Incident u (eCut i).val → u = (a i).val := by
    intro i u hu hinc
    have hcut := (Finset.mem_filter.mp (eCut i).property).2
    dsimp [a]
    rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceDIte]
      rcases hinc with rfl | rfl
      · rfl
      · exact absurd hu h2
    · simp only [h1, ↓reduceDIte]
      rcases hinc with rfl | rfl
      · exact absurd hu h1
      · rfl
  have hb_eq : ∀ (i : Fin t) (v : V), v ∉ S → G.Incident v (eCut i).val → v = (b i).val := by
    intro i v hv hinc
    have hcut := (Finset.mem_filter.mp (eCut i).property).2
    dsimp [b]
    rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1c : (G.ends (eCut i).val).1 ∉ Sᶜ := by simp [h1]
      simp only [h1c, ↓reduceDIte]
      rcases hinc with rfl | rfl
      · exact absurd h1 hv
      · rfl
    · have h1c : (G.ends (eCut i).val).1 ∈ Sᶜ := Finset.mem_compl.mpr h1
      simp only [h1c, ↓reduceDIte]
      rcases hinc with rfl | rfl
      · rfl
      · exact absurd h2 hv
  -- Predicate for internal edges wholly in S (or wholly in Sᶜ)
  let InS (e : E) : Prop := (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S
  let InSc (e : E) : Prop := (G.ends e).1 ∉ S ∧ (G.ends e).2 ∉ S
  -- Every internal edge in S incident to a i has color ≥ t in φ₁
  have hval₁ : ∀ (i : Fin t) (e : ContractEdge G S),
      InS e.val → G.Incident (a i).val e.val → t ≤ (φ₁ e).val := by
    intro i e hinS hinc
    by_contra hlt
    push Not at hlt
    let r : Fin t := ⟨(φ₁ e).val, hlt⟩
    have hne : e ≠ c₁ r := by
      intro h
      have hcut : G.IsCutEdge S e.val := by
        rw [h]; exact (Finset.mem_filter.mp (eCut r).property).2
      rcases hcut with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hinS.2
      · exact h1 hinS.1
    have hconf : (G.contractCompl S).Conflict e (c₁ r) := by
      refine ⟨some (a i), none, (G.contractCompl_incident_some S (a i) e).mpr hinc,
        (G.contractCompl_incident_none S (c₁ r)).mpr (Finset.mem_filter.mp (eCut r).property).2,
        Or.inr ?_⟩
      rw [(G.contractCompl S).adj_iff_exists_incident_ne]
      refine ⟨by simp, c₁ i, (G.contractCompl_incident_some S (a i) (c₁ i)).mpr (ha_inc i),
        (G.contractCompl_incident_none S (c₁ i)).mpr (Finset.mem_filter.mp (eCut i).property).2⟩
    have hcol_ne := hφ₁ e (c₁ r) hne hconf
    have hcr : φ₁ (c₁ r) = ⟨r.val, by omega⟩ := hσ₁ r
    rw [hcr] at hcol_ne
    exact hcol_ne (Fin.ext rfl)
  -- Symmetrically, every internal edge in Sᶜ incident to b i has color ≥ t in φ₂
  have hval₂ : ∀ (i : Fin t) (e : ContractEdge G Sᶜ),
      InSc e.val → G.Incident (b i).val e.val → t ≤ (φ₂ e).val := by
    intro i e hinSc hinc
    by_contra hlt
    push Not at hlt
    let r : Fin t := ⟨(φ₂ e).val, hlt⟩
    have hne : e ≠ c₂ r := by
      intro h
      have hcut : G.IsCutEdge S e.val := by
        rw [h]; exact (Finset.mem_filter.mp (eCut r).property).2
      rcases hcut with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hinSc.1 h1
      · exact hinSc.2 h2
    have hconf : (G.contractCompl Sᶜ).Conflict e (c₂ r) := by
      refine ⟨some (b i), none, (G.contractCompl_incident_some Sᶜ (b i) e).mpr hinc,
        (G.contractCompl_incident_none Sᶜ (c₂ r)).mpr
          ((G.isCutEdge_compl S _).mpr (Finset.mem_filter.mp (eCut r).property).2),
        Or.inr ?_⟩
      rw [(G.contractCompl Sᶜ).adj_iff_exists_incident_ne]
      refine ⟨by simp, c₂ i, (G.contractCompl_incident_some Sᶜ (b i) (c₂ i)).mpr (hb_inc i),
        (G.contractCompl_incident_none Sᶜ (c₂ i)).mpr
          ((G.isCutEdge_compl S _).mpr (Finset.mem_filter.mp (eCut i).property).2)⟩
    have hcol_ne := hφ₂ e (c₂ r) hne hconf
    have hcr : φ₂ (c₂ r) = ⟨r.val, by omega⟩ := hσ₂ r
    rw [hcr] at hcol_ne
    exact hcol_ne (Fin.ext rfl)
  -- Build sets A_i, B_i ⊆ Fin (k - t) of sizes ≤ Δ - 1 directly from G.MaxDegreeLe Δ
  let incA : Fin t → Finset (ContractEdge G S) := fun i =>
    Finset.univ.filter (fun e => InS e.val ∧ G.Incident (a i).val e.val)
  let incB : Fin t → Finset (ContractEdge G Sᶜ) := fun i =>
    Finset.univ.filter (fun e => InSc e.val ∧ G.Incident (b i).val e.val)
  have hincA_card : ∀ i : Fin t, (incA i).card ≤ Δ - 1 := by
    intro i
    let Einc := Finset.univ.filter (fun e : E => G.Incident (a i).val e)
    have hdeg : Einc.card ≤ Δ := hΔ (a i).val
    have hcut_in : (eCut i).val ∈ Einc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_inc i⟩
    have hsub : (incA i).image Subtype.val ⊆ Einc.erase (eCut i).val := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have ⟨hinS, hinc⟩ := (Finset.mem_filter.mp he').2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩
      intro heq
      have hcut : G.IsCutEdge S e'.val := heq ▸ (Finset.mem_filter.mp (eCut i).property).2
      rcases hcut with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hinS.2
      · exact h1 hinS.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hcut_in] at hle
    omega
  have hincB_card : ∀ i : Fin t, (incB i).card ≤ Δ - 1 := by
    intro i
    let Einc := Finset.univ.filter (fun e : E => G.Incident (b i).val e)
    have hdeg : Einc.card ≤ Δ := hΔ (b i).val
    have hcut_in : (eCut i).val ∈ Einc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_inc i⟩
    have hsub : (incB i).image Subtype.val ⊆ Einc.erase (eCut i).val := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have ⟨hinSc, hinc⟩ := (Finset.mem_filter.mp he').2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩
      intro heq
      have hcut : G.IsCutEdge S e'.val := heq ▸ (Finset.mem_filter.mp (eCut i).property).2
      rcases hcut with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hinSc.1 h1
      · exact hinSc.2 h2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hcut_in] at hle
    omega
  let A : Fin t → Finset (Fin (k - t)) := fun i =>
    (incA i).attach.image (fun e =>
      ⟨(φ₁ e.val).val - t, by
        have hmem := (Finset.mem_filter.mp e.property).2
        have hge := hval₁ i e.val hmem.1 hmem.2
        have hlt := (φ₁ e.val).isLt
        omega⟩)
  let B : Fin t → Finset (Fin (k - t)) := fun i =>
    (incB i).attach.image (fun e =>
      ⟨(φ₂ e.val).val - t, by
        have hmem := (Finset.mem_filter.mp e.property).2
        have hge := hval₂ i e.val hmem.1 hmem.2
        have hlt := (φ₂ e.val).isLt
        omega⟩)
  have hA_card : ∀ i, (A i).card ≤ Δ - 1 := fun i => by
    calc (A i).card ≤ (incA i).attach.card := Finset.card_image_le
      _ = (incA i).card := Finset.card_attach
      _ ≤ Δ - 1 := hincA_card i
  have hB_card : ∀ i, (B i).card ≤ Δ - 1 := fun i => by
    calc (B i).card ≤ (incB i).attach.card := Finset.card_image_le
      _ = (incB i).card := Finset.card_attach
      _ ≤ Δ - 1 := hincB_card i
  have hM_cond : (Δ - 1) * (t + 1) ≤ k - t := by omega
  obtain ⟨π, hπ⟩ := hall_gluing_perm hM_cond A B hA_card hB_card
  -- Lift π to a bijection on Fin k fixing 0..t-1
  let lift : Fin k → Fin k := fun c =>
    if h : c.val < t then c else ⟨t + (π ⟨c.val - t, by omega⟩).val, by omega⟩
  have hlift_inj : Function.Injective lift := by
    intro x y hxy
    dsimp [lift] at hxy
    split_ifs at hxy with hx hy
    · exact hxy
    · exfalso; have := congrArg Fin.val hxy; dsimp at this; omega
    · exfalso; have := congrArg Fin.val hxy; dsimp at this; omega
    · have hv := congrArg Fin.val hxy
      dsimp at hv
      have hπeq : π ⟨x.val - t, by omega⟩ = π ⟨y.val - t, by omega⟩ := Fin.ext (by omega)
      have hsub := congrArg Fin.val (π.injective hπeq)
      dsimp at hsub
      exact Fin.ext (by omega)
  -- Assemble the glued coloring φ : E → Fin k
  let φ : E → Fin k := fun e =>
    if hS : G.TouchesSet S e then φ₁ ⟨e, hS⟩
    else lift (φ₂ ⟨e, by
      have h1 : (G.ends e).1 ∉ S := fun h => hS (Or.inl h)
      exact Or.inl (Finset.mem_compl.mpr h1)⟩)
  -- Note: on cut edges, `φ e = φ₁ ⟨e, _⟩ = lift (φ₂ ⟨e, _⟩) = ⟨i.val, ...⟩`!
  have hφ_cut_eq : ∀ (e : E) (hcut : G.IsCutEdge S e) (h1 : G.TouchesSet S e)
      (h2 : G.TouchesSet Sᶜ e),
      φ₁ ⟨e, h1⟩ = lift (φ₂ ⟨e, h2⟩) := by
    intro e hcut h1 h2
    let idx := eCut.symm ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩⟩
    have heq : (eCut idx).val = e := congrArg Subtype.val (eCut.apply_symm_apply _)
    have hc1 : (⟨e, h1⟩ : ContractEdge G S) = c₁ idx := Subtype.ext heq.symm
    have hc2 : (⟨e, h2⟩ : ContractEdge G Sᶜ) = c₂ idx := Subtype.ext heq.symm
    rw [hc1, hc2]
    change σ₁ ((φ₁₀ ∘ c₁) idx) = lift (σ₂ ((φ₂₀ ∘ c₂) idx))
    rw [hσ₁ idx, hσ₂ idx]
    simp [lift, idx.isLt]
  -- Helper: if e is wholly in Sᶜ (not touching S), then φ e = lift (φ₂ ⟨e, _⟩)
  -- Helper: conflicts in G reflect to G / Sᶜ, G / S, or cross-cut avoidance via π
  refine ⟨φ, ?_⟩
  intro e₁ e₂ hne ⟨u, v, hu, hv, huv⟩
  -- Split on whether e₁ and e₂ touch S or are wholly in Sᶜ
  by_cases ht1 : G.TouchesSet S e₁ <;> by_cases ht2 : G.TouchesSet S e₂
  · -- Case 1: Both e₁ and e₂ touch S (either internal to S or cut edges).
    -- Show they conflict in G / Sᶜ!
    have hconf₁ : (G.contractCompl S).Conflict ⟨e₁, ht1⟩ ⟨e₂, ht2⟩ := by
      -- Map u and v into G / Sᶜ; check whether u ∈ S, v ∈ S
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · refine ⟨some ⟨u, huS⟩, some ⟨v, hvS⟩,
          (G.contractCompl_incident_some S ⟨u, huS⟩ ⟨e₁, ht1⟩).mpr hu,
          (G.contractCompl_incident_some S ⟨v, hvS⟩ ⟨e₂, ht2⟩).mpr hv, ?_⟩
        rcases huv with rfl | hadj
        · exact Or.inl rfl
        · obtain ⟨h, hh | hh⟩ := hadj
          · right
            have hht : G.TouchesSet S h := Or.inl (by rw [hh]; exact huS)
            refine ⟨⟨h, hht⟩, Or.inl ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
          · right
            have hht : G.TouchesSet S h := Or.inl (by rw [hh]; exact hvS)
            refine ⟨⟨h, hht⟩, Or.inr ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
      · -- u ∈ S, v ∉ S (so e₂ is a cut edge!)
        have hcut2 : G.IsCutEdge S e₂ := by
          rcases hv with rfl | rfl
          · rcases ht2 with h | h
            · exact absurd h hvS
            · exact Or.inr ⟨hvS, h⟩
          · rcases ht2 with h | h
            · exact Or.inl ⟨h, hvS⟩
            · exact absurd h hvS
        refine ⟨some ⟨u, huS⟩, none,
          (G.contractCompl_incident_some S ⟨u, huS⟩ ⟨e₁, ht1⟩).mpr hu,
          (G.contractCompl_incident_none S ⟨e₂, ht2⟩).mpr hcut2, ?_⟩
        rcases huv with rfl | hadj
        · exact absurd huS hvS
        · obtain ⟨h, hh | hh⟩ := hadj
          · right
            have hht : G.TouchesSet S h := Or.inl (by rw [hh]; exact huS)
            refine ⟨⟨h, hht⟩, Or.inl ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
          · right
            have hht : G.TouchesSet S h := Or.inr (by rw [hh]; exact huS)
            refine ⟨⟨h, hht⟩, Or.inr ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
      · -- u ∉ S (so e₁ is a cut edge!), v ∈ S
        have hcut1 : G.IsCutEdge S e₁ := by
          rcases hu with rfl | rfl
          · rcases ht1 with h | h
            · exact absurd h huS
            · exact Or.inr ⟨huS, h⟩
          · rcases ht1 with h | h
            · exact Or.inl ⟨h, huS⟩
            · exact absurd h huS
        refine ⟨none, some ⟨v, hvS⟩,
          (G.contractCompl_incident_none S ⟨e₁, ht1⟩).mpr hcut1,
          (G.contractCompl_incident_some S ⟨v, hvS⟩ ⟨e₂, ht2⟩).mpr hv, ?_⟩
        rcases huv with rfl | hadj
        · exact absurd hvS huS
        · obtain ⟨h, hh | hh⟩ := hadj
          · right
            have hht : G.TouchesSet S h := Or.inr (by rw [hh]; exact hvS)
            refine ⟨⟨h, hht⟩, Or.inl ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
          · right
            have hht : G.TouchesSet S h := Or.inl (by rw [hh]; exact hvS)
            refine ⟨⟨h, hht⟩, Or.inr ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
      · -- u ∉ S and v ∉ S: BOTH e₁ and e₂ are cut edges, so both are incident to `none`!
        have hcut1 : G.IsCutEdge S e₁ := by
          rcases hu with rfl | rfl
          · rcases ht1 with h | h
            · exact absurd h huS
            · exact Or.inr ⟨huS, h⟩
          · rcases ht1 with h | h
            · exact Or.inl ⟨h, huS⟩
            · exact absurd h huS
        have hcut2 : G.IsCutEdge S e₂ := by
          rcases hv with rfl | rfl
          · rcases ht2 with h | h
            · exact absurd h hvS
            · exact Or.inr ⟨hvS, h⟩
          · rcases ht2 with h | h
            · exact Or.inl ⟨h, hvS⟩
            · exact absurd h hvS
        exact ⟨none, none,
          (G.contractCompl_incident_none S ⟨e₁, ht1⟩).mpr hcut1,
          (G.contractCompl_incident_none S ⟨e₂, ht2⟩).mpr hcut2, Or.inl rfl⟩
    simp only [φ, ht1, ht2, ↓reduceDIte]
    exact hφ₁ ⟨e₁, ht1⟩ ⟨e₂, ht2⟩ (fun h => hne (congrArg Subtype.val h)) hconf₁
  · -- Case 2: e₁ touches S, e₂ is wholly in Sᶜ (so v ∉ S).
    have hinSc2 : InSc e₂ := ⟨fun h => ht2 (Or.inl h), fun h => ht2 (Or.inr h)⟩
    have hvS : v ∉ S := by rcases hv with rfl | rfl; exact hinSc2.1; exact hinSc2.2
    have ht2c : G.TouchesSet Sᶜ e₂ := Or.inl (Finset.mem_compl.mpr hinSc2.1)
    by_cases hcut1 : G.IsCutEdge S e₁
    · -- Subcase 2a: e₁ is a cut edge! Both e₁ and e₂ live in G / S, so they conflict in G / S!
      have ht1c : G.TouchesSet Sᶜ e₁ := by
        rcases hcut1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (Finset.mem_compl.mpr h2)
        · exact Or.inl (Finset.mem_compl.mpr h1)
      have hconf₂ : (G.contractCompl Sᶜ).Conflict ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ := by
        by_cases huS : u ∈ S
        · -- u ∈ S (contracted to `none` in G / S), v ∈ Sᶜ
          refine ⟨none, some ⟨v, Finset.mem_compl.mpr hvS⟩,
            (G.contractCompl_incident_none Sᶜ ⟨e₁, ht1c⟩).mpr ((G.isCutEdge_compl S e₁).mpr hcut1),
            (G.contractCompl_incident_some Sᶜ ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨e₂, ht2c⟩).mpr hv, ?_⟩
          rcases huv with rfl | hadj
          · exact absurd huS hvS
          · obtain ⟨h, hh | hh⟩ := hadj
            · right
              have hht : G.TouchesSet Sᶜ h := Or.inr (by rw [hh]; exact Finset.mem_compl.mpr hvS)
              refine ⟨⟨h, hht⟩, Or.inl ?_⟩
              simp [contractCompl, mapVertex, hh, huS, hvS]
            · right
              have hht : G.TouchesSet Sᶜ h := Or.inl (by rw [hh]; exact Finset.mem_compl.mpr hvS)
              refine ⟨⟨h, hht⟩, Or.inr ?_⟩
              simp [contractCompl, mapVertex, hh, huS, hvS]
        · -- u ∉ S and v ∉ S: both in Sᶜ
          refine ⟨some ⟨u, Finset.mem_compl.mpr huS⟩, some ⟨v, Finset.mem_compl.mpr hvS⟩,
            (G.contractCompl_incident_some Sᶜ ⟨u, Finset.mem_compl.mpr huS⟩ ⟨e₁, ht1c⟩).mpr hu,
            (G.contractCompl_incident_some Sᶜ ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨e₂, ht2c⟩).mpr hv, ?_⟩
          rcases huv with rfl | hadj
          · exact Or.inl rfl
          · obtain ⟨h, hh | hh⟩ := hadj
            · right
              have hht : G.TouchesSet Sᶜ h := Or.inl (by rw [hh]; exact Finset.mem_compl.mpr huS)
              refine ⟨⟨h, hht⟩, Or.inl ?_⟩
              simp [contractCompl, mapVertex, hh, huS, hvS]
            · right
              have hht : G.TouchesSet Sᶜ h := Or.inl (by rw [hh]; exact Finset.mem_compl.mpr hvS)
              refine ⟨⟨h, hht⟩, Or.inr ?_⟩
              simp [contractCompl, mapVertex, hh, huS, hvS]
      simp only [φ, ht1, ht2, ↓reduceDIte]
      rw [hφ_cut_eq e₁ hcut1 ht1 ht1c]
      intro heq
      exact hφ₂ ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ (fun h => hne (congrArg Subtype.val h)) hconf₂ (hlift_inj heq)
    · -- Subcase 2b: e₁ is wholly in S, e₂ is wholly in Sᶜ! Cross-cut conflict resolved by π!
      have hinS1 : InS e₁ := by
        rcases ht1 with h1 | h2
        · refine ⟨h1, ?_⟩; by_contra h2; exact hcut1 (Or.inl ⟨h1, h2⟩)
        · refine ⟨?_, h2⟩; by_contra h1; exact hcut1 (Or.inr ⟨h1, h2⟩)
      have huS : u ∈ S := by rcases hu with rfl | rfl; exact hinS1.1; exact hinS1.2
      rcases huv with rfl | hadj
      · exact absurd huS hvS
      · obtain ⟨h, hh⟩ := hadj
        have hcut_h : G.IsCutEdge S h := by
          rcases hh with hh | hh
          · exact Or.inl (by rw [hh]; exact ⟨huS, hvS⟩)
          · exact Or.inr (by rw [hh]; exact ⟨hvS, huS⟩)
        have hinc_u : G.Incident u h := by
          rcases hh with hh | hh <;> simp [Incident, hh]
        have hinc_v : G.Incident v h := by
          rcases hh with hh | hh <;> simp [Incident, hh]
        let idx := eCut.symm ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut_h⟩⟩
        have hh_eq : (eCut idx).val = h := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hu_a : u = (a idx).val := ha_eq idx u huS (hh_eq.symm ▸ hinc_u)
        have hv_b : v = (b idx).val := hb_eq idx v hvS (hh_eq.symm ▸ hinc_v)
        have hinc1 : G.Incident (a idx).val e₁ := hu_a ▸ hu
        have hinc2 : G.Incident (b idx).val e₂ := hv_b ▸ hv
        have hc1 : t ≤ (φ₁ ⟨e₁, ht1⟩).val := hval₁ idx ⟨e₁, ht1⟩ hinS1 hinc1
        have hc2 : t ≤ (φ₂ ⟨e₂, ht2c⟩).val := hval₂ idx ⟨e₂, ht2c⟩ hinSc2 hinc2
        let s1 : Fin (k - t) := ⟨(φ₁ ⟨e₁, ht1⟩).val - t, by have := (φ₁ ⟨e₁, ht1⟩).isLt; omega⟩
        let s2 : Fin (k - t) := ⟨(φ₂ ⟨e₂, ht2c⟩).val - t, by have := (φ₂ ⟨e₂, ht2c⟩).isLt; omega⟩
        have hmemA : s1 ∈ A idx := by
          refine Finset.mem_image.mpr ⟨⟨⟨e₁, ht1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hinS1, hinc1⟩⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        have hmemB : s2 ∈ B idx := by
          refine Finset.mem_image.mpr ⟨⟨⟨e₂, ht2c⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hinSc2, hinc2⟩⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        have hnotA := hπ idx s2 hmemB
        simp only [φ, ht1, ht2, ↓reduceDIte]
        intro heq
        have hnotlt : ¬ (φ₂ ⟨e₂, ht2c⟩).val < t := by omega
        dsimp [lift] at heq
        rw [dite_eq_right hnotlt] at heq
        have hshift_eq : π s2 = s1 := by
          apply Fin.ext
          have := congrArg Fin.val heq
          dsimp [s1, s2] at this ⊢
          omega
        exact hnotA (hshift_eq ▸ hmemA)
  · -- Case 3: e₁ is wholly in Sᶜ, e₂ touches S (symmetric to Case 2).
    have hinSc1 : InSc e₁ := ⟨fun h => ht1 (Or.inl h), fun h => ht1 (Or.inr h)⟩
    have huS : u ∉ S := by rcases hu with rfl | rfl; exact hinSc1.1; exact hinSc1.2
    have ht1c : G.TouchesSet Sᶜ e₁ := Or.inl (Finset.mem_compl.mpr hinSc1.1)
    by_cases hcut2 : G.IsCutEdge S e₂
    · have ht2c : G.TouchesSet Sᶜ e₂ := by
        rcases hcut2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (Finset.mem_compl.mpr h2)
        · exact Or.inl (Finset.mem_compl.mpr h1)
      have hconf₂ : (G.contractCompl Sᶜ).Conflict ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ := by
        by_cases hvS : v ∈ S
        · refine ⟨some ⟨u, Finset.mem_compl.mpr huS⟩, none,
            (G.contractCompl_incident_some Sᶜ ⟨u, Finset.mem_compl.mpr huS⟩ ⟨e₁, ht1c⟩).mpr hu,
            (G.contractCompl_incident_none Sᶜ ⟨e₂, ht2c⟩).mpr ((G.isCutEdge_compl S e₂).mpr hcut2), ?_⟩
          rcases huv with rfl | hadj
          · exact absurd hvS huS
          · obtain ⟨h, hh | hh⟩ := hadj
            · right
              have hht : G.TouchesSet Sᶜ h := Or.inl (by rw [hh]; exact Finset.mem_compl.mpr huS)
              refine ⟨⟨h, hht⟩, Or.inl ?_⟩
              simp [contractCompl, mapVertex, hh, huS, hvS]
            · right
              have hht : G.TouchesSet Sᶜ h := Or.inr (by rw [hh]; exact Finset.mem_compl.mpr huS)
              refine ⟨⟨h, hht⟩, Or.inr ?_⟩
              simp [contractCompl, mapVertex, hh, huS, hvS]
        · refine ⟨some ⟨u, Finset.mem_compl.mpr huS⟩, some ⟨v, Finset.mem_compl.mpr hvS⟩,
            (G.contractCompl_incident_some Sᶜ ⟨u, Finset.mem_compl.mpr huS⟩ ⟨e₁, ht1c⟩).mpr hu,
            (G.contractCompl_incident_some Sᶜ ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨e₂, ht2c⟩).mpr hv, ?_⟩
          rcases huv with rfl | hadj
          · exact Or.inl rfl
          · obtain ⟨h, hh | hh⟩ := hadj
            · right
              have hht : G.TouchesSet Sᶜ h := Or.inl (by rw [hh]; exact Finset.mem_compl.mpr huS)
              refine ⟨⟨h, hht⟩, Or.inl ?_⟩
              simp [contractCompl, mapVertex, hh, huS, hvS]
            · right
              have hht : G.TouchesSet Sᶜ h := Or.inl (by rw [hh]; exact Finset.mem_compl.mpr hvS)
              refine ⟨⟨h, hht⟩, Or.inr ?_⟩
              simp [contractCompl, mapVertex, hh, huS, hvS]
      simp only [φ, ht1, ht2, ↓reduceDIte]
      rw [hφ_cut_eq e₂ hcut2 ht2 ht2c]
      intro heq
      exact hφ₂ ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ (fun h => hne (congrArg Subtype.val h)) hconf₂ (hlift_inj heq)
    · have hinS2 : InS e₂ := by
        rcases ht2 with h1 | h2
        · refine ⟨h1, ?_⟩; by_contra h2; exact hcut2 (Or.inl ⟨h1, h2⟩)
        · refine ⟨?_, h2⟩; by_contra h1; exact hcut2 (Or.inr ⟨h1, h2⟩)
      have hvS : v ∈ S := by rcases hv with rfl | rfl; exact hinS2.1; exact hinS2.2
      rcases huv with rfl | hadj
      · exact absurd hvS huS
      · obtain ⟨h, hh⟩ := hadj
        have hcut_h : G.IsCutEdge S h := by
          rcases hh with hh | hh
          · exact Or.inr (by rw [hh]; exact ⟨huS, hvS⟩)
          · exact Or.inl (by rw [hh]; exact ⟨hvS, huS⟩)
        have hinc_u : G.Incident u h := by
          rcases hh with hh | hh <;> simp [Incident, hh]
        have hinc_v : G.Incident v h := by
          rcases hh with hh | hh <;> simp [Incident, hh]
        let idx := eCut.symm ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut_h⟩⟩
        have hh_eq : (eCut idx).val = h := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hv_a : v = (a idx).val := ha_eq idx v hvS (hh_eq.symm ▸ hinc_v)
        have hu_b : u = (b idx).val := hb_eq idx u huS (hh_eq.symm ▸ hinc_u)
        have hinc2 : G.Incident (a idx).val e₂ := hv_a ▸ hv
        have hinc1 : G.Incident (b idx).val e₁ := hu_b ▸ hu
        have hc2 : t ≤ (φ₁ ⟨e₂, ht2⟩).val := hval₁ idx ⟨e₂, ht2⟩ hinS2 hinc2
        have hc1 : t ≤ (φ₂ ⟨e₁, ht1c⟩).val := hval₂ idx ⟨e₁, ht1c⟩ hinSc1 hinc1
        let s2 : Fin (k - t) := ⟨(φ₁ ⟨e₂, ht2⟩).val - t, by have := (φ₁ ⟨e₂, ht2⟩).isLt; omega⟩
        let s1 : Fin (k - t) := ⟨(φ₂ ⟨e₁, ht1c⟩).val - t, by have := (φ₂ ⟨e₁, ht1c⟩).isLt; omega⟩
        have hmemA : s2 ∈ A idx := by
          refine Finset.mem_image.mpr ⟨⟨⟨e₂, ht2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hinS2, hinc2⟩⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        have hmemB : s1 ∈ B idx := by
          refine Finset.mem_image.mpr ⟨⟨⟨e₁, ht1c⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hinSc1, hinc1⟩⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        have hnotA := hπ idx s1 hmemB
        simp only [φ, ht1, ht2, ↓reduceDIte]
        intro heq
        have hnotlt : ¬ (φ₂ ⟨e₁, ht1c⟩).val < t := by omega
        dsimp [lift] at heq
        rw [dite_eq_right hnotlt] at heq
        have hshift_eq : π s1 = s2 := by
          apply Fin.ext
          have := congrArg Fin.val heq
          dsimp [s1, s2] at this ⊢
          omega
        exact hnotA (hshift_eq ▸ hmemA)
  · -- Case 4: Both e₁ and e₂ are wholly in Sᶜ: they conflict in G / S and `lift` is injective!
    have hinSc1 : InSc e₁ := ⟨fun h => ht1 (Or.inl h), fun h => ht1 (Or.inr h)⟩
    have hinSc2 : InSc e₂ := ⟨fun h => ht2 (Or.inl h), fun h => ht2 (Or.inr h)⟩
    have huS : u ∉ S := by rcases hu with rfl | rfl; exact hinSc1.1; exact hinSc1.2
    have hvS : v ∉ S := by rcases hv with rfl | rfl; exact hinSc2.1; exact hinSc2.2
    have ht1c : G.TouchesSet Sᶜ e₁ := Or.inl (Finset.mem_compl.mpr hinSc1.1)
    have ht2c : G.TouchesSet Sᶜ e₂ := Or.inl (Finset.mem_compl.mpr hinSc2.1)
    have hconf₂ : (G.contractCompl Sᶜ).Conflict ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ := by
      refine ⟨some ⟨u, Finset.mem_compl.mpr huS⟩, some ⟨v, Finset.mem_compl.mpr hvS⟩,
        (G.contractCompl_incident_some Sᶜ ⟨u, Finset.mem_compl.mpr huS⟩ ⟨e₁, ht1c⟩).mpr hu,
        (G.contractCompl_incident_some Sᶜ ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨e₂, ht2c⟩).mpr hv, ?_⟩
      rcases huv with rfl | hadj
      · exact Or.inl rfl
      · obtain ⟨h, hh | hh⟩ := hadj
        · right
          have hht : G.TouchesSet Sᶜ h := Or.inl (by rw [hh]; exact Finset.mem_compl.mpr huS)
          refine ⟨⟨h, hht⟩, Or.inl ?_⟩
          simp [contractCompl, mapVertex, hh, huS, hvS]
        · right
          have hht : G.TouchesSet Sᶜ h := Or.inl (by rw [hh]; exact Finset.mem_compl.mpr hvS)
          refine ⟨⟨h, hht⟩, Or.inr ?_⟩
          simp [contractCompl, mapVertex, hh, huS, hvS]
    simp only [φ, ht1, ht2, ↓reduceDIte]
    intro heq
    exact hφ₂ ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ (fun h => hne (congrArg Subtype.val h)) hconf₂ (hlift_inj heq)

/-- Uniform-in-cut-size corollary: for any `Δ ≥ 1`, any cut of size `t ≤ Δ`, and any
    `k ≥ Δ² + Δ - 1`, strong `k`-edge-colorability transfers from `G / Sᶜ` and `G / S` to `G`. -/
theorem gluing_strong_coloring_Delta
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {Δ k : ℕ}
    (hΔpos : 1 ≤ Δ)
    (hΔ : G.MaxDegreeLe Δ)
    (ht : (G.edgeCut S).card ≤ Δ)
    (hk : Δ * Δ + Δ - 1 ≤ k)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k := by
  have hk' : (Δ - 1) * ((G.edgeCut S).card + 1) + (G.edgeCut S).card ≤ k := by
    have h1' : (Δ - 1) * ((G.edgeCut S).card + 1) ≤ (Δ - 1) * (Δ + 1) :=
      Nat.mul_le_mul_left (Δ - 1) (Nat.add_le_add_right ht 1)
    have hΔ1 : 1 ≤ Δ * Δ + Δ := by nlinarith
    zify [hΔpos, hΔ1] at h1' hk ht ⊢
    nlinarith
  exact gluing_strong_coloring_general G S hΔ hk' h1 h2

/-- **19-Color Nontrivial ≤ 4-Edge-Cut Gluing Theorem (Specialization for Δ ≤ 4, k ≥ 19):**
    If `G` is a finite loopless multigraph with `Δ(G) ≤ 4`, `S` is any vertex subset with
    `|E(S, Sᶜ)| ≤ 4`, and `G / Sᶜ`, `G / S` admit strong `k`-edge-colorings with `k ≥ 19`,
    then `G` admits a strong `k`-edge-coloring. -/
theorem gluing_strong_coloring_19
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4)
    (ht : (G.edgeCut S).card ≤ 4)
    (hk : 19 ≤ k)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k :=
  gluing_strong_coloring_Delta G S (Δ := 4) (by omega) hΔ ht (by omega) h1 h2

/-- **Minimal-Counterexample Corollary (Generalized to arbitrary Δ ≥ 1, k ≥ Δ² + Δ - 1):**
    If `G` is a finite loopless multigraph with `Δ(G) ≤ Δ` that is NOT strongly `k`-edge-colorable,
    and every strictly smaller (in `|V| + |E|`) finite loopless multigraph with `Δ ≤ Δ` IS strongly
    `k`-edge-colorable, then `G` contains NO nontrivial edge cut `S` (`|S| ≥ 2`, `|Sᶜ| ≥ 2`) of
    size `≤ Δ`. -/
theorem minimal_counterexample_no_nontrivial_cut
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {Δ k : ℕ}
    (hΔpos : 1 ≤ Δ) (hΔ : G.MaxDegreeLe Δ) (hk : Δ * Δ + Δ - 1 ≤ k)
    (hcounter : ¬ G.HasStrongColoring k)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe Δ →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring k)
    (S : Finset V) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card) :
    Δ < (G.edgeCut S).card := by
  by_contra hle
  push Not at hle
  have h1 : (G.contractCompl S).HasStrongColoring k :=
    hmin _ _ (G.contractCompl S) (G.contractCompl_maxDegreeLe S hΔ hle)
      (G.contractCompl_size_lt S hSc)
  have hle_c : (G.edgeCut Sᶜ).card ≤ Δ := by rwa [G.edgeCut_compl S]
  have hScc : 2 ≤ (Sᶜ)ᶜ.card := by simpa using hS
  have h2 : (G.contractCompl Sᶜ).HasStrongColoring k :=
    hmin _ _ (G.contractCompl Sᶜ) (G.contractCompl_maxDegreeLe Sᶜ hΔ hle_c)
      (G.contractCompl_size_lt Sᶜ hScc)
  exact hcounter (gluing_strong_coloring_Delta G S hΔpos hΔ hle hk h1 h2)

/-- **Minimal-Counterexample Corollary (Δ = 4, k ≥ 19):**
    Any minimal counterexample to `χ'_s(G) ≤ k` (`k ≥ 19`) among finite loopless multigraphs
    with `Δ(G) ≤ 4` (minimizing `|V| + |E|`) has no nontrivial edge cut of size `≤ 4`
    (i.e., is essentially 5-edge-connected). -/
theorem minimal_counterexample_no_nontrivial_4cut_19
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4) (hk : 19 ≤ k)
    (hcounter : ¬ G.HasStrongColoring k)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring k)
    (S : Finset V) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card) :
    4 < (G.edgeCut S).card :=
  minimal_counterexample_no_nontrivial_cut G (Δ := 4) (by omega) hΔ (by omega) hcounter hmin S hS hSc

end ErdosProof
