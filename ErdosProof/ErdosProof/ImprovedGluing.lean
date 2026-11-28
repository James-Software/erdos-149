/-
  Improved Edge-Cut Gluing Theorem for Strong Edge-Colorings via Exact Extremal Characterization
  of the Subset-Avoiding Permutation Lemma, plus Formalized Methodological Sharpness.

  Main results:
  1. `hall_gluing_perm_or_extremal`: At `M = d * (t + 1) - 1` (for `d ≥ 1, t ≥ 1`), either an
     avoiding permutation `π ∈ S_M` exists, or every `A_i, B_i` has exact cardinality `d` and
     either (`A_i` pairwise disjoint and all `B_i` equal) or (`B_i` pairwise disjoint and all
     `A_i` equal).
  2. `gluing_strong_coloring_extremal`: Master structural dichotomy at `k ≥ Δ * t + Δ - 2`
     (equivalently `(Δ - 1) * (t + 1) + t - 1 ≤ k`) for finite loopless multigraphs.
  3. `gluing_strong_coloring_non_matching`: For `Δ ≥ 2, t ≥ 2, k ≥ Δ * t + Δ - 2`, if two
     distinct cut edges share an endpoint (a non-matching cut), strong `k`-colorability transfers.
  4. `gluing_strong_coloring_non_induced_matching`: For **simple** graphs with `Δ ≥ 3, t ≥ 2`,
     and `k ≥ Δ * t + Δ - 2`, if the cut `E(S, Sᶜ)` is NOT an induced matching in `G`, then
     strong `k`-edge-colorability transfers from `G / Sᶜ` and `G / S` to `G`.
     (Note: simplicity is essential here because a `(Δ - 1)`-fold parallel edge between two
     cut endpoints in a multigraph achieves `A_i = A_j` of size `Δ - 1`!)
  5. `gluing_strong_coloring_deg_drop`: For `Δ ≥ 2, t ≥ 1, k ≥ Δ * t + Δ - 2`, if some cut
     endpoint has degree `< Δ`, strong `k`-colorability transfers.
  6. `gluing_strong_coloring_bilateral_common_neighbor`: For `Δ ≥ 2, t ≥ 2, k ≥ Δ * t + Δ - 2`,
     if both `G[S]` and `G[Sᶜ]` contain a pair of distinct cut endpoints with a common neighbor
     inside `S` (resp. `Sᶜ`), strong `k`-colorability transfers.
  7. Specializations:
     - `gluing_strong_coloring_18_non_induced_matching` (`Δ = 4, t ≤ 4, k ≥ 18`, simple graphs)
     - `gluing_strong_coloring_cubic_10` (`Δ = 3, t ≤ 3, k ≥ 10`, simple graphs — hitting the
       Erdős–Nešetřil threshold for cubic graphs!)
  8. `methodological_sharpness`: For all `Δ ≥ 2, t ≥ 1`, at `k = Δ * t + Δ - 2`, there exists a
     finite loopless multigraph (in fact simple) `G` with `Δ(G) ≤ Δ` and a matching `t`-edge-cut
     `S` admitting valid strong `k`-edge-colorings of `G / Sᶜ` and `G / S` that cannot be glued
     by any cut-aligning color permutation.
-/

import ErdosProof.StructuralReductions

open Finset BigOperators

namespace ErdosProof

open LooplessMultigraph

/-! ### Part 1: Exact Extremal Characterization at `M = d * (t + 1) - 1` -/

/-- If a `biUnion` over a finite index set achieves equality in `card_biUnion_le`, then the sets
    are pairwise disjoint. -/
private lemma pairwiseDisjoint_of_card_biUnion_eq_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (f : ι → Finset α)
    (heq : (I.biUnion f).card = ∑ i ∈ I, (f i).card) :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j) := by
  intro i hi j hj hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hj_er : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have h1 : (I.biUnion f).card = (f i ∪ (I.erase i).biUnion f).card := by
    congr 1
    have hI : insert i (I.erase i) = I := Finset.insert_erase hi
    conv_lhs => rw [← hI, Finset.biUnion_insert]
  have hx_inter : x ∈ f i ∩ (I.erase i).biUnion f :=
    Finset.mem_inter.mpr ⟨hxi, Finset.mem_biUnion.mpr ⟨j, hj_er, hxj⟩⟩
  have hpos : 1 ≤ (f i ∩ (I.erase i).biUnion f).card := Finset.card_pos.mpr ⟨x, hx_inter⟩
  have hu := Finset.card_union_add_card_inter (f i) ((I.erase i).biUnion f)
  have hrest : ((I.erase i).biUnion f).card ≤ ∑ k ∈ I.erase i, (f k).card := Finset.card_biUnion_le
  have hsum : ∑ k ∈ I, (f k).card = (f i).card + ∑ k ∈ I.erase i, (f k).card := by
    rw [← Finset.add_sum_erase _ _ hi]
  omega

/--
**Exact Extremal Characterization of `hall_gluing_perm` at `M = d * (t + 1) - 1`:**
For `d ≥ 1, t ≥ 1` and `M = d * (t + 1) - 1`, any `t` pairs of `≤ d`-element subsets
`A i, B i ⊆ Fin M` either admit an avoiding permutation `π : Equiv.Perm (Fin M)` or satisfy:
- `|A i| = |B i| = d` for all `i`, and
- either all `A i` are pairwise disjoint and all `B i` are equal,
  or all `B i` are pairwise disjoint and all `A i` are equal.
-/
theorem hall_gluing_perm_or_extremal {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (A B : Fin t → Finset (Fin (d * (t + 1) - 1)))
    (hA_card : ∀ i, (A i).card ≤ d)
    (hB_card : ∀ i, (B i).card ≤ d) :
    (∃ π : Equiv.Perm (Fin (d * (t + 1) - 1)), ∀ i : Fin t, ∀ b ∈ B i, π b ∉ A i) ∨
    ((∀ i : Fin t, (A i).card = d ∧ (B i).card = d) ∧
      (((∀ i j : Fin t, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i j : Fin t, B i = B j)) ∨
       ((∀ i j : Fin t, i ≠ j → Disjoint (B i) (B j)) ∧ (∀ i j : Fin t, A i = A j)))) := by
  let M := d * (t + 1) - 1
  have hM_plus : M + 1 = d * (t + 1) := by
    have : 1 ≤ d * (t + 1) := by nlinarith
    have _ := ht
    omega
  by_cases hex : ∃ π : Equiv.Perm (Fin M), ∀ i : Fin t, ∀ b ∈ B i, π b ∉ A i
  · exact Or.inl hex
  right
  let allowed : Fin M → Finset (Fin M) :=
    fun b => Finset.univ.filter (fun a => ∀ i : Fin t, ¬(b ∈ B i ∧ a ∈ A i))
  have hnotHall : ¬ ∀ S : Finset (Fin M), S.card ≤ (S.biUnion allowed).card := by
    intro hHall
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hHall
    refine hex ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
    intro i b hb hfa
    have hmem := hf_mem b
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem i ⟨hb, hfa⟩
  push Not at hnotHall
  obtain ⟨S, hS_lt⟩ := hnotHall
  set T : Finset (Fin M) := Finset.univ \ (S.biUnion allowed)
  have hST_sum : d * (t + 1) ≤ S.card + T.card := by
    have hTcard : T.card = M - (S.biUnion allowed).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hU_le : (S.biUnion allowed).card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S.biUnion allowed)
    omega
  have hS_pos : 1 ≤ S.card := by
    by_contra h0; have : S.card = 0 := by omega
    omega
  have hT_pos : 1 ≤ T.card := by
    have hS_le_M : S.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    omega
  let F : Finset (Fin M × Fin M) := Finset.univ.biUnion (fun i : Fin t => B i ×ˢ A i)
  have hST_sub_F : S ×ˢ T ⊆ F := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hb, ha⟩
    have ha_not : p.2 ∉ S.biUnion allowed := (Finset.mem_sdiff.mp ha).2
    have ha_not_b : p.2 ∉ allowed p.1 := fun h => ha_not (Finset.mem_biUnion.mpr ⟨p.1, hb, h⟩)
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at ha_not_b
    obtain ⟨i, hbi, hai⟩ := ha_not_b
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_product.mpr ⟨hbi, hai⟩⟩
  have hT_le_dt : T.card ≤ d * t := by
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsub : T ⊆ (Finset.univ : Finset (Fin t)).biUnion A := by
      intro a ha
      have hmem := hST_sub_F (Finset.mk_mem_product hb0 ha)
      obtain ⟨i, _, hprod⟩ := Finset.mem_biUnion.mp hmem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_product.mp hprod).2⟩
    calc T.card
        ≤ ((Finset.univ : Finset (Fin t)).biUnion A).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin t, (A i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, d := Finset.sum_le_sum (fun i _ => hA_card i)
      _ = d * t := by simp [mul_comm]
  have hS_le_dt : S.card ≤ d * t := by
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hsub : S ⊆ (Finset.univ : Finset (Fin t)).biUnion B := by
      intro b hb
      have hmem := hST_sub_F (Finset.mk_mem_product hb ha0)
      obtain ⟨i, _, hprod⟩ := Finset.mem_biUnion.mp hmem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_product.mp hprod).1⟩
    calc S.card
        ≤ ((Finset.univ : Finset (Fin t)).biUnion B).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin t, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, d := Finset.sum_le_sum (fun i _ => hB_card i)
      _ = d * t := by simp [mul_comm]
  have hS_ge_d : d ≤ S.card := by nlinarith
  have hT_ge_d : d ≤ T.card := by nlinarith
  have hST_le_F : S.card * T.card ≤ F.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card hST_sub_F
  have hF_le_sum : F.card ≤ ∑ i : Fin t, (B i ×ˢ A i).card := Finset.card_biUnion_le
  have hsum_le_tdd : (∑ i : Fin t, (B i ×ˢ A i).card) ≤ t * (d * d) := by
    calc ∑ i : Fin t, (B i ×ˢ A i).card
        = ∑ i : Fin t, (B i).card * (A i).card := by
            refine Finset.sum_congr rfl (fun i _ => Finset.card_product _ _)
      _ ≤ ∑ _i : Fin t, (d * d) :=
            Finset.sum_le_sum (fun i _ => Nat.mul_le_mul (hB_card i) (hA_card i))
      _ = t * (d * d) := by simp
  have hsqueeze :
      S.card * T.card = t * (d * d) ∧
      S.card + T.card = d * (t + 1) ∧
      (S.card = d ∨ T.card = d) := by
    have hprod_le : S.card * T.card ≤ t * (d * d) := le_trans (le_trans hST_le_F hF_le_sum) hsum_le_tdd
    have hzero : ((S.card : ℤ) - d) * ((T.card : ℤ) - d) = 0 := by
      have h1 : 0 ≤ ((S.card : ℤ) - d) * ((T.card : ℤ) - d) :=
        mul_nonneg (by omega) (by omega)
      have h2 : ((S.card : ℤ) - d) * ((T.card : ℤ) - d) ≤ 0 := by
        zify at hST_sum hprod_le
        nlinarith
      omega
    have hor : (S.card : ℤ) - d = 0 ∨ (T.card : ℤ) - d = 0 := mul_eq_zero.mp hzero
    have hor_nat : S.card = d ∨ T.card = d := by
      rcases hor with h | h <;> [left; right] <;> omega
    refine ⟨?_, ?_, hor_nat⟩
    · zify at hST_sum hprod_le ⊢
      nlinarith
    · zify at hST_sum hprod_le ⊢
      nlinarith
  have hF_eq : F.card = t * (d * d) := by omega
  have hsum_eq : ∑ i : Fin t, (B i ×ˢ A i).card = t * (d * d) := by omega
  have hST_eq_F : S ×ˢ T = F :=
    Finset.eq_of_subset_of_card_le hST_sub_F (by rw [Finset.card_product]; omega)
  have hcards : ∀ i : Fin t, (A i).card = d ∧ (B i).card = d := by
    have hprod_eq : ∀ i : Fin t, (B i).card * (A i).card = d * d := by
      intro i
      by_contra hne
      have hlt : (B i).card * (A i).card < d * d :=
        lt_of_le_of_ne (Nat.mul_le_mul (hB_card i) (hA_card i)) hne
      have hstrict : (∑ k : Fin t, (B k ×ˢ A k).card) < ∑ _k : Fin t, (d * d) := by
        apply Finset.sum_lt_sum
        · intro k _; rw [Finset.card_product]; exact Nat.mul_le_mul (hB_card k) (hA_card k)
        · exact ⟨i, Finset.mem_univ i, by rw [Finset.card_product]; exact hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
      omega
    intro i
    have hp := hprod_eq i
    have ha := hA_card i
    have hb := hB_card i
    constructor <;> nlinarith
  have hdisj_prod : ∀ i j : Fin t, i ≠ j → Disjoint (B i ×ˢ A i) (B j ×ˢ A j) := by
    intro i j hij
    exact pairwiseDisjoint_of_card_biUnion_eq_sum Finset.univ (fun k => B k ×ˢ A k)
      (by rw [hF_eq, hsum_eq]) i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  have hB_sub_S : ∀ i : Fin t, B i ⊆ S := by
    intro i b hb
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have := (hcards i).1; omega : 0 < (A i).card)
    have hmem : (b, a) ∈ S ×ˢ T := hST_eq_F.symm ▸
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_product.mpr ⟨hb, ha⟩⟩
    exact (Finset.mem_product.mp hmem).1
  have hA_sub_T : ∀ i : Fin t, A i ⊆ T := by
    intro i a ha
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := (hcards i).2; omega : 0 < (B i).card)
    have hmem : (b, a) ∈ S ×ˢ T := hST_eq_F.symm ▸
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_product.mpr ⟨hb, ha⟩⟩
    exact (Finset.mem_product.mp hmem).2
  refine ⟨hcards, ?_⟩
  rcases hsqueeze.2.2 with hSd | hTd
  · left
    have hB_eq_S : ∀ i : Fin t, B i = S := fun i =>
      Finset.eq_of_subset_of_card_le (hB_sub_S i) (by have := (hcards i).2; omega)
    refine ⟨?_, fun i j => (hB_eq_S i).trans (hB_eq_S j).symm⟩
    intro i j hij
    rw [Finset.disjoint_left]
    intro a hai haj
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hbi : b ∈ B i := (hB_eq_S i).symm ▸ hb
    have hbj : b ∈ B j := (hB_eq_S j).symm ▸ hb
    exact Finset.disjoint_left.mp (hdisj_prod i j hij)
      (Finset.mk_mem_product hbi hai) (Finset.mk_mem_product hbj haj)
  · right
    have hA_eq_T : ∀ i : Fin t, A i = T := fun i =>
      Finset.eq_of_subset_of_card_le (hA_sub_T i) (by have := (hcards i).1; omega)
    refine ⟨?_, fun i j => (hA_eq_T i).trans (hA_eq_T j).symm⟩
    intro i j hij
    rw [Finset.disjoint_left]
    intro b hbi hbj
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hai : a ∈ A i := (hA_eq_T i).symm ▸ ha
    have haj : a ∈ A j := (hA_eq_T j).symm ▸ ha
    exact Finset.disjoint_left.mp (hdisj_prod i j hij)
      (Finset.mk_mem_product hbi hai) (Finset.mk_mem_product hbj haj)

/-! ### Part 2: Graph-Theoretic Extremal Gluing Theorem at `k ≥ Δ * t + Δ - 2` -/

/-- Predicate that a vertex subset `S` has a matching cut: no two distinct cut edges share an endpoint. -/
def IsMatchingCut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) : Prop :=
  ∀ e₁ ∈ G.edgeCut S, ∀ e₂ ∈ G.edgeCut S, e₁ ≠ e₂ →
    ∀ v : V, ¬(G.Incident v e₁ ∧ G.Incident v e₂)

/-- Predicate that a vertex subset `S` has an induced-matching cut: no two distinct cut edges
    conflict in `G` (they neither share an endpoint nor have adjacent endpoints). -/
def IsInducedMatchingCut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) : Prop :=
  ∀ e₁ ∈ G.edgeCut S, ∀ e₂ ∈ G.edgeCut S, e₁ ≠ e₂ → ¬ G.Conflict e₁ e₂

/-- Predicate that two vertices `u, v ∈ S` have a common neighbor `w ∈ S` (distinct from `u, v`). -/
def HasCommonNeighborIn {V E : Type*} (G : LooplessMultigraph V E) (S : Finset V) (u v : V) : Prop :=
  ∃ w ∈ S, w ≠ u ∧ w ≠ v ∧ G.Adj u w ∧ G.Adj v w

/-- Helper: given any avoiding permutation `π` on the non-cut colors `Fin (k - t)` for aligned
    strong `k`-colorings `φ₁, φ₂` of `G / Sᶜ` and `G / S`, construct a strong `k`-coloring of `G`. -/
private lemma assemble_glued_coloring
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {k : ℕ}
    (htk : (G.edgeCut S).card ≤ k)
    (eCut : Fin (G.edgeCut S).card ≃ { e : E // e ∈ G.edgeCut S })
    (φ₁ : ContractEdge G S → Fin k) (hφ₁ : (G.contractCompl S).IsStrongColoring φ₁)
    (φ₂ : ContractEdge G Sᶜ → Fin k) (hφ₂ : (G.contractCompl Sᶜ).IsStrongColoring φ₂)
    (halign₁ : ∀ i : Fin (G.edgeCut S).card, ∀ h1 : G.TouchesSet S (eCut i).val,
      φ₁ ⟨(eCut i).val, h1⟩ = ⟨i.val, by omega⟩)
    (halign₂ : ∀ i : Fin (G.edgeCut S).card, ∀ h2 : G.TouchesSet Sᶜ (eCut i).val,
      φ₂ ⟨(eCut i).val, h2⟩ = ⟨i.val, by omega⟩)
    (a : Fin (G.edgeCut S).card → { v : V // v ∈ S })
    (b : Fin (G.edgeCut S).card → { v : V // v ∈ Sᶜ })
    (ha_eq : ∀ (i : Fin (G.edgeCut S).card) (u : V), u ∈ S → G.Incident u (eCut i).val → u = (a i).val)
    (hb_eq : ∀ (i : Fin (G.edgeCut S).card) (v : V), v ∉ S → G.Incident v (eCut i).val → v = (b i).val)
    (hval₁ : ∀ (i : Fin (G.edgeCut S).card) (e : ContractEdge G S),
      ((G.ends e.val).1 ∈ S ∧ (G.ends e.val).2 ∈ S) → G.Incident (a i).val e.val →
      (G.edgeCut S).card ≤ (φ₁ e).val)
    (hval₂ : ∀ (i : Fin (G.edgeCut S).card) (e : ContractEdge G Sᶜ),
      ((G.ends e.val).1 ∉ S ∧ (G.ends e.val).2 ∉ S) → G.Incident (b i).val e.val →
      (G.edgeCut S).card ≤ (φ₂ e).val)
    (π : Equiv.Perm (Fin (k - (G.edgeCut S).card)))
    (hπ : ∀ (i : Fin (G.edgeCut S).card)
      (e₁ : ContractEdge G S) (e₂ : ContractEdge G Sᶜ)
      (h1S : (G.ends e₁.val).1 ∈ S ∧ (G.ends e₁.val).2 ∈ S) (hi1 : G.Incident (a i).val e₁.val)
      (h2Sc : (G.ends e₂.val).1 ∉ S ∧ (G.ends e₂.val).2 ∉ S) (hi2 : G.Incident (b i).val e₂.val),
      π ⟨(φ₂ e₂).val - (G.edgeCut S).card, by
          have := hval₂ i e₂ h2Sc hi2; have := (φ₂ e₂).isLt; omega⟩ ≠
        ⟨(φ₁ e₁).val - (G.edgeCut S).card, by
          have := hval₁ i e₁ h1S hi1; have := (φ₁ e₁).isLt; omega⟩) :
    G.HasStrongColoring k := by
  let t := (G.edgeCut S).card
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
  let φ : E → Fin k := fun e =>
    if hS : G.TouchesSet S e then φ₁ ⟨e, hS⟩
    else lift (φ₂ ⟨e, by
      have h1 : (G.ends e).1 ∉ S := fun h => hS (Or.inl h)
      exact Or.inl (Finset.mem_compl.mpr h1)⟩)
  have hφ_cut_eq : ∀ (e : E) (hcut : G.IsCutEdge S e) (h1 : G.TouchesSet S e)
      (h2 : G.TouchesSet Sᶜ e),
      φ₁ ⟨e, h1⟩ = lift (φ₂ ⟨e, h2⟩) := by
    intro e hcut h1 h2
    let idx := eCut.symm ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩⟩
    have heq : (eCut idx).val = e := congrArg Subtype.val (eCut.apply_symm_apply _)
    have h1' : G.TouchesSet S (eCut idx).val := heq.symm ▸ h1
    have h2' : G.TouchesSet Sᶜ (eCut idx).val := heq.symm ▸ h2
    have hc1 : (⟨e, h1⟩ : ContractEdge G S) = ⟨(eCut idx).val, h1'⟩ := Subtype.ext heq.symm
    have hc2 : (⟨e, h2⟩ : ContractEdge G Sᶜ) = ⟨(eCut idx).val, h2'⟩ := Subtype.ext heq.symm
    rw [hc1, hc2, halign₁ idx h1', halign₂ idx h2']
    dsimp only [lift]
    have hlt : idx.val < t := idx.isLt
    simp only [hlt, ↓reduceDIte]
  refine ⟨φ, ?_⟩
  intro e₁ e₂ hne ⟨u, v, hu, hv, huv⟩
  by_cases ht1 : G.TouchesSet S e₁ <;> by_cases ht2 : G.TouchesSet S e₂
  · have hconf₁ : (G.contractCompl S).Conflict ⟨e₁, ht1⟩ ⟨e₂, ht2⟩ := by
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · refine ⟨some ⟨u, huS⟩, some ⟨v, hvS⟩,
          (G.contractCompl_incident_some S ⟨u, huS⟩ ⟨e₁, ht1⟩).mpr hu,
          (G.contractCompl_incident_some S ⟨v, hvS⟩ ⟨e₂, ht2⟩).mpr hv, ?_⟩
        rcases huv with rfl | ⟨h, hh | hh⟩
        · exact Or.inl rfl
        · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact huS)⟩, Or.inl ?_⟩
          simp [contractCompl, mapVertex, hh, huS, hvS]
        · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact hvS)⟩, Or.inr ?_⟩
          simp [contractCompl, mapVertex, hh, huS, hvS]
      · have hcut2 : G.IsCutEdge S e₂ := by
          rcases hv with rfl | rfl <;> rcases ht2 with h | h
          · exact absurd h hvS
          · exact Or.inr ⟨hvS, h⟩
          · exact Or.inl ⟨h, hvS⟩
          · exact absurd h hvS
        refine ⟨some ⟨u, huS⟩, none,
          (G.contractCompl_incident_some S ⟨u, huS⟩ ⟨e₁, ht1⟩).mpr hu,
          (G.contractCompl_incident_none S ⟨e₂, ht2⟩).mpr hcut2, ?_⟩
        rcases huv with rfl | ⟨h, hh | hh⟩
        · exact absurd huS hvS
        · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact huS)⟩, Or.inl ?_⟩
          simp [contractCompl, mapVertex, hh, huS, hvS]
        · right; refine ⟨⟨h, Or.inr (by rw [hh]; exact huS)⟩, Or.inr ?_⟩
          simp [contractCompl, mapVertex, hh, huS, hvS]
      · have hcut1 : G.IsCutEdge S e₁ := by
          rcases hu with rfl | rfl <;> rcases ht1 with h | h
          · exact absurd h huS
          · exact Or.inr ⟨huS, h⟩
          · exact Or.inl ⟨h, huS⟩
          · exact absurd h huS
        refine ⟨none, some ⟨v, hvS⟩,
          (G.contractCompl_incident_none S ⟨e₁, ht1⟩).mpr hcut1,
          (G.contractCompl_incident_some S ⟨v, hvS⟩ ⟨e₂, ht2⟩).mpr hv, ?_⟩
        rcases huv with rfl | ⟨h, hh | hh⟩
        · exact absurd hvS huS
        · right; refine ⟨⟨h, Or.inr (by rw [hh]; exact hvS)⟩, Or.inl ?_⟩
          simp [contractCompl, mapVertex, hh, huS, hvS]
        · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact hvS)⟩, Or.inr ?_⟩
          simp [contractCompl, mapVertex, hh, huS, hvS]
      · have hcut1 : G.IsCutEdge S e₁ := by
          rcases hu with rfl | rfl <;> rcases ht1 with h | h
          · exact absurd h huS
          · exact Or.inr ⟨huS, h⟩
          · exact Or.inl ⟨h, huS⟩
          · exact absurd h huS
        have hcut2 : G.IsCutEdge S e₂ := by
          rcases hv with rfl | rfl <;> rcases ht2 with h | h
          · exact absurd h hvS
          · exact Or.inr ⟨hvS, h⟩
          · exact Or.inl ⟨h, hvS⟩
          · exact absurd h hvS
        exact ⟨none, none,
          (G.contractCompl_incident_none S ⟨e₁, ht1⟩).mpr hcut1,
          (G.contractCompl_incident_none S ⟨e₂, ht2⟩).mpr hcut2, Or.inl rfl⟩
    simp only [φ, ht1, ht2, ↓reduceDIte]
    exact hφ₁ ⟨e₁, ht1⟩ ⟨e₂, ht2⟩ (fun h => hne (congrArg Subtype.val h)) hconf₁
  · have hinSc2 : (G.ends e₂).1 ∉ S ∧ (G.ends e₂).2 ∉ S := ⟨fun h => ht2 (Or.inl h), fun h => ht2 (Or.inr h)⟩
    have hvS : v ∉ S := by rcases hv with rfl | rfl; exact hinSc2.1; exact hinSc2.2
    have ht2c : G.TouchesSet Sᶜ e₂ := Or.inl (Finset.mem_compl.mpr hinSc2.1)
    by_cases hcut1 : G.IsCutEdge S e₁
    · have ht1c : G.TouchesSet Sᶜ e₁ := by
        rcases hcut1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (Finset.mem_compl.mpr h2)
        · exact Or.inl (Finset.mem_compl.mpr h1)
      have hconf₂ : (G.contractCompl Sᶜ).Conflict ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ := by
        by_cases huS : u ∈ S
        · refine ⟨none, some ⟨v, Finset.mem_compl.mpr hvS⟩,
            (G.contractCompl_incident_none Sᶜ ⟨e₁, ht1c⟩).mpr ((G.isCutEdge_compl S e₁).mpr hcut1),
            (G.contractCompl_incident_some Sᶜ ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨e₂, ht2c⟩).mpr hv, ?_⟩
          rcases huv with rfl | ⟨h, hh | hh⟩
          · exact absurd huS hvS
          · right; refine ⟨⟨h, Or.inr (by rw [hh]; exact Finset.mem_compl.mpr hvS)⟩, Or.inl ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
          · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact Finset.mem_compl.mpr hvS)⟩, Or.inr ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
        · refine ⟨some ⟨u, Finset.mem_compl.mpr huS⟩, some ⟨v, Finset.mem_compl.mpr hvS⟩,
            (G.contractCompl_incident_some Sᶜ ⟨u, Finset.mem_compl.mpr huS⟩ ⟨e₁, ht1c⟩).mpr hu,
            (G.contractCompl_incident_some Sᶜ ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨e₂, ht2c⟩).mpr hv, ?_⟩
          rcases huv with rfl | ⟨h, hh | hh⟩
          · exact Or.inl rfl
          · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact Finset.mem_compl.mpr huS)⟩, Or.inl ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
          · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact Finset.mem_compl.mpr hvS)⟩, Or.inr ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
      simp only [φ, ht1, ht2, ↓reduceDIte]
      rw [hφ_cut_eq e₁ hcut1 ht1 ht1c]
      intro heq
      exact hφ₂ ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ (fun h => hne (congrArg Subtype.val h)) hconf₂ (hlift_inj heq)
    · have hinS1 : (G.ends e₁).1 ∈ S ∧ (G.ends e₁).2 ∈ S := by
        rcases ht1 with h1 | h2
        · refine ⟨h1, ?_⟩; by_contra h2; exact hcut1 (Or.inl ⟨h1, h2⟩)
        · refine ⟨?_, h2⟩; by_contra h1; exact hcut1 (Or.inr ⟨h1, h2⟩)
      have huS : u ∈ S := by rcases hu with rfl | rfl; exact hinS1.1; exact hinS1.2
      rcases huv with rfl | ⟨h, hh⟩
      · exact absurd huS hvS
      · have hcut_h : G.IsCutEdge S h := by
          rcases hh with hh | hh
          · exact Or.inl (by rw [hh]; exact ⟨huS, hvS⟩)
          · exact Or.inr (by rw [hh]; exact ⟨hvS, huS⟩)
        have hinc_u : G.Incident u h := by rcases hh with hh | hh <;> simp [Incident, hh]
        have hinc_v : G.Incident v h := by rcases hh with hh | hh <;> simp [Incident, hh]
        let idx := eCut.symm ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut_h⟩⟩
        have hh_eq : (eCut idx).val = h := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hinc1 : G.Incident (a idx).val e₁ := (ha_eq idx u huS (hh_eq.symm ▸ hinc_u)) ▸ hu
        have hinc2 : G.Incident (b idx).val e₂ := (hb_eq idx v hvS (hh_eq.symm ▸ hinc_v)) ▸ hv
        have hc1 := hval₁ idx ⟨e₁, ht1⟩ hinS1 hinc1
        have hc2 := hval₂ idx ⟨e₂, ht2c⟩ hinSc2 hinc2
        have hne_π := hπ idx ⟨e₁, ht1⟩ ⟨e₂, ht2c⟩ hinS1 hinc1 hinSc2 hinc2
        simp only [φ, ht1, ht2, ↓reduceDIte]
        intro heq
        have hnotlt : ¬ (φ₂ ⟨e₂, ht2c⟩).val < t := by omega
        dsimp [lift] at heq
        rw [dite_eq_right hnotlt] at heq
        apply hne_π
        apply Fin.ext
        have := congrArg Fin.val heq
        dsimp only [t] at this ⊢
        omega
  · have hinSc1 : (G.ends e₁).1 ∉ S ∧ (G.ends e₁).2 ∉ S := ⟨fun h => ht1 (Or.inl h), fun h => ht1 (Or.inr h)⟩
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
          rcases huv with rfl | ⟨h, hh | hh⟩
          · exact absurd hvS huS
          · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact Finset.mem_compl.mpr huS)⟩, Or.inl ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
          · right; refine ⟨⟨h, Or.inr (by rw [hh]; exact Finset.mem_compl.mpr huS)⟩, Or.inr ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
        · refine ⟨some ⟨u, Finset.mem_compl.mpr huS⟩, some ⟨v, Finset.mem_compl.mpr hvS⟩,
            (G.contractCompl_incident_some Sᶜ ⟨u, Finset.mem_compl.mpr huS⟩ ⟨e₁, ht1c⟩).mpr hu,
            (G.contractCompl_incident_some Sᶜ ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨e₂, ht2c⟩).mpr hv, ?_⟩
          rcases huv with rfl | ⟨h, hh | hh⟩
          · exact Or.inl rfl
          · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact Finset.mem_compl.mpr huS)⟩, Or.inl ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
          · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact Finset.mem_compl.mpr hvS)⟩, Or.inr ?_⟩
            simp [contractCompl, mapVertex, hh, huS, hvS]
      simp only [φ, ht1, ht2, ↓reduceDIte]
      rw [hφ_cut_eq e₂ hcut2 ht2 ht2c]
      intro heq
      exact hφ₂ ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ (fun h => hne (congrArg Subtype.val h)) hconf₂ (hlift_inj heq)
    · have hinS2 : (G.ends e₂).1 ∈ S ∧ (G.ends e₂).2 ∈ S := by
        rcases ht2 with h1 | h2
        · refine ⟨h1, ?_⟩; by_contra h2; exact hcut2 (Or.inl ⟨h1, h2⟩)
        · refine ⟨?_, h2⟩; by_contra h1; exact hcut2 (Or.inr ⟨h1, h2⟩)
      have hvS : v ∈ S := by rcases hv with rfl | rfl; exact hinS2.1; exact hinS2.2
      rcases huv with rfl | ⟨h, hh⟩
      · exact absurd hvS huS
      · have hcut_h : G.IsCutEdge S h := by
          rcases hh with hh | hh
          · exact Or.inr (by rw [hh]; exact ⟨huS, hvS⟩)
          · exact Or.inl (by rw [hh]; exact ⟨hvS, huS⟩)
        have hinc_u : G.Incident u h := by rcases hh with hh | hh <;> simp [Incident, hh]
        have hinc_v : G.Incident v h := by rcases hh with hh | hh <;> simp [Incident, hh]
        let idx := eCut.symm ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut_h⟩⟩
        have hh_eq : (eCut idx).val = h := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hinc2 : G.Incident (a idx).val e₂ := (ha_eq idx v hvS (hh_eq.symm ▸ hinc_v)) ▸ hv
        have hinc1 : G.Incident (b idx).val e₁ := (hb_eq idx u huS (hh_eq.symm ▸ hinc_u)) ▸ hu
        have hc2 := hval₁ idx ⟨e₂, ht2⟩ hinS2 hinc2
        have hc1 := hval₂ idx ⟨e₁, ht1c⟩ hinSc1 hinc1
        have hne_π := hπ idx ⟨e₂, ht2⟩ ⟨e₁, ht1c⟩ hinS2 hinc2 hinSc1 hinc1
        simp only [φ, ht1, ht2, ↓reduceDIte]
        intro heq
        have hnotlt : ¬ (φ₂ ⟨e₁, ht1c⟩).val < t := by omega
        dsimp [lift] at heq
        rw [dite_eq_right hnotlt] at heq
        apply hne_π
        apply Fin.ext
        have := congrArg Fin.val heq
        dsimp only [t] at this ⊢
        omega
  · have hinSc1 : (G.ends e₁).1 ∉ S ∧ (G.ends e₁).2 ∉ S := ⟨fun h => ht1 (Or.inl h), fun h => ht1 (Or.inr h)⟩
    have hinSc2 : (G.ends e₂).1 ∉ S ∧ (G.ends e₂).2 ∉ S := ⟨fun h => ht2 (Or.inl h), fun h => ht2 (Or.inr h)⟩
    have huS : u ∉ S := by rcases hu with rfl | rfl; exact hinSc1.1; exact hinSc1.2
    have hvS : v ∉ S := by rcases hv with rfl | rfl; exact hinSc2.1; exact hinSc2.2
    have ht1c : G.TouchesSet Sᶜ e₁ := Or.inl (Finset.mem_compl.mpr hinSc1.1)
    have ht2c : G.TouchesSet Sᶜ e₂ := Or.inl (Finset.mem_compl.mpr hinSc2.1)
    have hconf₂ : (G.contractCompl Sᶜ).Conflict ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ := by
      refine ⟨some ⟨u, Finset.mem_compl.mpr huS⟩, some ⟨v, Finset.mem_compl.mpr hvS⟩,
        (G.contractCompl_incident_some Sᶜ ⟨u, Finset.mem_compl.mpr huS⟩ ⟨e₁, ht1c⟩).mpr hu,
        (G.contractCompl_incident_some Sᶜ ⟨v, Finset.mem_compl.mpr hvS⟩ ⟨e₂, ht2c⟩).mpr hv, ?_⟩
      rcases huv with rfl | ⟨h, hh | hh⟩
      · exact Or.inl rfl
      · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact Finset.mem_compl.mpr huS)⟩, Or.inl ?_⟩
        simp [contractCompl, mapVertex, hh, huS, hvS]
      · right; refine ⟨⟨h, Or.inl (by rw [hh]; exact Finset.mem_compl.mpr hvS)⟩, Or.inr ?_⟩
        simp [contractCompl, mapVertex, hh, huS, hvS]
    simp only [φ, ht1, ht2, ↓reduceDIte]
    intro heq
    exact hφ₂ ⟨e₁, ht1c⟩ ⟨e₂, ht2c⟩ (fun h => hne (congrArg Subtype.val h)) hconf₂ (hlift_inj heq)

/--
**Master Extremal Gluing Theorem at `k ≥ Δ * t + Δ - 2`:**
Let `G` be a finite loopless multigraph with `Δ(G) ≤ Δ` (`Δ ≥ 2`), let `S ⊆ V` have cut size
`t = |E(S, Sᶜ)| ≥ 1`, and suppose `k ≥ (Δ - 1) * (t + 1) + t - 1` (i.e., `k ≥ Δ * t + Δ - 2`).
If `G / Sᶜ` and `G / S` both admit strong `k`-edge-colorings, then either `G` admits a strong
`k`-edge-coloring, OR all of the following rigid structural conditions hold simultaneously:
1. Every endpoint of every cut edge has exact degree `Δ` in `G`.
2. `E(S, Sᶜ)` is a matching cut (no two distinct cut edges share an endpoint).
3. If `G` is simple and `Δ ≥ 3`, then `E(S, Sᶜ)` is an **induced matching** in `G`.
4. Either no two distinct cut endpoints in `S` have a common neighbor inside `S`,
   or no two distinct cut endpoints in `Sᶜ` have a common neighbor inside `Sᶜ`.
-/
theorem gluing_strong_coloring_extremal
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {Δ k : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔ : G.MaxDegreeLe Δ)
    (ht_pos : 1 ≤ (G.edgeCut S).card)
    (hk : (Δ - 1) * ((G.edgeCut S).card + 1) + (G.edgeCut S).card - 1 ≤ k)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k ∨
    ((∀ e ∈ G.edgeCut S, ∀ v : V, G.Incident v e → G.degree v = Δ) ∧
     IsMatchingCut G S ∧
     (G.IsSimple → 3 ≤ Δ → IsInducedMatchingCut G S) ∧
     ((∀ e₁ ∈ G.edgeCut S, ∀ e₂ ∈ G.edgeCut S, e₁ ≠ e₂ →
        ∀ u₁ ∈ S, ∀ u₂ ∈ S, G.Incident u₁ e₁ → G.Incident u₂ e₂ → ¬ HasCommonNeighborIn G S u₁ u₂) ∨
      (∀ e₁ ∈ G.edgeCut S, ∀ e₂ ∈ G.edgeCut S, e₁ ≠ e₂ →
        ∀ v₁ ∈ Sᶜ, ∀ v₂ ∈ Sᶜ, G.Incident v₁ e₁ → G.Incident v₂ e₂ → ¬ HasCommonNeighborIn G Sᶜ v₁ v₂))) := by
  let t := (G.edgeCut S).card
  by_cases hk_gen : (Δ - 1) * (t + 1) + t ≤ k
  · exact Or.inl (gluing_strong_coloring_general G S hΔ hk_gen h1 h2)
  have hk_eq : k = (Δ - 1) * (t + 1) + t - 1 := by dsimp [t] at hk_gen ⊢; omega
  have hΔ1 : 1 ≤ Δ - 1 := by omega
  have h1_prod : 1 ≤ (Δ - 1) * (t + 1) := Nat.mul_le_mul hΔ1 (Nat.le_add_left 1 t)
  have htk : t ≤ k := by omega
  have hM_eq : k - t = (Δ - 1) * (t + 1) - 1 := by omega
  obtain ⟨φ₁₀, hφ₁₀⟩ := h1
  obtain ⟨φ₂₀, hφ₂₀⟩ := h2
  let eCut : Fin t ≃ { e : E // e ∈ G.edgeCut S } :=
    (Fintype.equivFinOfCardEq (by simp [t])).symm
  have hcut_touches_S : ∀ i : Fin t, G.TouchesSet S (eCut i).val := by
    intro i
    rcases (Finset.mem_filter.mp (eCut i).property).2 with ⟨h1', _⟩ | ⟨_, h2'⟩
    · exact Or.inl h1'
    · exact Or.inr h2'
  have hcut_touches_Sc : ∀ i : Fin t, G.TouchesSet Sᶜ (eCut i).val := by
    intro i
    rcases (Finset.mem_filter.mp (eCut i).property).2 with ⟨_, h2'⟩ | ⟨h1', _⟩
    · exact Or.inr (Finset.mem_compl.mpr h2')
    · exact Or.inl (Finset.mem_compl.mpr h1')
  let c₁ : Fin t → ContractEdge G S := fun i => ⟨(eCut i).val, hcut_touches_S i⟩
  let c₂ : Fin t → ContractEdge G Sᶜ := fun i => ⟨(eCut i).val, hcut_touches_Sc i⟩
  have hinj₁ : Function.Injective (φ₁₀ ∘ c₁) := by
    intro i j hij; by_contra hne
    have hcne : c₁ i ≠ c₁ j := fun h => hne (eCut.injective (Subtype.ext (congrArg (Subtype.val : ContractEdge G S → E) h)))
    exact hφ₁₀ (c₁ i) (c₁ j) hcne
      ⟨none, none,
        (G.contractCompl_incident_none S (c₁ i)).mpr (Finset.mem_filter.mp (eCut i).property).2,
        (G.contractCompl_incident_none S (c₁ j)).mpr (Finset.mem_filter.mp (eCut j).property).2,
        Or.inl rfl⟩ hij
  have hinj₂ : Function.Injective (φ₂₀ ∘ c₂) := by
    intro i j hij; by_contra hne
    have hcne : c₂ i ≠ c₂ j := fun h => hne (eCut.injective (Subtype.ext (congrArg (Subtype.val : ContractEdge G Sᶜ → E) h)))
    exact hφ₂₀ (c₂ i) (c₂ j) hcne
      ⟨none, none,
        (G.contractCompl_incident_none Sᶜ (c₂ i)).mpr
          ((G.isCutEdge_compl S _).mpr (Finset.mem_filter.mp (eCut i).property).2),
        (G.contractCompl_incident_none Sᶜ (c₂ j)).mpr
          ((G.isCutEdge_compl S _).mpr (Finset.mem_filter.mp (eCut j).property).2),
        Or.inl rfl⟩ hij
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_align htk (φ₁₀ ∘ c₁) hinj₁
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_align htk (φ₂₀ ∘ c₂) hinj₂
  let φ₁ : ContractEdge G S → Fin k := σ₁ ∘ φ₁₀
  let φ₂ : ContractEdge G Sᶜ → Fin k := σ₂ ∘ φ₂₀
  have hφ₁ : (G.contractCompl S).IsStrongColoring φ₁ :=
    (G.contractCompl S).isStrongColoring_comp_perm hφ₁₀ σ₁
  have hφ₂ : (G.contractCompl Sᶜ).IsStrongColoring φ₂ :=
    (G.contractCompl Sᶜ).isStrongColoring_comp_perm hφ₂₀ σ₂
  let a : Fin t → { v : V // v ∈ S } := fun i =>
    if h : (G.ends (eCut i).val).1 ∈ S then ⟨(G.ends (eCut i).val).1, h⟩
    else ⟨(G.ends (eCut i).val).2, by
      rcases (Finset.mem_filter.mp (eCut i).property).2 with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact absurd h1' h
      · exact h2'⟩
  let b : Fin t → { v : V // v ∈ Sᶜ } := fun i =>
    if h : (G.ends (eCut i).val).1 ∈ Sᶜ then ⟨(G.ends (eCut i).val).1, h⟩
    else ⟨(G.ends (eCut i).val).2, by
      rcases (Finset.mem_filter.mp (eCut i).property).2 with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact Finset.mem_compl.mpr h2'
      · exact absurd (Finset.mem_compl.mpr h1') h⟩
  have ha_inc : ∀ i : Fin t, G.Incident (a i).val (eCut i).val := by
    intro i; dsimp [a, Incident]; split_ifs <;> simp
  have hb_inc : ∀ i : Fin t, G.Incident (b i).val (eCut i).val := by
    intro i; dsimp [b, Incident]; split_ifs <;> simp
  have ha_eq : ∀ (i : Fin t) (u : V), u ∈ S → G.Incident u (eCut i).val → u = (a i).val := by
    intro i u hu hinc
    have hcut := (Finset.mem_filter.mp (eCut i).property).2
    dsimp [a]
    rcases hcut with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · simp only [h1', ↓reduceDIte]
      rcases hinc with rfl | rfl
      · rfl
      · exact absurd hu h2'
    · simp only [h1', ↓reduceDIte]
      rcases hinc with rfl | rfl
      · exact absurd hu h1'
      · rfl
  have hb_eq : ∀ (i : Fin t) (v : V), v ∉ S → G.Incident v (eCut i).val → v = (b i).val := by
    intro i v hv hinc
    have hcut := (Finset.mem_filter.mp (eCut i).property).2
    dsimp [b]
    rcases hcut with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have h1c : (G.ends (eCut i).val).1 ∉ Sᶜ := by simp [h1']
      simp only [h1c, ↓reduceDIte]
      rcases hinc with rfl | rfl
      · exact absurd h1' hv
      · rfl
    · have h1c : (G.ends (eCut i).val).1 ∈ Sᶜ := Finset.mem_compl.mpr h1'
      simp only [h1c, ↓reduceDIte]
      rcases hinc with rfl | rfl
      · rfl
      · exact absurd h2' hv
  let InS (e : E) : Prop := (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S
  let InSc (e : E) : Prop := (G.ends e).1 ∉ S ∧ (G.ends e).2 ∉ S
  have hval₁ : ∀ (i : Fin t) (e : ContractEdge G S),
      InS e.val → G.Incident (a i).val e.val → t ≤ (φ₁ e).val := by
    intro i e hinS hinc; by_contra hlt; push Not at hlt
    let r : Fin t := ⟨(φ₁ e).val, hlt⟩
    have hne : e ≠ c₁ r := by
      intro h; have hcut : G.IsCutEdge S e.val := by rw [h]; exact (Finset.mem_filter.mp (eCut r).property).2
      rcases hcut with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact h2' hinS.2
      · exact h1' hinS.1
    have hconf : (G.contractCompl S).Conflict e (c₁ r) := by
      refine ⟨some (a i), none, (G.contractCompl_incident_some S (a i) e).mpr hinc,
        (G.contractCompl_incident_none S (c₁ r)).mpr (Finset.mem_filter.mp (eCut r).property).2,
        Or.inr ?_⟩
      rw [(G.contractCompl S).adj_iff_exists_incident_ne]
      exact ⟨by simp, c₁ i, (G.contractCompl_incident_some S (a i) (c₁ i)).mpr (ha_inc i),
        (G.contractCompl_incident_none S (c₁ i)).mpr (Finset.mem_filter.mp (eCut i).property).2⟩
    have hcol_ne := hφ₁ e (c₁ r) hne hconf
    have hcr : φ₁ (c₁ r) = ⟨r.val, by omega⟩ := hσ₁ r
    rw [hcr] at hcol_ne; exact hcol_ne (Fin.ext rfl)
  have hval₂ : ∀ (i : Fin t) (e : ContractEdge G Sᶜ),
      InSc e.val → G.Incident (b i).val e.val → t ≤ (φ₂ e).val := by
    intro i e hinSc hinc; by_contra hlt; push Not at hlt
    let r : Fin t := ⟨(φ₂ e).val, hlt⟩
    have hne : e ≠ c₂ r := by
      intro h; have hcut : G.IsCutEdge S e.val := by rw [h]; exact (Finset.mem_filter.mp (eCut r).property).2
      rcases hcut with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hinSc.1 h1'
      · exact hinSc.2 h2'
    have hconf : (G.contractCompl Sᶜ).Conflict e (c₂ r) := by
      refine ⟨some (b i), none, (G.contractCompl_incident_some Sᶜ (b i) e).mpr hinc,
        (G.contractCompl_incident_none Sᶜ (c₂ r)).mpr
          ((G.isCutEdge_compl S _).mpr (Finset.mem_filter.mp (eCut r).property).2),
        Or.inr ?_⟩
      rw [(G.contractCompl Sᶜ).adj_iff_exists_incident_ne]
      exact ⟨by simp, c₂ i, (G.contractCompl_incident_some Sᶜ (b i) (c₂ i)).mpr (hb_inc i),
        (G.contractCompl_incident_none Sᶜ (c₂ i)).mpr
          ((G.isCutEdge_compl S _).mpr (Finset.mem_filter.mp (eCut i).property).2)⟩
    have hcol_ne := hφ₂ e (c₂ r) hne hconf
    have hcr : φ₂ (c₂ r) = ⟨r.val, by omega⟩ := hσ₂ r
    rw [hcr] at hcol_ne; exact hcol_ne (Fin.ext rfl)
  let incA : Fin t → Finset (ContractEdge G S) := fun i =>
    Finset.univ.filter (fun e => InS e.val ∧ G.Incident (a i).val e.val)
  let incB : Fin t → Finset (ContractEdge G Sᶜ) := fun i =>
    Finset.univ.filter (fun e => InSc e.val ∧ G.Incident (b i).val e.val)
  have hincA_card_deg : ∀ i : Fin t, (incA i).card ≤ G.degree (a i).val - 1 := by
    intro i
    let Einc := Finset.univ.filter (fun e : E => G.Incident (a i).val e)
    have hcut_in : (eCut i).val ∈ Einc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_inc i⟩
    have hsub : (incA i).image Subtype.val ⊆ Einc.erase (eCut i).val := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have ⟨hinS, hinc⟩ := (Finset.mem_filter.mp he').2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩
      intro heq
      have hcut : G.IsCutEdge S e'.val := heq ▸ (Finset.mem_filter.mp (eCut i).property).2
      rcases hcut with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact h2' hinS.2
      · exact h1' hinS.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hcut_in] at hle
    exact hle
  have hincB_card_deg : ∀ i : Fin t, (incB i).card ≤ G.degree (b i).val - 1 := by
    intro i
    let Einc := Finset.univ.filter (fun e : E => G.Incident (b i).val e)
    have hcut_in : (eCut i).val ∈ Einc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_inc i⟩
    have hsub : (incB i).image Subtype.val ⊆ Einc.erase (eCut i).val := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have ⟨hinSc, hinc⟩ := (Finset.mem_filter.mp he').2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩
      intro heq
      have hcut : G.IsCutEdge S e'.val := heq ▸ (Finset.mem_filter.mp (eCut i).property).2
      rcases hcut with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hinSc.1 h1'
      · exact hinSc.2 h2'
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hcut_in] at hle
    exact hle
  have hincA_two_cuts : ∀ i j : Fin t, i ≠ j → a i = a j → (incA i).card ≤ Δ - 2 := by
    intro i j hij haeq
    let Einc := Finset.univ.filter (fun e : E => G.Incident (a i).val e)
    have hdeg : Einc.card ≤ Δ := hΔ (a i).val
    have hi_in : (eCut i).val ∈ Einc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_inc i⟩
    have hj_ne : (eCut j).val ≠ (eCut i).val := fun h => hij (eCut.injective (Subtype.ext h)).symm
    have hj_in : (eCut j).val ∈ Einc.erase (eCut i).val :=
      Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haeq ▸ ha_inc j⟩⟩
    have hsub : (incA i).image Subtype.val ⊆ (Einc.erase (eCut i).val).erase (eCut j).val := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have ⟨hinS, hinc⟩ := (Finset.mem_filter.mp he').2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩⟩
      · intro heq; have hcut : G.IsCutEdge S e'.val := heq ▸ (Finset.mem_filter.mp (eCut j).property).2
        rcases hcut with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact h2' hinS.2
        · exact h1' hinS.1
      · intro heq; have hcut : G.IsCutEdge S e'.val := heq ▸ (Finset.mem_filter.mp (eCut i).property).2
        rcases hcut with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact h2' hinS.2
        · exact h1' hinS.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem hi_in] at hle
    omega
  have hincB_two_cuts : ∀ i j : Fin t, i ≠ j → b i = b j → (incB i).card ≤ Δ - 2 := by
    intro i j hij hbeq
    let Einc := Finset.univ.filter (fun e : E => G.Incident (b i).val e)
    have hdeg : Einc.card ≤ Δ := hΔ (b i).val
    have hi_in : (eCut i).val ∈ Einc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_inc i⟩
    have hj_ne : (eCut j).val ≠ (eCut i).val := fun h => hij (eCut.injective (Subtype.ext h)).symm
    have hj_in : (eCut j).val ∈ Einc.erase (eCut i).val :=
      Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbeq ▸ hb_inc j⟩⟩
    have hsub : (incB i).image Subtype.val ⊆ (Einc.erase (eCut i).val).erase (eCut j).val := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have ⟨hinSc, hinc⟩ := (Finset.mem_filter.mp he').2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩⟩
      · intro heq; have hcut : G.IsCutEdge S e'.val := heq ▸ (Finset.mem_filter.mp (eCut j).property).2
        rcases hcut with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact hinSc.1 h1'
        · exact hinSc.2 h2'
      · intro heq; have hcut : G.IsCutEdge S e'.val := heq ▸ (Finset.mem_filter.mp (eCut i).property).2
        rcases hcut with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact hinSc.1 h1'
        · exact hinSc.2 h2'
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem hi_in] at hle
    omega
  set M := (Δ - 1) * (t + 1) - 1
  let A : Fin t → Finset (Fin M) := fun i =>
    (incA i).attach.image (fun e =>
      ⟨(φ₁ e.val).val - t, by
        have hmem := (Finset.mem_filter.mp e.property).2
        have hge := hval₁ i e.val hmem.1 hmem.2
        have hlt := (φ₁ e.val).isLt
        omega⟩)
  let B : Fin t → Finset (Fin M) := fun i =>
    (incB i).attach.image (fun e =>
      ⟨(φ₂ e.val).val - t, by
        have hmem := (Finset.mem_filter.mp e.property).2
        have hge := hval₂ i e.val hmem.1 hmem.2
        have hlt := (φ₂ e.val).isLt
        omega⟩)
  have hA_le_inc : ∀ i, (A i).card ≤ (incA i).card := fun i => by
    calc (A i).card ≤ (incA i).attach.card := Finset.card_image_le
      _ = (incA i).card := Finset.card_attach
  have hB_le_inc : ∀ i, (B i).card ≤ (incB i).card := fun i => by
    calc (B i).card ≤ (incB i).attach.card := Finset.card_image_le
      _ = (incB i).card := Finset.card_attach
  have hA_card : ∀ i, (A i).card ≤ Δ - 1 := fun i => by
    have := hincA_card_deg i; have := hΔ (a i).val; have := hA_le_inc i; omega
  have hB_card : ∀ i, (B i).card ≤ Δ - 1 := fun i => by
    have := hincB_card_deg i; have := hΔ (b i).val; have := hB_le_inc i; omega
  rcases hall_gluing_perm_or_extremal (d := Δ - 1) (t := t) (by omega) ht_pos A B hA_card hB_card with
    ⟨πM, hπM⟩ | ⟨hcards, hAB_ext⟩
  · left
    let eM : Fin (k - t) ≃ Fin M := finCongr hM_eq
    let π : Equiv.Perm (Fin (k - t)) := (eM.trans πM).trans eM.symm
    refine assemble_glued_coloring G S htk eCut φ₁ hφ₁ φ₂ hφ₂
      (fun i h1 => by
        have hc : (⟨(eCut i).val, h1⟩ : ContractEdge G S) = c₁ i := Subtype.ext rfl
        rw [hc]; exact hσ₁ i)
      (fun i h2 => by
        have hc : (⟨(eCut i).val, h2⟩ : ContractEdge G Sᶜ) = c₂ i := Subtype.ext rfl
        rw [hc]; exact hσ₂ i)
      a b ha_eq hb_eq hval₁ hval₂ π ?_
    intro i e₁ e₂ hinS1 hinc1 hinSc2 hinc2 heq
    have hmemA : (⟨(φ₁ e₁).val - t, by have := hval₁ i e₁ hinS1 hinc1; have := (φ₁ e₁).isLt; omega⟩ : Fin M) ∈ A i :=
      Finset.mem_image.mpr ⟨⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hinS1, hinc1⟩⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hmemB : (⟨(φ₂ e₂).val - t, by have := hval₂ i e₂ hinSc2 hinc2; have := (φ₂ e₂).isLt; omega⟩ : Fin M) ∈ B i :=
      Finset.mem_image.mpr ⟨⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hinSc2, hinc2⟩⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hnotA := hπM i _ hmemB
    have hval_eq := congrArg Fin.val heq
    dsimp [π, eM] at hval_eq
    exact hnotA (by convert hmemA using 1; exact Fin.ext hval_eq)
  · right
    have hdeg_cut : ∀ e ∈ G.edgeCut S, ∀ v : V, G.Incident v e → G.degree v = Δ := by
      intro e he v hv
      let i := eCut.symm ⟨e, he⟩
      have hei : (eCut i).val = e := congrArg Subtype.val (eCut.apply_symm_apply _)
      by_cases hvS : v ∈ S
      · have hva : v = (a i).val := ha_eq i v hvS (hei.symm ▸ hv)
        rw [hva]; have := (hcards i).1; have := hA_le_inc i; have := hincA_card_deg i; have := hΔ (a i).val; omega
      · have hvb : v = (b i).val := hb_eq i v hvS (hei.symm ▸ hv)
        rw [hvb]; have := (hcards i).2; have := hB_le_inc i; have := hincB_card_deg i; have := hΔ (b i).val; omega
    have ha_inj : Function.Injective a := by
      intro i j haeq; by_contra hij
      have := (hcards i).1; have := hA_le_inc i; have := hincA_two_cuts i j hij haeq; omega
    have hb_inj : Function.Injective b := by
      intro i j hbeq; by_contra hij
      have := (hcards i).2; have := hB_le_inc i; have := hincB_two_cuts i j hij hbeq; omega
    have hmatch : IsMatchingCut G S := by
      intro e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩
      let i := eCut.symm ⟨e₁, he₁⟩
      let j := eCut.symm ⟨e₂, he₂⟩
      have hi_eq : (eCut i).val = e₁ := congrArg Subtype.val (eCut.apply_symm_apply _)
      have hj_eq : (eCut j).val = e₂ := congrArg Subtype.val (eCut.apply_symm_apply _)
      have hij : i ≠ j := fun h => hne (by rw [← hi_eq, ← hj_eq, h])
      by_cases hvS : v ∈ S
      · have h1' := ha_eq i v hvS (hi_eq.symm ▸ hv1)
        have h2' := ha_eq j v hvS (hj_eq.symm ▸ hv2)
        exact hij (ha_inj (Subtype.ext (h1'.symm.trans h2')))
      · have h1' := hb_eq i v hvS (hi_eq.symm ▸ hv1)
        have h2' := hb_eq j v hvS (hj_eq.symm ▸ hv2)
        exact hij (hb_inj (Subtype.ext (h1'.symm.trans h2')))
    have hadj_A_not_disj : ∀ i j : Fin t, i ≠ j → G.Adj (a i).val (a j).val → ¬ Disjoint (A i) (A j) := by
      intro i j _ hadj hdisj
      obtain ⟨f, hf⟩ := hadj
      have hfinS : InS f := by
        rcases hf with hf | hf <;> (dsimp [InS]; rw [hf]; exact ⟨(a _).property, (a _).property⟩)
      have hft : G.TouchesSet S f := Or.inl hfinS.1
      have hfi : G.Incident (a i).val f := by rcases hf with hf | hf <;> simp [Incident, hf]
      have hfj : G.Incident (a j).val f := by rcases hf with hf | hf <;> simp [Incident, hf]
      let cf : Fin M := ⟨(φ₁ ⟨f, hft⟩).val - t, by
        have := hval₁ i ⟨f, hft⟩ hfinS hfi; have := (φ₁ ⟨f, hft⟩).isLt; omega⟩
      have hmi : cf ∈ A i := Finset.mem_image.mpr
        ⟨⟨⟨f, hft⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hfinS, hfi⟩⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hmj : cf ∈ A j := Finset.mem_image.mpr
        ⟨⟨⟨f, hft⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hfinS, hfj⟩⟩⟩, Finset.mem_attach _ _, rfl⟩
      exact Finset.disjoint_left.mp hdisj hmi hmj
    have hadj_B_not_disj : ∀ i j : Fin t, i ≠ j → G.Adj (b i).val (b j).val → ¬ Disjoint (B i) (B j) := by
      intro i j _ hadj hdisj
      obtain ⟨f, hf⟩ := hadj
      have hfinSc : InSc f := by
        rcases hf with hf | hf
        · dsimp [InSc]; rw [hf]; exact ⟨Finset.mem_compl.mp (b i).property, Finset.mem_compl.mp (b j).property⟩
        · dsimp [InSc]; rw [hf]; exact ⟨Finset.mem_compl.mp (b j).property, Finset.mem_compl.mp (b i).property⟩
      have hft : G.TouchesSet Sᶜ f := Or.inl (Finset.mem_compl.mpr hfinSc.1)
      have hfi : G.Incident (b i).val f := by rcases hf with hf | hf <;> simp [Incident, hf]
      have hfj : G.Incident (b j).val f := by rcases hf with hf | hf <;> simp [Incident, hf]
      let cf : Fin M := ⟨(φ₂ ⟨f, hft⟩).val - t, by
        have := hval₂ i ⟨f, hft⟩ hfinSc hfi; have := (φ₂ ⟨f, hft⟩).isLt; omega⟩
      have hmi : cf ∈ B i := Finset.mem_image.mpr
        ⟨⟨⟨f, hft⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hfinSc, hfi⟩⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hmj : cf ∈ B j := Finset.mem_image.mpr
        ⟨⟨⟨f, hft⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hfinSc, hfj⟩⟩⟩, Finset.mem_attach _ _, rfl⟩
      exact Finset.disjoint_left.mp hdisj hmi hmj
    -- In a simple graph with Δ ≥ 3, adjacency a i ~ a j forbids A i = A j (and b i ~ b j forbids B i = B j).
    have hadj_A_ne_simple : ∀ i j : Fin t, i ≠ j → G.IsSimple → 3 ≤ Δ →
        G.Adj (a i).val (a j).val → A i ≠ A j := by
      intro i j hij hsimp hΔ3 hadj hAeq
      obtain ⟨f, hf⟩ := hadj
      have hfinS : InS f := by
        rcases hf with hf | hf <;> (dsimp [InS]; rw [hf]; exact ⟨(a _).property, (a _).property⟩)
      have hft : G.TouchesSet S f := Or.inl hfinS.1
      have hfi : G.Incident (a i).val f := by rcases hf with hf | hf <;> simp [Incident, hf]
      have hfj : G.Incident (a j).val f := by rcases hf with hf | hf <;> simp [Incident, hf]
      let cf : Fin M := ⟨(φ₁ ⟨f, hft⟩).val - t, by
        have := hval₁ i ⟨f, hft⟩ hfinS hfi; have := (φ₁ ⟨f, hft⟩).isLt; omega⟩
      have hcard_er : 1 ≤ ((A i).erase cf).card := by
        have h1' := (hcards i).1
        by_cases hmem : cf ∈ A i
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨c, hc_er⟩ := Finset.card_pos.mp (by omega : 0 < ((A i).erase cf).card)
      have hc_ne : c ≠ cf := (Finset.mem_erase.mp hc_er).1
      have hc_i : c ∈ A i := (Finset.mem_erase.mp hc_er).2
      have hc_j : c ∈ A j := hAeq ▸ hc_i
      obtain ⟨⟨e1, he1p⟩, _, he1_eq⟩ := Finset.mem_image.mp hc_i
      obtain ⟨⟨e2, he2p⟩, _, he2_eq⟩ := Finset.mem_image.mp hc_j
      have ⟨he1S, he1i⟩ := (Finset.mem_filter.mp he1p).2
      have ⟨he2S, he2j⟩ := (Finset.mem_filter.mp he2p).2
      have hφ_eq : φ₁ e1 = φ₁ e2 := by
        have h1v := congrArg Fin.val he1_eq; have h2v := congrArg Fin.val he2_eq
        have hge1 := hval₁ i e1 he1S he1i; have hge2 := hval₁ j e2 he2S he2j
        dsimp at h1v h2v; exact Fin.ext (by omega)
      have he1_ne_f : e1.val ≠ f := by
        intro h
        have he1f : e1 = ⟨f, hft⟩ := Subtype.ext h
        apply hc_ne; rw [← he1_eq]; apply Fin.ext; dsimp [cf]; rw [he1f]
      have he1_ne_e2 : e1 ≠ e2 := by
        intro heq
        have he1j : G.Incident (a j).val e1.val := heq ▸ he2j
        have hai_ne_aj : (a i).val ≠ (a j).val := fun h => hij (ha_inj (Subtype.ext h))
        -- Both e1.val and f join (a i).val and (a j).val, contradicting simplicity!
        have hpar : G.IsParallel e1.val f := by
          refine ⟨he1_ne_f, ?_⟩
          rcases he1i with h1a | h1a <;> rcases he1j with h1b | h1b
          · exact absurd (h1a.trans h1b.symm) hai_ne_aj
          · rcases hf with hf | hf
            · left; exact Prod.ext (h1a.symm.trans (congrArg Prod.fst hf).symm)
                (h1b.symm.trans (congrArg Prod.snd hf).symm)
            · right; exact Prod.ext (h1a.symm.trans (congrArg Prod.snd hf).symm)
                (h1b.symm.trans (congrArg Prod.fst hf).symm)
          · rcases hf with hf | hf
            · right; exact Prod.ext (h1b.symm.trans (congrArg Prod.snd hf).symm)
                (h1a.symm.trans (congrArg Prod.fst hf).symm)
            · left; exact Prod.ext (h1b.symm.trans (congrArg Prod.fst hf).symm)
                (h1a.symm.trans (congrArg Prod.snd hf).symm)
          · exact absurd (h1a.trans h1b.symm) hai_ne_aj
        exact hsimp e1.val f hpar
      have hconf : (G.contractCompl S).Conflict e1 e2 := by
        refine ⟨some (a i), some (a j),
          (G.contractCompl_incident_some S (a i) e1).mpr he1i,
          (G.contractCompl_incident_some S (a j) e2).mpr he2j, Or.inr ?_⟩
        rcases hf with hf | hf
        · refine ⟨⟨f, hft⟩, Or.inl ?_⟩; simp [contractCompl, mapVertex, hf]
        · refine ⟨⟨f, hft⟩, Or.inr ?_⟩; simp [contractCompl, mapVertex, hf]
      exact hφ₁ e1 e2 he1_ne_e2 hconf hφ_eq
    have hadj_B_ne_simple : ∀ i j : Fin t, i ≠ j → G.IsSimple → 3 ≤ Δ →
        G.Adj (b i).val (b j).val → B i ≠ B j := by
      intro i j hij hsimp hΔ3 hadj hBeq
      obtain ⟨f, hf⟩ := hadj
      have hfinSc : InSc f := by
        rcases hf with hf | hf
        · dsimp [InSc]; rw [hf]; exact ⟨Finset.mem_compl.mp (b i).property, Finset.mem_compl.mp (b j).property⟩
        · dsimp [InSc]; rw [hf]; exact ⟨Finset.mem_compl.mp (b j).property, Finset.mem_compl.mp (b i).property⟩
      have hft : G.TouchesSet Sᶜ f := Or.inl (Finset.mem_compl.mpr hfinSc.1)
      have hfi : G.Incident (b i).val f := by rcases hf with hf | hf <;> simp [Incident, hf]
      have hfj : G.Incident (b j).val f := by rcases hf with hf | hf <;> simp [Incident, hf]
      let cf : Fin M := ⟨(φ₂ ⟨f, hft⟩).val - t, by
        have := hval₂ i ⟨f, hft⟩ hfinSc hfi; have := (φ₂ ⟨f, hft⟩).isLt; omega⟩
      have hcard_er : 1 ≤ ((B i).erase cf).card := by
        have h1' := (hcards i).2
        by_cases hmem : cf ∈ B i
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨c, hc_er⟩ := Finset.card_pos.mp (by omega : 0 < ((B i).erase cf).card)
      have hc_ne : c ≠ cf := (Finset.mem_erase.mp hc_er).1
      have hc_i : c ∈ B i := (Finset.mem_erase.mp hc_er).2
      have hc_j : c ∈ B j := hBeq ▸ hc_i
      obtain ⟨⟨e1, he1p⟩, _, he1_eq⟩ := Finset.mem_image.mp hc_i
      obtain ⟨⟨e2, he2p⟩, _, he2_eq⟩ := Finset.mem_image.mp hc_j
      have ⟨he1Sc, he1i⟩ := (Finset.mem_filter.mp he1p).2
      have ⟨he2Sc, he2j⟩ := (Finset.mem_filter.mp he2p).2
      have hφ_eq : φ₂ e1 = φ₂ e2 := by
        have h1v := congrArg Fin.val he1_eq; have h2v := congrArg Fin.val he2_eq
        have hge1 := hval₂ i e1 he1Sc he1i; have hge2 := hval₂ j e2 he2Sc he2j
        dsimp at h1v h2v; exact Fin.ext (by omega)
      have he1_ne_f : e1.val ≠ f := by
        intro h
        have he1f : e1 = ⟨f, hft⟩ := Subtype.ext h
        apply hc_ne; rw [← he1_eq]; apply Fin.ext; dsimp [cf]; rw [he1f]
      have he1_ne_e2 : e1 ≠ e2 := by
        intro heq
        have he1j : G.Incident (b j).val e1.val := heq ▸ he2j
        have hbi_ne_bj : (b i).val ≠ (b j).val := fun h => hij (hb_inj (Subtype.ext h))
        have hpar : G.IsParallel e1.val f := by
          refine ⟨he1_ne_f, ?_⟩
          rcases he1i with h1a | h1a <;> rcases he1j with h1b | h1b
          · exact absurd (h1a.trans h1b.symm) hbi_ne_bj
          · rcases hf with hf | hf
            · left; exact Prod.ext (h1a.symm.trans (congrArg Prod.fst hf).symm)
                (h1b.symm.trans (congrArg Prod.snd hf).symm)
            · right; exact Prod.ext (h1a.symm.trans (congrArg Prod.snd hf).symm)
                (h1b.symm.trans (congrArg Prod.fst hf).symm)
          · rcases hf with hf | hf
            · right; exact Prod.ext (h1b.symm.trans (congrArg Prod.snd hf).symm)
                (h1a.symm.trans (congrArg Prod.fst hf).symm)
            · left; exact Prod.ext (h1b.symm.trans (congrArg Prod.fst hf).symm)
                (h1a.symm.trans (congrArg Prod.snd hf).symm)
          · exact absurd (h1a.trans h1b.symm) hbi_ne_bj
        exact hsimp e1.val f hpar
      have hconf : (G.contractCompl Sᶜ).Conflict e1 e2 := by
        refine ⟨some (b i), some (b j),
          (G.contractCompl_incident_some Sᶜ (b i) e1).mpr he1i,
          (G.contractCompl_incident_some Sᶜ (b j) e2).mpr he2j, Or.inr ?_⟩
        rcases hf with hf | hf
        · refine ⟨⟨f, hft⟩, Or.inl ?_⟩
          simp [contractCompl, mapVertex, hf, Finset.mem_compl.mp (b i).property, Finset.mem_compl.mp (b j).property]
        · refine ⟨⟨f, hft⟩, Or.inr ?_⟩
          simp [contractCompl, mapVertex, hf, Finset.mem_compl.mp (b i).property, Finset.mem_compl.mp (b j).property]
      exact hφ₂ e1 e2 he1_ne_e2 hconf hφ_eq
    -- Common neighbor in S forbids A i = A j (even for multigraphs!); symmetrically for Sᶜ and B!
    have hcn_A_ne : ∀ i j : Fin t, i ≠ j → HasCommonNeighborIn G S (a i).val (a j).val → A i ≠ A j := by
      intro i j hij ⟨w, hwS, hwu, hwv, ⟨f1, hf1⟩, ⟨f2, hf2⟩⟩ hAeq
      have hf1S : InS f1 := by
        rcases hf1 with hf1 | hf1
        · dsimp [InS]; rw [hf1]; exact ⟨(a i).property, hwS⟩
        · dsimp [InS]; rw [hf1]; exact ⟨hwS, (a i).property⟩
      have hf2S : InS f2 := by
        rcases hf2 with hf2 | hf2
        · dsimp [InS]; rw [hf2]; exact ⟨(a j).property, hwS⟩
        · dsimp [InS]; rw [hf2]; exact ⟨hwS, (a j).property⟩
      have hf1t : G.TouchesSet S f1 := Or.inl hf1S.1
      have hf2t : G.TouchesSet S f2 := Or.inl hf2S.1
      have hf1_ai : G.Incident (a i).val f1 := by rcases hf1 with hf1 | hf1 <;> simp [Incident, hf1]
      have hf1_w : G.Incident w f1 := by rcases hf1 with hf1 | hf1 <;> simp [Incident, hf1]
      let cf1 : Fin M := ⟨(φ₁ ⟨f1, hf1t⟩).val - t, by
        have := hval₁ i ⟨f1, hf1t⟩ hf1S hf1_ai; have := (φ₁ ⟨f1, hf1t⟩).isLt; omega⟩
      have hmem_i : cf1 ∈ A i := Finset.mem_image.mpr
        ⟨⟨⟨f1, hf1t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hf1S, hf1_ai⟩⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hmem_j : cf1 ∈ A j := hAeq ▸ hmem_i
      obtain ⟨⟨e2, he2p⟩, _, he2_eq⟩ := Finset.mem_image.mp hmem_j
      have ⟨he2S, he2j⟩ := (Finset.mem_filter.mp he2p).2
      have hφ_eq : φ₁ ⟨f1, hf1t⟩ = φ₁ e2 := by
        have h2v := congrArg Fin.val he2_eq
        have hge1 := hval₁ i ⟨f1, hf1t⟩ hf1S hf1_ai
        have hge2 := hval₁ j e2 he2S he2j
        dsimp [cf1] at h2v; exact Fin.ext (by omega)
      have hne_f1_e2 : (⟨f1, hf1t⟩ : ContractEdge G S) ≠ e2 := by
        intro heq
        have hj_f1 : G.Incident (a j).val f1 := by
          have hv : f1 = e2.val := congrArg Subtype.val heq
          rwa [hv]
        have hai_ne_aj : (a i).val ≠ (a j).val := fun h => hij (ha_inj (Subtype.ext h))
        rcases hf1 with hf1 | hf1 <;> rcases hj_f1 with h1' | h1' <;> rw [hf1] at h1'
        · exact hai_ne_aj h1'.symm
        · exact hwv h1'.symm
        · exact hwv h1'.symm
        · exact hai_ne_aj h1'.symm
      have hconf : (G.contractCompl S).Conflict ⟨f1, hf1t⟩ e2 := by
        refine ⟨some ⟨w, hwS⟩, some (a j),
          (G.contractCompl_incident_some S ⟨w, hwS⟩ ⟨f1, hf1t⟩).mpr hf1_w,
          (G.contractCompl_incident_some S (a j) e2).mpr he2j, Or.inr ?_⟩
        rcases hf2 with hf2 | hf2
        · refine ⟨⟨f2, hf2t⟩, Or.inr ?_⟩; simp [contractCompl, mapVertex, hf2, hwS]
        · refine ⟨⟨f2, hf2t⟩, Or.inl ?_⟩; simp [contractCompl, mapVertex, hf2, hwS]
      exact hφ₁ ⟨f1, hf1t⟩ e2 hne_f1_e2 hconf hφ_eq
    have hcn_B_ne : ∀ i j : Fin t, i ≠ j → HasCommonNeighborIn G Sᶜ (b i).val (b j).val → B i ≠ B j := by
      intro i j hij ⟨w, hwSc, hwu, hwv, ⟨f1, hf1⟩, ⟨f2, hf2⟩⟩ hBeq
      have hf1Sc : InSc f1 := by
        rcases hf1 with hf1 | hf1
        · dsimp [InSc]; rw [hf1]; exact ⟨Finset.mem_compl.mp (b i).property, Finset.mem_compl.mp hwSc⟩
        · dsimp [InSc]; rw [hf1]; exact ⟨Finset.mem_compl.mp hwSc, Finset.mem_compl.mp (b i).property⟩
      have hf2Sc : InSc f2 := by
        rcases hf2 with hf2 | hf2
        · dsimp [InSc]; rw [hf2]; exact ⟨Finset.mem_compl.mp (b j).property, Finset.mem_compl.mp hwSc⟩
        · dsimp [InSc]; rw [hf2]; exact ⟨Finset.mem_compl.mp hwSc, Finset.mem_compl.mp (b j).property⟩
      have hf1t : G.TouchesSet Sᶜ f1 := Or.inl (Finset.mem_compl.mpr hf1Sc.1)
      have hf2t : G.TouchesSet Sᶜ f2 := Or.inl (Finset.mem_compl.mpr hf2Sc.1)
      have hf1_bi : G.Incident (b i).val f1 := by rcases hf1 with hf1 | hf1 <;> simp [Incident, hf1]
      have hf1_w : G.Incident w f1 := by rcases hf1 with hf1 | hf1 <;> simp [Incident, hf1]
      let cf1 : Fin M := ⟨(φ₂ ⟨f1, hf1t⟩).val - t, by
        have := hval₂ i ⟨f1, hf1t⟩ hf1Sc hf1_bi; have := (φ₂ ⟨f1, hf1t⟩).isLt; omega⟩
      have hmem_i : cf1 ∈ B i := Finset.mem_image.mpr
        ⟨⟨⟨f1, hf1t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hf1Sc, hf1_bi⟩⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hmem_j : cf1 ∈ B j := hBeq ▸ hmem_i
      obtain ⟨⟨e2, he2p⟩, _, he2_eq⟩ := Finset.mem_image.mp hmem_j
      have ⟨he2Sc, he2j⟩ := (Finset.mem_filter.mp he2p).2
      have hφ_eq : φ₂ ⟨f1, hf1t⟩ = φ₂ e2 := by
        have h2v := congrArg Fin.val he2_eq
        have hge1 := hval₂ i ⟨f1, hf1t⟩ hf1Sc hf1_bi
        have hge2 := hval₂ j e2 he2Sc he2j
        dsimp [cf1] at h2v; exact Fin.ext (by omega)
      have hne_f1_e2 : (⟨f1, hf1t⟩ : ContractEdge G Sᶜ) ≠ e2 := by
        intro heq
        have hj_f1 : G.Incident (b j).val f1 := by
          have hv : f1 = e2.val := congrArg Subtype.val heq
          rwa [hv]
        have hbi_ne_bj : (b i).val ≠ (b j).val := fun h => hij (hb_inj (Subtype.ext h))
        rcases hf1 with hf1 | hf1 <;> rcases hj_f1 with h1' | h1' <;> rw [hf1] at h1'
        · exact hbi_ne_bj h1'.symm
        · exact hwv h1'.symm
        · exact hwv h1'.symm
        · exact hbi_ne_bj h1'.symm
      have hconf : (G.contractCompl Sᶜ).Conflict ⟨f1, hf1t⟩ e2 := by
        refine ⟨some ⟨w, hwSc⟩, some (b j),
          (G.contractCompl_incident_some Sᶜ ⟨w, hwSc⟩ ⟨f1, hf1t⟩).mpr hf1_w,
          (G.contractCompl_incident_some Sᶜ (b j) e2).mpr he2j, Or.inr ?_⟩
        rcases hf2 with hf2 | hf2
        · refine ⟨⟨f2, hf2t⟩, Or.inr ?_⟩
          simp [contractCompl, mapVertex, hf2, Finset.mem_compl.mp (b j).property, Finset.mem_compl.mp hwSc]
        · refine ⟨⟨f2, hf2t⟩, Or.inl ?_⟩
          simp [contractCompl, mapVertex, hf2, Finset.mem_compl.mp (b j).property, Finset.mem_compl.mp hwSc]
      exact hφ₂ ⟨f1, hf1t⟩ e2 hne_f1_e2 hconf hφ_eq
    -- Assemble all 4 structural consequences!
    refine ⟨hdeg_cut, hmatch, ?_, ?_⟩
    · -- 3. Induced matching cut when G is simple and Δ ≥ 3
      intro hsimp hΔ3 e₁ he₁ e₂ he₂ hne ⟨u, v, hu, hv, huv⟩
      rcases huv with rfl | hadj
      · exact hmatch e₁ he₁ e₂ he₂ hne u ⟨hu, hv⟩
      · let i := eCut.symm ⟨e₁, he₁⟩
        let j := eCut.symm ⟨e₂, he₂⟩
        have hi_eq : (eCut i).val = e₁ := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hj_eq : (eCut j).val = e₂ := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hij : i ≠ j := fun h => hne (by rw [← hi_eq, ← hj_eq, h])
        by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
        · have hu_eq := ha_eq i u huS (hi_eq.symm ▸ hu)
          have hv_eq := ha_eq j v hvS (hj_eq.symm ▸ hv)
          rw [hu_eq, hv_eq] at hadj
          rcases hAB_ext with ⟨hAdisj, _⟩ | ⟨_, hAeq⟩
          · exact hadj_A_not_disj i j hij hadj (hAdisj i j hij)
          · exact hadj_A_ne_simple i j hij hsimp hΔ3 hadj (hAeq i j)
        · obtain ⟨h, hh⟩ := hadj
          have hcut_h : h ∈ G.edgeCut S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases hh with hh | hh
            · exact Or.inl (by rw [hh]; exact ⟨huS, hvS⟩)
            · exact Or.inr (by rw [hh]; exact ⟨hvS, huS⟩)⟩
          have hhu : G.Incident u h := by rcases hh with hh | hh <;> simp [Incident, hh]
          have hhv : G.Incident v h := by rcases hh with hh | hh <;> simp [Incident, hh]
          by_cases hhe1 : h = e₁
          · exact hmatch e₁ he₁ e₂ he₂ hne v ⟨hhe1 ▸ hhv, hv⟩
          · exact hmatch h hcut_h e₁ he₁ hhe1 u ⟨hhu, hu⟩
        · obtain ⟨h, hh⟩ := hadj
          have hcut_h : h ∈ G.edgeCut S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases hh with hh | hh
            · exact Or.inr (by rw [hh]; exact ⟨huS, hvS⟩)
            · exact Or.inl (by rw [hh]; exact ⟨hvS, huS⟩)⟩
          have hhu : G.Incident u h := by rcases hh with hh | hh <;> simp [Incident, hh]
          have hhv : G.Incident v h := by rcases hh with hh | hh <;> simp [Incident, hh]
          by_cases hhe1 : h = e₁
          · exact hmatch e₁ he₁ e₂ he₂ hne v ⟨hhe1 ▸ hhv, hv⟩
          · exact hmatch h hcut_h e₁ he₁ hhe1 u ⟨hhu, hu⟩
        · -- u ∉ S, v ∉ S: both in Sᶜ!
          have hu_eq := hb_eq i u huS (hi_eq.symm ▸ hu)
          have hv_eq := hb_eq j v hvS (hj_eq.symm ▸ hv)
          rw [hu_eq, hv_eq] at hadj
          rcases hAB_ext with ⟨_, hBeq⟩ | ⟨hBdisj, _⟩
          · exact hadj_B_ne_simple i j hij hsimp hΔ3 hadj (hBeq i j)
          · exact hadj_B_not_disj i j hij hadj (hBdisj i j hij)
    · -- 4. At least one side has no pair of distinct cut endpoints with a common neighbor
      rcases hAB_ext with ⟨_, hBeq⟩ | ⟨_, hAeq⟩
      · right
        intro e₁ he₁ e₂ he₂ hne v₁ hv₁ v₂ hv₂ hinc1 hinc2 hcn
        let i := eCut.symm ⟨e₁, he₁⟩
        let j := eCut.symm ⟨e₂, he₂⟩
        have hi_eq : (eCut i).val = e₁ := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hj_eq : (eCut j).val = e₂ := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hij : i ≠ j := fun h => hne (by rw [← hi_eq, ← hj_eq, h])
        have hv1_eq := hb_eq i v₁ (Finset.mem_compl.mp hv₁) (hi_eq.symm ▸ hinc1)
        have hv2_eq := hb_eq j v₂ (Finset.mem_compl.mp hv₂) (hj_eq.symm ▸ hinc2)
        rw [hv1_eq, hv2_eq] at hcn
        exact hcn_B_ne i j hij hcn (hBeq i j)
      · left
        intro e₁ he₁ e₂ he₂ hne u₁ hu₁ u₂ hu₂ hinc1 hinc2 hcn
        let i := eCut.symm ⟨e₁, he₁⟩
        let j := eCut.symm ⟨e₂, he₂⟩
        have hi_eq : (eCut i).val = e₁ := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hj_eq : (eCut j).val = e₂ := congrArg Subtype.val (eCut.apply_symm_apply _)
        have hij : i ≠ j := fun h => hne (by rw [← hi_eq, ← hj_eq, h])
        have hu1_eq := ha_eq i u₁ hu₁ (hi_eq.symm ▸ hinc1)
        have hu2_eq := ha_eq j u₂ hu₂ (hj_eq.symm ▸ hinc2)
        rw [hu1_eq, hu2_eq] at hcn
        exact hcn_A_ne i j hij hcn (hAeq i j)

/-! ### Part 3: Clean Improved Gluing Corollaries (`k ≥ Δ * t + Δ - 2`) -/

/-- **Improved Gluing (Non-Matching Cut, Arbitrary Multigraphs):**
    If two distinct cut edges share an endpoint, then `k ≥ Δ * t + Δ - 2` suffices. -/
theorem gluing_strong_coloring_non_matching
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {Δ k : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔ : G.MaxDegreeLe Δ)
    (ht_pos : 1 ≤ (G.edgeCut S).card)
    (hk : (Δ - 1) * ((G.edgeCut S).card + 1) + (G.edgeCut S).card - 1 ≤ k)
    (hnot : ¬ IsMatchingCut G S)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k := by
  rcases gluing_strong_coloring_extremal G S hΔ2 hΔ ht_pos hk h1 h2 with hcol | ⟨_, hm, _, _⟩
  · exact hcol
  · exact absurd hm hnot

/-- **Improved Gluing (Non-Induced-Matching Cut, Simple Graphs, `Δ ≥ 3`):**
    If `G` is simple with `Δ(G) ≤ Δ` (`Δ ≥ 3`), and the cut `E(S, Sᶜ)` is NOT an induced matching
    in `G` (i.e., some two distinct cut edges conflict in `G`), then `k ≥ Δ * t + Δ - 2` suffices. -/
theorem gluing_strong_coloring_non_induced_matching
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {Δ k : ℕ}
    (hsimp : G.IsSimple) (hΔ3 : 3 ≤ Δ) (hΔ : G.MaxDegreeLe Δ)
    (ht_pos : 1 ≤ (G.edgeCut S).card)
    (hk : (Δ - 1) * ((G.edgeCut S).card + 1) + (G.edgeCut S).card - 1 ≤ k)
    (hnot : ¬ IsInducedMatchingCut G S)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k := by
  rcases gluing_strong_coloring_extremal G S (by omega) hΔ ht_pos hk h1 h2 with hcol | ⟨_, _, hind, _⟩
  · exact hcol
  · exact absurd (hind hsimp hΔ3) hnot

/-- **Improved Gluing (Degree-Drop Cut, Arbitrary Multigraphs):**
    If some cut edge has an endpoint of degree `< Δ`, then `k ≥ Δ * t + Δ - 2` suffices. -/
theorem gluing_strong_coloring_deg_drop
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {Δ k : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔ : G.MaxDegreeLe Δ)
    (ht_pos : 1 ≤ (G.edgeCut S).card)
    (hk : (Δ - 1) * ((G.edgeCut S).card + 1) + (G.edgeCut S).card - 1 ≤ k)
    (e₀ : E) (he₀ : e₀ ∈ G.edgeCut S) (v₀ : V) (hv₀ : G.Incident v₀ e₀) (hdeg : G.degree v₀ < Δ)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k := by
  rcases gluing_strong_coloring_extremal G S hΔ2 hΔ ht_pos hk h1 h2 with hcol | ⟨hreg, _, _, _⟩
  · exact hcol
  · have := hreg e₀ he₀ v₀ hv₀; omega

/-- **Improved Gluing (Bilateral Common Neighbor, Arbitrary Multigraphs):**
    If both `G[S]` and `G[Sᶜ]` contain a pair of distinct cut endpoints sharing a common neighbor
    inside `S` (resp. `Sᶜ`), then `k ≥ Δ * t + Δ - 2` suffices. -/
theorem gluing_strong_coloring_bilateral_common_neighbor
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {Δ k : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔ : G.MaxDegreeLe Δ)
    (ht_pos : 1 ≤ (G.edgeCut S).card)
    (hk : (Δ - 1) * ((G.edgeCut S).card + 1) + (G.edgeCut S).card - 1 ≤ k)
    (hS_cn : ∃ e₁ ∈ G.edgeCut S, ∃ e₂ ∈ G.edgeCut S, e₁ ≠ e₂ ∧
      ∃ u₁ ∈ S, ∃ u₂ ∈ S, G.Incident u₁ e₁ ∧ G.Incident u₂ e₂ ∧ HasCommonNeighborIn G S u₁ u₂)
    (hSc_cn : ∃ e₁ ∈ G.edgeCut S, ∃ e₂ ∈ G.edgeCut S, e₁ ≠ e₂ ∧
      ∃ v₁ ∈ Sᶜ, ∃ v₂ ∈ Sᶜ, G.Incident v₁ e₁ ∧ G.Incident v₂ e₂ ∧ HasCommonNeighborIn G Sᶜ v₁ v₂)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k := by
  rcases gluing_strong_coloring_extremal G S hΔ2 hΔ ht_pos hk h1 h2 with hcol | ⟨_, _, _, hcn⟩
  · exact hcol
  · rcases hcn with hnoS | hnoSc
    · obtain ⟨e₁, he₁, e₂, he₂, hne, u₁, hu₁, u₂, hu₂, hi1, hi2, h⟩ := hS_cn
      exact absurd h (hnoS e₁ he₁ e₂ he₂ hne u₁ hu₁ u₂ hu₂ hi1 hi2)
    · obtain ⟨e₁, he₁, e₂, he₂, hne, v₁, hv₁, v₂, hv₂, hi1, hi2, h⟩ := hSc_cn
      exact absurd h (hnoSc e₁ he₁ e₂ he₂ hne v₁ hv₁ v₂ hv₂ hi1 hi2)

/-- **18-Color Specialization (`Δ = 4, t ≤ 4, k ≥ 18`, Simple Graphs):**
    For any simple graph `G` with `Δ(G) ≤ 4` and any cut `S` of size `1 ≤ t ≤ 4` that is NOT an
    induced matching, strong `k`-edge-colorability (`k ≥ 18`) transfers from `G / Sᶜ` and `G / S`. -/
theorem gluing_strong_coloring_18_non_induced_matching
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {k : ℕ}
    (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (ht_pos : 1 ≤ (G.edgeCut S).card) (ht_le : (G.edgeCut S).card ≤ 4)
    (hk : 18 ≤ k) (hnot : ¬ IsInducedMatchingCut G S)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k :=
  gluing_strong_coloring_non_induced_matching G S hsimp (Δ := 4) (by omega) hΔ ht_pos
    (by omega) hnot h1 h2

/-- **10-Color Cubic Specialization (`Δ = 3, t ≤ 3, k ≥ 10`, Simple Graphs):**
    At the Erdős–Nešetřil threshold `k = 10` for subcubic graphs (`Δ ≤ 3`), strong `10`-edge-colorability
    transfers across any `≤ 3`-edge-cut that is NOT an induced matching! -/
theorem gluing_strong_coloring_cubic_10
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (S : Finset V) {k : ℕ}
    (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 3)
    (ht_pos : 1 ≤ (G.edgeCut S).card) (ht_le : (G.edgeCut S).card ≤ 3)
    (hk : 10 ≤ k) (hnot : ¬ IsInducedMatchingCut G S)
    (h1 : (G.contractCompl S).HasStrongColoring k)
    (h2 : (G.contractCompl Sᶜ).HasStrongColoring k) :
    G.HasStrongColoring k :=
  gluing_strong_coloring_non_induced_matching G S hsimp (Δ := 3) (by omega) hΔ ht_pos
    (by omega) hnot h1 h2

/-! ### Part 4: Formalized Methodological Sharpness (Realizing the Extremal Obstruction on a Graph) -/

/-- Vertex type for the methodological-sharpness star-matching graph:
    `Bool` selects side `false` (`S`) or `true` (`Sᶜ`), `Fin t` selects the cut index `i`,
    and `Fin Δ` selects the center (`0`) or one of the `Δ - 1` leaves (`1 .. Δ - 1`). -/
abbrev StarMatchV (Δ t : ℕ) := Bool × Fin t × Fin Δ

/-- Edge type for the methodological-sharpness star-matching graph:
    - `Sum.inl i`: cut edge joining `(false, i, 0)` and `(true, i, 0)`,
    - `Sum.inr (side, i, j)`: star edge joining `(side, i, 0)` and `(side, i, j + 1)`. -/
abbrev StarMatchE (Δ t : ℕ) := Fin t ⊕ (Bool × Fin t × Fin (Δ - 1))

/-- The explicit simple graph `G(Δ, t)` consisting of `t` disjoint stars `K_{1, Δ-1}` on each
    side joined by a matching `t`-edge-cut between their centers. -/
def starMatchGraph (Δ t : ℕ) (hΔ : 2 ≤ Δ) :
    LooplessMultigraph (StarMatchV Δ t) (StarMatchE Δ t) where
  ends
    | Sum.inl i => ((false, i, ⟨0, by omega⟩), (true, i, ⟨0, by omega⟩))
    | Sum.inr (side, i, j) => ((side, i, ⟨0, by omega⟩), (side, i, ⟨j.val + 1, by omega⟩))
  loopless
    | Sum.inl _ => by simp
    | Sum.inr (_, _, j) => by intro h; have := congrArg (fun p => p.2.2.val) h; dsimp at this; omega

/--
**Formalized Methodological Sharpness (`k = Δ * t + Δ - 2`):**
For every `Δ ≥ 2` and `t ≥ 1`, let `k = (Δ - 1) * (t + 1) + t - 1 = Δ * t + Δ - 2`.
The simple graph `G = starMatchGraph Δ t` satisfies `Δ(G) ≤ Δ`, has a matching `t`-edge-cut `S`,
and admits valid strong `k`-edge-colorings `φ₁` of `G / Sᶜ` and `φ₂` of `G / S` such that NO
color permutation `π : Equiv.Perm (Fin k)` agreeing on the cut edges (`∀ e_cut, π (φ₂ e_cut) = φ₁ e_cut`)
can glue `φ₁` and `φ₂` into a valid strong `k`-edge-coloring of `G`.
-/
theorem methodological_sharpness {Δ t : ℕ} (hΔ : 2 ≤ Δ) (ht : 1 ≤ t) :
    let G := starMatchGraph Δ t hΔ
    let S : Finset (StarMatchV Δ t) := Finset.univ.filter (fun v => v.1 = false)
    let k := (Δ - 1) * (t + 1) + t - 1
    G.IsSimple ∧ G.MaxDegreeLe Δ ∧ (G.edgeCut S).card = t ∧
    ∃ (φ₁ : ContractEdge G S → Fin k) (φ₂ : ContractEdge G Sᶜ → Fin k),
      (G.contractCompl S).IsStrongColoring φ₁ ∧
      (G.contractCompl Sᶜ).IsStrongColoring φ₂ ∧
      ¬ ∃ π : Equiv.Perm (Fin k),
        (∀ (e : StarMatchE Δ t) (h1 : G.TouchesSet S e) (h2 : G.TouchesSet Sᶜ e),
          G.IsCutEdge S e → π (φ₂ ⟨e, h2⟩) = φ₁ ⟨e, h1⟩) ∧
        G.IsStrongColoring (fun e =>
          if hS : G.TouchesSet S e then φ₁ ⟨e, hS⟩
          else π (φ₂ ⟨e, Or.inl (Finset.mem_compl.mpr (fun h => hS (Or.inl h)))⟩)) := by
  intro G S k
  have hk_val : k = (Δ - 1) * t + (Δ - 1) + t - 1 := by
    dsimp [k]; have : (Δ - 1) * (t + 1) = (Δ - 1) * t + (Δ - 1) := by ring
    omega
  -- 1. Simplicity of G
  have hsimp : G.IsSimple := by
    intro e₁ e₂ ⟨hne, hp⟩
    cases e₁ with
    | inl i₁ =>
      cases e₂ with
      | inl i₂ =>
        rcases hp with h | h
        · exact hne (congrArg Sum.inl (congrArg (fun p => p.1.2.1) h))
        · have := congrArg (fun p => p.1.1) h; simp [G, starMatchGraph] at this
      | inr p₂ =>
        rcases p₂ with ⟨s₂, i₂, j₂⟩
        rcases hp with h | h
        · have h1 := congrArg (fun p => p.1.1) h; have h2 := congrArg (fun p => p.2.1) h
          simp [G, starMatchGraph] at h1 h2; subst h1; contradiction
        · have h1 := congrArg (fun p => p.1.1) h; have h2 := congrArg (fun p => p.2.1) h
          simp [G, starMatchGraph] at h1 h2; subst h1; contradiction
    | inr p₁ =>
      rcases p₁ with ⟨s₁, i₁, j₁⟩
      cases e₂ with
      | inl i₂ =>
        rcases hp with h | h
        · have h1 := congrArg (fun p => p.1.1) h; have h2 := congrArg (fun p => p.2.1) h
          simp [G, starMatchGraph] at h1 h2; subst h1; contradiction
        · have h1 := congrArg (fun p => p.1.1) h; have h2 := congrArg (fun p => p.2.1) h
          simp [G, starMatchGraph] at h1 h2; subst h1; contradiction
      | inr p₂ =>
        rcases p₂ with ⟨s₂, i₂, j₂⟩
        rcases hp with h | h
        · have hs : s₁ = s₂ := congrArg (fun p => p.1.1) h
          have hi : i₁ = i₂ := congrArg (fun p => p.1.2.1) h
          have hj : j₁.val + 1 = j₂.val + 1 := congrArg (fun p => p.2.2.2.val) h
          have hj' : j₁ = j₂ := Fin.ext (by omega)
          subst hs hi hj'; exact hne rfl
        · have := congrArg (fun p => p.1.2.2.val) h
          simp [G, starMatchGraph] at this
  -- 2. MaxDegreeLe Δ
  have hmax : G.MaxDegreeLe Δ := by
    intro ⟨side, i, idx⟩
    unfold degree
    by_cases h0 : idx.val = 0
    · have hsub : Finset.univ.filter (fun e : StarMatchE Δ t => G.Incident (side, i, idx) e) ⊆
          ({Sum.inl i} : Finset (StarMatchE Δ t)) ∪
          (Finset.univ : Finset (Fin (Δ - 1))).image (fun j => Sum.inr (side, i, j)) := by
        intro e he
        have hinc := (Finset.mem_filter.mp he).2
        cases e with
        | inl i' =>
          have hi : i = i' := by
            rcases hinc with h | h <;> exact congrArg (fun p => p.2.1) h
          subst hi; simp
        | inr p =>
          rcases p with ⟨s', i', j'⟩
          rcases hinc with h | h
          · have hs : side = s' := congrArg Prod.fst h
            have hi : i = i' := congrArg (fun p => p.2.1) h
            subst hs hi; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j'))
          · have hv := congrArg (fun p => p.2.2.val) h; dsimp [G, starMatchGraph] at hv; omega
      calc (Finset.univ.filter (fun e : StarMatchE Δ t => G.Incident (side, i, idx) e)).card
          ≤ ({Sum.inl i} ∪ (Finset.univ : Finset (Fin (Δ - 1))).image (fun j => Sum.inr (side, i, j))).card :=
            Finset.card_le_card hsub
        _ ≤ ({Sum.inl i} : Finset (StarMatchE Δ t)).card +
            ((Finset.univ : Finset (Fin (Δ - 1))).image (fun j => Sum.inr (side, i, j))).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + (Finset.univ : Finset (Fin (Δ - 1))).card :=
            Nat.add_le_add (by simp) Finset.card_image_le
        _ = Δ := by simp; omega
    · have hsub : Finset.univ.filter (fun e : StarMatchE Δ t => G.Incident (side, i, idx) e) ⊆
          {Sum.inr (side, i, ⟨idx.val - 1, by omega⟩)} := by
        intro e he
        have hinc := (Finset.mem_filter.mp he).2
        cases e with
        | inl i' =>
          rcases hinc with h | h <;> (have hv := congrArg (fun p => p.2.2.val) h; dsimp [G, starMatchGraph] at hv; omega)
        | inr p =>
          rcases p with ⟨s', i', j'⟩
          rcases hinc with h | h
          · have hv := congrArg (fun p => p.2.2.val) h; dsimp [G, starMatchGraph] at hv; omega
          · have hs : side = s' := congrArg Prod.fst h
            have hi : i = i' := congrArg (fun p => p.2.1) h
            have hj : idx.val = j'.val + 1 := congrArg (fun p => p.2.2.val) h
            subst hs hi
            have hj' : j' = ⟨idx.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj']; simp
      calc (Finset.univ.filter (fun e : StarMatchE Δ t => G.Incident (side, i, idx) e)).card
          ≤ ({Sum.inr (side, i, ⟨idx.val - 1, by omega⟩)} : Finset (StarMatchE Δ t)).card :=
            Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ Δ := by omega
  -- 3. Edge cut cardinality = t
  have hcut_eq : G.edgeCut S = (Finset.univ : Finset (Fin t)).image Sum.inl := by
    ext e
    simp only [edgeCut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    cases e with
    | inl i =>
      constructor
      · intro _; exact ⟨i, rfl⟩
      · intro _; left; simp [G, starMatchGraph, S]
    | inr p =>
      rcases p with ⟨side, i, j⟩
      constructor
      · intro hcut; rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [G, starMatchGraph, S] at h1 h2 <;>
          (rw [h1] at h2; cases h2)
      · rintro ⟨_, h⟩; cases h
  have hcut_card : (G.edgeCut S).card = t := by
    rw [hcut_eq, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hΔ1 : 1 ≤ Δ - 1 := by omega
  have hprod_pos : 1 ≤ (Δ - 1) * t := Nat.mul_le_mul hΔ1 ht
  have htk : t ≤ k := by omega
  let φ₁ : ContractEdge G S → Fin k := fun e =>
    match e.val with
    | Sum.inl i => ⟨i.val, by have := i.isLt; omega⟩
    | Sum.inr (_, i, j) => ⟨t + (Δ - 1) * i.val + j.val, by
        have hi : i.val + 1 ≤ t := i.isLt
        have hj : j.val + 1 ≤ Δ - 1 := j.isLt
        have h1 : (Δ - 1) * i.val + j.val < (Δ - 1) * t := by nlinarith
        omega⟩
  let φ₂ : ContractEdge G Sᶜ → Fin k := fun e =>
    match e.val with
    | Sum.inl i => ⟨i.val, by have := i.isLt; omega⟩
    | Sum.inr (_, _, j) => ⟨t + j.val, by
        have hj : j.val + 1 ≤ Δ - 1 := j.isLt
        omega⟩
  -- φ₁ is injective on ContractEdge G S, hence trivially a strong coloring!
  have hφ₁ : (G.contractCompl S).IsStrongColoring φ₁ := by
    intro e₁ e₂ hne _ heq
    apply hne; apply Subtype.ext
    have h1p := e₁.property; have h2p := e₂.property
    cases h1e : e₁.val with
    | inl i₁ =>
      cases h2e : e₂.val with
      | inl i₂ =>
        have hv := congrArg Fin.val heq; simp only [φ₁, h1e, h2e] at hv
        exact congrArg Sum.inl (Fin.ext hv)
      | inr p₂ =>
        have hv := congrArg Fin.val heq; simp only [φ₁, h1e, h2e] at hv
        have := i₁.isLt; omega
    | inr p₁ =>
      rcases p₁ with ⟨s₁, i₁, j₁⟩
      have hs1 : s₁ = false := by
        rw [h1e] at h1p; rcases h1p with h | h <;> simpa [G, starMatchGraph, S] using h
      cases h2e : e₂.val with
      | inl i₂ =>
        have hv := congrArg Fin.val heq; simp only [φ₁, h1e, h2e] at hv
        have := i₂.isLt; omega
      | inr p₂ =>
        rcases p₂ with ⟨s₂, i₂, j₂⟩
        have hs2 : s₂ = false := by
          rw [h2e] at h2p; rcases h2p with h | h <;> simpa [G, starMatchGraph, S] using h
        have hv := congrArg Fin.val heq; simp only [φ₁, h1e, h2e] at hv
        have hj1 := j₁.isLt; have hj2 := j₂.isLt
        have hi_eq : i₁.val = i₂.val := by
          by_contra hne_i
          rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt <;> nlinarith
        have hj_eq : j₁.val = j₂.val := by nlinarith
        subst hs1 hs2
        have hi' : i₁ = i₂ := Fin.ext hi_eq
        have hj' : j₁ = j₂ := Fin.ext hj_eq
        subst hi' hj'; rfl
  -- φ₂ is a valid strong coloring of G / S: star edges for different i₁ ≠ i₂ do NOT conflict in G / S!
  have hφ₂ : (G.contractCompl Sᶜ).IsStrongColoring φ₂ := by
    intro e₁ e₂ hne hconf heq
    have h1p := e₁.property; have h2p := e₂.property
    cases h1e : e₁.val with
    | inl i₁ =>
      cases h2e : e₂.val with
      | inl i₂ =>
        have hv := congrArg Fin.val heq; simp only [φ₂, h1e, h2e] at hv
        exact hne (Subtype.ext (by rw [h1e, h2e, Fin.ext hv]))
      | inr p₂ =>
        have hv := congrArg Fin.val heq; simp only [φ₂, h1e, h2e] at hv
        have := i₁.isLt; omega
    | inr p₁ =>
      rcases p₁ with ⟨s₁, i₁, j₁⟩
      have hs1 : s₁ = true := by
        rw [h1e] at h1p; rcases h1p with h | h <;> simpa [G, starMatchGraph, S] using h
      cases h2e : e₂.val with
      | inl i₂ =>
        have hv := congrArg Fin.val heq; simp only [φ₂, h1e, h2e] at hv
        have := i₂.isLt; omega
      | inr p₂ =>
        rcases p₂ with ⟨s₂, i₂, j₂⟩
        have hs2 : s₂ = true := by
          rw [h2e] at h2p; rcases h2p with h | h <;> simpa [G, starMatchGraph, S] using h
        have hv := congrArg Fin.val heq; simp only [φ₂, h1e, h2e] at hv
        have hj_eq : j₁ = j₂ := Fin.ext (by omega)
        -- Since e₁ ≠ e₂, we must have i₁ ≠ i₂!
        have hi_ne : i₁ ≠ i₂ := by
          intro hi; subst hs1 hs2 hi hj_eq; exact hne (Subtype.ext (h1e.trans h2e.symm))
        -- Show e₁ and e₂ cannot conflict in G / S!
        obtain ⟨u, v, hu, hv_inc, huv⟩ := hconf
        -- Both u and v must be `some` vertices with component `i₁` (for u) and `i₂` (for v)!
        have hu_some : ∃ idx₁ : Fin Δ, u = some ⟨(true, i₁, idx₁), by simp [S]⟩ := by
          cases u with
          | none =>
            have hcut := (G.contractCompl_incident_none Sᶜ e₁).mp hu
            rw [G.isCutEdge_compl, h1e] at hcut
            rcases hcut with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [G, starMatchGraph, S] at ha hb <;>
              (rw [ha] at hb; cases hb)
          | some x =>
            have hinc := (G.contractCompl_incident_some Sᶜ x e₁).mp hu
            rw [h1e] at hinc; subst hs1
            rcases hinc with h | h <;> exact ⟨_, by congr 1; exact Subtype.ext h⟩
        have hv_some : ∃ idx₂ : Fin Δ, v = some ⟨(true, i₂, idx₂), by simp [S]⟩ := by
          cases v with
          | none =>
            have hcut := (G.contractCompl_incident_none Sᶜ e₂).mp hv_inc
            rw [G.isCutEdge_compl, h2e] at hcut
            rcases hcut with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [G, starMatchGraph, S] at ha hb <;>
              (rw [ha] at hb; cases hb)
          | some x =>
            have hinc := (G.contractCompl_incident_some Sᶜ x e₂).mp hv_inc
            rw [h2e] at hinc; subst hs2
            rcases hinc with h | h <;> exact ⟨_, by congr 1; exact Subtype.ext h⟩
        obtain ⟨idx₁, rfl⟩ := hu_some
        obtain ⟨idx₂, rfl⟩ := hv_some
        rcases huv with hequv | ⟨⟨f, hfp⟩, hf | hf⟩
        · have := congrArg (fun o => Option.map (fun x => x.val.2.1) o) hequv
          simp at this; exact hi_ne this
        · cases f with
          | inl i' =>
            have h1' := congrArg Prod.fst hf; simp [contractCompl, mapVertex, G, starMatchGraph, S] at h1'
          | inr p =>
            rcases p with ⟨sf, if_, jf⟩
            have h1' := congrArg Prod.fst hf; have h2' := congrArg Prod.snd hf
            simp only [contractCompl, mapVertex, G, starMatchGraph, S, Finset.mem_compl,
              Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
            split_ifs at h1' h2'
            have ha := congrArg (fun o => Option.map (fun x => x.val.2.1) o) h1'
            have hb := congrArg (fun o => Option.map (fun x => x.val.2.1) o) h2'
            simp at ha hb; exact hi_ne (ha.symm.trans hb)
        · cases f with
          | inl i' =>
            have h1' := congrArg Prod.fst hf; simp [contractCompl, mapVertex, G, starMatchGraph, S] at h1'
          | inr p =>
            rcases p with ⟨sf, if_, jf⟩
            have h1' := congrArg Prod.fst hf; have h2' := congrArg Prod.snd hf
            simp only [contractCompl, mapVertex, G, starMatchGraph, S, Finset.mem_compl,
              Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
            split_ifs at h1' h2'
            have ha := congrArg (fun o => Option.map (fun x => x.val.2.1) o) h1'
            have hb := congrArg (fun o => Option.map (fun x => x.val.2.1) o) h2'
            simp at ha hb; exact hi_ne (hb.symm.trans ha)
  -- 5. No cut-aligning permutation π ∈ S_k can glue φ₁ and φ₂!
  refine ⟨hsimp, hmax, hcut_card, φ₁, φ₂, hφ₁, hφ₂, ?_⟩
  rintro ⟨π, halign, hglued⟩
  -- For every j : Fin (Δ - 1), the color c_j = π ⟨t + j, ...⟩ must be ≥ t + (Δ - 1) * t!
  let i0 : Fin t := ⟨0, ht⟩
  let fimg : Fin (Δ - 1) → Fin k := fun j =>
    π ⟨t + j.val, by have := j.isLt; omega⟩
  have hfimg_inj : Function.Injective fimg := by
    intro j₁ j₂ h
    have := congrArg Fin.val (π.injective h)
    dsimp at this; exact Fin.ext (by omega)
  let R : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => t + (Δ - 1) * t ≤ c.val)
  have hsub : (Finset.univ : Finset (Fin (Δ - 1))).image fimg ⊆ R := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt; push Not at hlt
    by_cases hlt_t : (fimg j).val < t
    · let r : Fin t := ⟨(fimg j).val, hlt_t⟩
      have hr_cut : G.IsCutEdge S (Sum.inl r) := Or.inl (by simp [G, starMatchGraph, S])
      have hr1 : G.TouchesSet S (Sum.inl r) := Or.inl (by simp [G, starMatchGraph, S])
      have hr2 : G.TouchesSet Sᶜ (Sum.inl r) := Or.inr (by simp [G, starMatchGraph, S])
      have hal := halign (Sum.inl r) hr1 hr2 hr_cut
      have heq_π : π (φ₂ ⟨Sum.inl r, hr2⟩) = fimg j := hal
      have harg := congrArg Fin.val (π.injective heq_π)
      simp only [φ₂, r] at harg; omega
    · let q := ((fimg j).val - t) / (Δ - 1)
      let r := ((fimg j).val - t) % (Δ - 1)
      have hq_lt : q < t :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < Δ - 1)).mpr (by
          have : t * (Δ - 1) = (Δ - 1) * t := mul_comm _ _
          omega)
      have hr_lt : r < Δ - 1 := Nat.mod_lt _ (by omega : 0 < Δ - 1)
      let e1 : StarMatchE Δ t := Sum.inr (false, ⟨q, hq_lt⟩, ⟨r, hr_lt⟩)
      let e2 : StarMatchE Δ t := Sum.inr (true, ⟨q, hq_lt⟩, j)
      have he12 : e1 ≠ e2 := by simp [e1, e2]
      have hconf : G.Conflict e1 e2 := by
        refine ⟨(false, ⟨q, hq_lt⟩, ⟨0, by omega⟩), (true, ⟨q, hq_lt⟩, ⟨0, by omega⟩),
          Or.inl rfl, Or.inl rfl, Or.inr ⟨Sum.inl ⟨q, hq_lt⟩, Or.inl rfl⟩⟩
      have hcol_ne := hglued e1 e2 he12 hconf
      have ht1 : G.TouchesSet S e1 := Or.inl (by simp [e1, G, starMatchGraph, S])
      have ht2 : ¬ G.TouchesSet S e2 := by rintro (h | h) <;> simp [e2, G, starMatchGraph, S] at h
      simp only [ht1, ht2, ↓reduceDIte] at hcol_ne
      apply hcol_ne
      have h2_eq : π (φ₂ ⟨e2, Or.inl (Finset.mem_compl.mpr (fun h => ht2 (Or.inl h)))⟩) = fimg j := rfl
      rw [h2_eq]
      apply Fin.ext
      have hdiv := Nat.div_add_mod ((fimg j).val - t) (Δ - 1)
      change (Δ - 1) * q + r = (fimg j).val - t at hdiv
      simp only [φ₁, e1]
      omega
  have hR_card : R.card ≤ Δ - 2 := by
    have hsubR : R ⊆ (Finset.range (Δ - 2)).attach.image (fun m =>
        ⟨t + (Δ - 1) * t + m.val, by have := Finset.mem_range.mp m.property; omega⟩) := by
      intro c hc
      have hge := (Finset.mem_filter.mp hc).2
      have hlt := c.isLt
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨c.val - (t + (Δ - 1) * t), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
    calc R.card
        ≤ ((Finset.range (Δ - 2)).attach.image _).card := Finset.card_le_card hsubR
      _ ≤ (Finset.range (Δ - 2)).attach.card := Finset.card_image_le
      _ = Δ - 2 := by simp
  have himg_card : ((Finset.univ : Finset (Fin (Δ - 1))).image fimg).card = Δ - 1 := by
    rw [Finset.card_image_of_injective _ hfimg_inj, Finset.card_univ, Fintype.card_fin]
  have hle := le_trans (Finset.card_le_card hsub) hR_card
  omega

end ErdosProof
