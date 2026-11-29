/-
  Formal verification of Three Additional Unconditional Short-Cycle Reductions at `Δ(G) ≤ 4, k = 20`
  (without assuming 4-regularity or triangle-freeness):

  1. `house_reduction_20` & `minimal_counterexample_no_house_20`:
     No triangle shares an edge with a 4-cycle (equivalently, no chorded 5-cycle) at `k = 20`.
  2. `dumbbell_reduction_20` & `minimal_counterexample_no_dumbbell_20`:
     No two triangles are joined by an edge (all triangles lie at distance ≥ 2) at `k = 20`.
  3. `c3_c4_vertex_reduction_20` & `minimal_counterexample_no_c3_c4_vertex_20`:
     No triangle shares a vertex with a 4-cycle (triangles are vertex-disjoint from all 4-cycles) at `k = 20`.
-/

import ErdosProof.ShortCycleReductions

open Finset BigOperators

namespace ErdosProof

open LooplessMultigraph

set_option maxHeartbeats 800000

/-! ### Part 1: Unconditional House Reduction (`Δ ≤ 4, k = 20`) -/

/--
**House Reduction (`Δ ≤ 4, k = 20`):**
Let `G` be a simple graph with `Δ(G) ≤ 4` containing an induced house `U = {u₁, u₂, u₃, w₁, w₂}`
(triangle `u₁-u₂-u₃` sharing edge `u₂-u₃` with 4-cycle `u₂-w₁-w₂-u₃`, no chords inside `U`).
If `G - U` admits a strong `20`-edge-coloring, then `G` admits a strong `20`-edge-coloring
(pure 6-tier greedy extension!).
-/
theorem house_reduction_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (u₁ u₂ u₃ w₁ w₂ : V)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂)
    (hu23 : u₂ ≠ u₃) (hu2w1 : u₂ ≠ w₁) (hu2w2 : u₂ ≠ w₂)
    (hu3w1 : u₃ ≠ w₁) (hu3w2 : u₃ ≠ w₂) (hw12 : w₁ ≠ w₂)
    (h_u12 : G.Adj u₁ u₂) (h_u13 : G.Adj u₁ u₃) (h_u23 : G.Adj u₂ u₃)
    (h_u2w1 : G.Adj u₂ w₁) (h_u3w2 : G.Adj u₃ w₂) (h_w12 : G.Adj w₁ w₂)
    (hno_u1w1 : ¬ G.Adj u₁ w₁) (hno_u1w2 : ¬ G.Adj u₁ w₂)
    (hno_u2w2 : ¬ G.Adj u₂ w₂) (hno_u3w1 : ¬ G.Adj u₃ w₁)
    (hcol : (G.deleteVertices ({u₁, u₂, u₃, w₁, w₂} : Finset V)).HasStrongColoring 20) :
    G.HasStrongColoring 20 := by
  let U : Finset V := {u₁, u₂, u₃, w₁, w₂}
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  obtain ⟨φ₀, hφ₀⟩ := G.partialColoring_of_deleteVertices U (by omega : 0 < 20) hcol
  -- Pick the 6 unique internal edges
  obtain ⟨e_u12, heu12_1, heu12_2, heu12_o⟩ := exists_edge_between G h_u12
  obtain ⟨e_u13, heu13_1, heu13_3, heu13_o⟩ := exists_edge_between G h_u13
  obtain ⟨e_u23, heu23_2, heu23_3, heu23_o⟩ := exists_edge_between G h_u23
  obtain ⟨e_u2w1, heu2w1_u, heu2w1_w, heu2w1_o⟩ := exists_edge_between G h_u2w1
  obtain ⟨e_u3w2, heu3w2_u, heu3w2_w, heu3w2_o⟩ := exists_edge_between G h_u3w2
  obtain ⟨e_w12, hew12_1, hew12_2, hew12_o⟩ := exists_edge_between G h_w12
  -- Outer edge sets & budgets
  let toOut (z : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∉ U)
  have hto_u1 : (toOut u₁).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U u₁ {u₂, u₃} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact h_u12; exact h_u13)
    rw [Finset.card_pair hu23] at h; exact h
  have hto_u2 : (toOut u₂).card ≤ 1 := by
    have h := card_edges_to_outside_le G hΔ U u₂ {u₁, u₃, w₁} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          exact G.adj_symm h_u12; exact h_u23; exact h_u2w1)
    have hc : ({u₁, u₃, w₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hu3w1]; simp [hu13, hu1w1]
    rw [hc] at h; exact h
  have hto_u3 : (toOut u₃).card ≤ 1 := by
    have h := card_edges_to_outside_le G hΔ U u₃ {u₁, u₂, w₂} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          exact G.adj_symm h_u13; exact G.adj_symm h_u23; exact h_u3w2)
    have hc : ({u₁, u₂, w₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hu2w2]; simp [hu12, hu1w2]
    rw [hc] at h; exact h
  have hto_w1 : (toOut w₁).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U w₁ {u₂, w₂} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_u2w1; exact h_w12)
    rw [Finset.card_pair hu2w2] at h; exact h
  have hto_w2 : (toOut w₂).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U w₂ {u₃, w₁} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_u3w2; exact G.adj_symm h_w12)
    rw [Finset.card_pair hu3w1] at h; exact h
  have htoOut_not_inc : ∀ {z₁ z₂ : V} {e : E}, z₁ ∈ U → z₂ ∈ U → z₁ ≠ z₂ → e ∈ toOut z₁ → ¬ G.Incident z₂ e := by
    intro z₁ z₂ e _ hz2U hne he hz2
    have ⟨hz1, ho⟩ := (Finset.mem_filter.mp he).2
    exact ho (G.incident_otherEnd_of_ne hz1 hz2 hne.symm ▸ hz2U)
  have hD0_noU : ∀ z ∈ U, ∀ f ∈ D₀, ¬ G.Incident z f := by
    intro z hz f hf hinc
    have hO := (Finset.mem_filter.mp hf).2
    rcases hinc with rfl | rfl; exact hO.1 hz; exact hO.2 hz
  -- Helper: classify every edge with both endpoints in `U`
  have h_inU_mem : ∀ g : E, (G.ends g).1 ∈ U → (G.ends g).2 ∈ U →
      g ∈ ({e_u12, e_u13, e_u23, e_u2w1, e_u3w2, e_w12} : Finset E) := by
    intro g h1 h2
    have hne := G.loopless g
    have hadj : G.Adj (G.ends g).1 (G.ends g).2 := ⟨g, Or.inl rfl⟩
    have hg1 : G.Incident (G.ends g).1 g := Or.inl rfl
    have hg2 : G.Incident (G.ends g).2 g := Or.inr rfl
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
      try (exact absurd (h1.trans h2.symm) hne)
    · left; exact simple_eq_of_incident_both' G hsimp hu12 (h1 ▸ hg1) (h2 ▸ hg2) heu12_1 heu12_2
    · right; left; exact simple_eq_of_incident_both' G hsimp hu13 (h1 ▸ hg1) (h2 ▸ hg2) heu13_1 heu13_3
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1w1
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1w2
    · left; exact simple_eq_of_incident_both' G hsimp hu12 (h2 ▸ hg2) (h1 ▸ hg1) heu12_1 heu12_2
    · right; right; left; exact simple_eq_of_incident_both' G hsimp hu23 (h1 ▸ hg1) (h2 ▸ hg2) heu23_2 heu23_3
    · right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu2w1 (h1 ▸ hg1) (h2 ▸ hg2) heu2w1_u heu2w1_w
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2w2
    · right; left; exact simple_eq_of_incident_both' G hsimp hu13 (h2 ▸ hg2) (h1 ▸ hg1) heu13_1 heu13_3
    · right; right; left; exact simple_eq_of_incident_both' G hsimp hu23 (h2 ▸ hg2) (h1 ▸ hg1) heu23_2 heu23_3
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u3w1
    · right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu3w2 (h1 ▸ hg1) (h2 ▸ hg2) heu3w2_u heu3w2_w
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1w1
    · right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu2w1 (h2 ▸ hg2) (h1 ▸ hg1) heu2w1_u heu2w1_w
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u3w1
    · right; right; right; right; right; exact simple_eq_of_incident_both' G hsimp hw12 (h1 ▸ hg1) (h2 ▸ hg2) hew12_1 hew12_2
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1w2
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2w2
    · right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu3w2 (h2 ▸ hg2) (h1 ▸ hg1) heu3w2_u heu3w2_w
    · right; right; right; right; right; exact simple_eq_of_incident_both' G hsimp hw12 (h2 ▸ hg2) (h1 ▸ hg1) hew12_1 hew12_2
  -- Helper: classify neighbors inside `U` for each vertex of `U`
  have hu1_inU : ∀ g : E, G.Incident u₁ g → G.otherEnd u₁ g ∈ U → G.otherEnd u₁ g = u₂ ∨ G.otherEnd u₁ g = u₃ := by
    intro g hgu hgo
    have hadj : G.Adj u₁ (G.otherEnd u₁ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h
    · exact absurd h (G.otherEnd_ne hgu)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hadj) hno_u1w1
    · exact absurd (h ▸ hadj) hno_u1w2
  have hu2_inU : ∀ g : E, G.Incident u₂ g → G.otherEnd u₂ g ∈ U →
      G.otherEnd u₂ g = u₁ ∨ G.otherEnd u₂ g = u₃ ∨ G.otherEnd u₂ g = w₁ := by
    intro g hgu hgo
    have hadj : G.Adj u₂ (G.otherEnd u₂ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h
    · exact Or.inl h
    · exact absurd h (G.otherEnd_ne hgu)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hadj) hno_u2w2
  have hu3_inU : ∀ g : E, G.Incident u₃ g → G.otherEnd u₃ g ∈ U →
      G.otherEnd u₃ g = u₁ ∨ G.otherEnd u₃ g = u₂ ∨ G.otherEnd u₃ g = w₂ := by
    intro g hgu hgo
    have hadj : G.Adj u₃ (G.otherEnd u₃ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (G.otherEnd_ne hgu)
    · exact absurd (h ▸ hadj) hno_u3w1
    · exact Or.inr (Or.inr h)
  have hw1_inU : ∀ g : E, G.Incident w₁ g → G.otherEnd w₁ g ∈ U → G.otherEnd w₁ g = u₂ ∨ G.otherEnd w₁ g = w₂ := by
    intro g hgw hgo
    have hadj : G.Adj w₁ (G.otherEnd w₁ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw).symm, g, hgw, G.otherEnd_incident hgw⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1w1
    · exact Or.inl h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u3w1
    · exact absurd h (G.otherEnd_ne hgw)
    · exact Or.inr h
  have hw2_inU : ∀ g : E, G.Incident w₂ g → G.otherEnd w₂ g ∈ U → G.otherEnd w₂ g = u₃ ∨ G.otherEnd w₂ g = w₁ := by
    intro g hgw hgo
    have hadj : G.Adj w₂ (G.otherEnd w₂ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw).symm, g, hgw, G.otherEnd_incident hgw⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1w2
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2w2
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (G.otherEnd_ne hgw)
  -- Tier 1: `T₁ = toOut w₁ ∪ toOut w₂` (≤ 4, each sees ≤ 15 in `D₀` => ≥ 5)
  let T₁ : Finset E := toOut w₁ ∪ toOut w₂
  have hT1_card : T₁.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by omega)
  have hD0_disj_T1 : Disjoint D₀ T₁ := by
    rw [Finset.disjoint_left]; intro e he0 he1
    rcases Finset.mem_union.mp he1 with h | h
    · exact hD0_noU w₁ (by simp [U]) e he0 (Finset.mem_filter.mp h).2.1
    · exact hD0_noU w₂ (by simp [U]) e he0 (Finset.mem_filter.mp h).2.1
  obtain ⟨φ₁, hφ₁, _⟩ := extend_greedy_of_card_le_avail G hφ₀ hD0_disj_T1 hT1_card (by
    intro e he
    have heD0 : e ∉ D₀ := Finset.disjoint_right.mp hD0_disj_T1 he
    have hconf_le : (D₀.filter (fun f => G.Conflict e f)).card ≤ 15 := by
      rcases Finset.mem_union.mp he with h | h
      · have ⟨hew, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₀ (by simp [U]) heo hew (G.otherEnd_incident hew) heD0
          (hD0_noU w₁ (by simp [U])) (fun g _ hgo => hD0_noU _ hgo) hto_w1
      · have ⟨hew, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₀ (by simp [U]) heo hew (G.otherEnd_incident hew) heD0
          (hD0_noU w₂ (by simp [U])) (fun g _ hgo => hD0_noU _ hgo) hto_w2
    have h := avail_card_ge_of_conflict_le G D₀ φ₀ e hconf_le; dsimp only [D₀] at h; omega)
  -- Tier 2: `T₂ = toOut u₁` (≤ 2, each sees ≤ 15 in `D₁ = D₀ ∪ T₁` => ≥ 5)
  let D₁ : Finset E := D₀ ∪ T₁
  let T₂ : Finset E := toOut u₁
  have hD1_no_tri : ∀ z ∈ ({u₁, u₂, u₃} : Finset V), ∀ f ∈ D₁, ¬ G.Incident z f := by
    intro z hz f hf hinc
    have hzU : z ∈ U := by simp [U] at hz ⊢; tauto
    rcases Finset.mem_union.mp hf with hf0 | hf1
    · exact hD0_noU z hzU f hf0 hinc
    · rcases Finset.mem_union.mp hf1 with hw1 | hw2
      · have hne : w₁ ≠ z := by
          simp at hz; rcases hz with rfl | rfl | rfl
          exact hu1w1.symm; exact hu2w1.symm; exact hu3w1.symm
        exact htoOut_not_inc (by simp [U]) hzU hne hw1 hinc
      · have hne : w₂ ≠ z := by
          simp at hz; rcases hz with rfl | rfl | rfl
          exact hu1w2.symm; exact hu2w2.symm; exact hu3w2.symm
        exact htoOut_not_inc (by simp [U]) hzU hne hw2 hinc
  have hD1_disj_T2 : Disjoint D₁ T₂ := by
    rw [Finset.disjoint_left]; intro e he1 he2
    exact hD1_no_tri u₁ (by simp) e he1 (Finset.mem_filter.mp he2).2.1
  obtain ⟨φ₂, hφ₂, _⟩ := extend_greedy_of_card_le_avail G hφ₁ hD1_disj_T2 hto_u1 (by
    intro e he
    have heD1 : e ∉ D₁ := Finset.disjoint_right.mp hD1_disj_T2 he
    have ⟨heu, heo⟩ := (Finset.mem_filter.mp he).2
    have hconf_le : (D₁.filter (fun f => G.Conflict e f)).card ≤ 15 :=
      card_boundary_conflicts_in_D_le G hΔ U D₁ (by simp [U]) heo heu (G.otherEnd_incident heu) heD1
        (hD1_no_tri u₁ (by simp))
        (fun g hgu hgo => by
          rcases hu1_inU g hgu hgo with h | h <;> exact h ▸ hD1_no_tri _ (by simp))
        hto_u1
    have h := avail_card_ge_of_conflict_le G D₁ φ₁ e hconf_le; dsimp only [D₁, D₀] at h; omega)
  -- Tier 3: `T₃ = toOut u₂ ∪ toOut u₃` (≤ 2, each sees ≤ 16 in `D₂ = D₁ ∪ T₂` => ≥ 4)
  let D₂ : Finset E := D₁ ∪ T₂
  let T₃ : Finset E := toOut u₂ ∪ toOut u₃
  have hT3_card : T₃.card ≤ 2 := le_trans (Finset.card_union_le _ _) (by omega)
  have hD2_inc : ∀ z ∈ U, D₂.filter (fun f => G.Incident z f) ⊆
      if z = u₂ ∨ z = u₃ then ∅ else toOut z := by
    intro z hz f hf
    have ⟨hfD2, hfz⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_union.mp hfD2 with hf1 | hf2
    · rcases Finset.mem_union.mp hf1 with hf0 | hfT1
      · exact absurd hfz (hD0_noU z hz f hf0)
      · rcases Finset.mem_union.mp hfT1 with hw1 | hw2
        · by_cases hzw : z = w₁
          · subst hzw; simp [hu2w1.symm, hu3w1.symm, hw1]
          · exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzw) hw1)
        · by_cases hzw : z = w₂
          · subst hzw; simp [hu2w2.symm, hu3w2.symm, hw2]
          · exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzw) hw2)
    · by_cases hzu : z = u₁
      · subst hzu; simp [T₂, hu12, hu13, hf2]
      · exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzu) hf2)
  have hD2_no_u23 : ∀ z ∈ ({u₂, u₃} : Finset V), ∀ f ∈ D₂, ¬ G.Incident z f := by
    intro z hz f hf hinc
    have hzU : z ∈ U := by simp [U] at hz ⊢; tauto
    have hmem := hD2_inc z hzU (Finset.mem_filter.mpr ⟨hf, hinc⟩)
    simp at hz; rcases hz with rfl | rfl <;> simp at hmem
  have hD2_disj_T3 : Disjoint D₂ T₃ := by
    rw [Finset.disjoint_left]; intro e he2 he3
    rcases Finset.mem_union.mp he3 with h | h
    · exact hD2_no_u23 u₂ (by simp) e he2 (Finset.mem_filter.mp h).2.1
    · exact hD2_no_u23 u₃ (by simp) e he2 (Finset.mem_filter.mp h).2.1
  obtain ⟨φ₃, hφ₃, _⟩ := extend_greedy_of_card_le_avail G hφ₂ hD2_disj_T3 hT3_card (by
    intro e he
    have heD2 : e ∉ D₂ := Finset.disjoint_right.mp hD2_disj_T3 he
    have hconf_le : (D₂.filter (fun f => G.Conflict e f)).card ≤ 16 := by
      rcases Finset.mem_union.mp he with h | h
      · have ⟨heu2, heo⟩ := (Finset.mem_filter.mp h).2
        set x := G.otherEnd u₂ e
        have hne : u₂ ≠ x := (G.otherEnd_ne heu2).symm
        have hex : G.Incident x e := G.otherEnd_incident heu2
        refine le_trans (card_conflict_le_of_parts G D₂ hne heu2 hex
          (a := 0) (b := 3) (c := 4) (d := 9) ?_ (card_incD_le_sub_one G D₂ hΔ hex heD2) ?_
          (card_n2D_le G D₂ hΔ hex)) (by omega)
        · exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (hD2_no_u23 u₂ (by simp))))
        · have hsub : ((Finset.univ.filter (fun g : E => G.Incident u₂ g)).erase e).biUnion
              (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g) ⊆
              toOut u₁ ∪ toOut w₁ := by
            intro f hf
            obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
            have ⟨hge, hgu2'⟩ := Finset.mem_erase.mp hg
            have hgu2 := (Finset.mem_filter.mp hgu2').2
            have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg
            have ⟨hfD2, hfinc⟩ := Finset.mem_filter.mp hfd
            by_cases hgo : G.otherEnd u₂ g ∈ U
            · rcases hu2_inU g hgu2 hgo with ho | ho | ho
              · have hm := hD2_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hfD2, ho ▸ hfinc⟩)
                simp [hu12, hu13] at hm; exact Finset.mem_union_left _ hm
              · exact absurd (ho ▸ hfinc) (hD2_no_u23 u₃ (by simp) f hfD2)
              · have hm := hD2_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hfD2, ho ▸ hfinc⟩)
                simp [hu2w1.symm, hu3w1.symm] at hm; exact Finset.mem_union_right _ hm
            · -- `g ∈ toOut u₂`, `e ∈ toOut u₂`, `g ≠ e`, contradicting `(toOut u₂).card ≤ 1`!
              have hg_in : g ∈ toOut u₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu2, hgo⟩
              have hpair : ({e, g} : Finset E) ⊆ toOut u₂ := by
                intro y hy; simp at hy; rcases hy with rfl | rfl; exact h; exact hg_in
              have h2 := Finset.card_le_card hpair
              rw [Finset.card_pair hge.symm] at h2; omega
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
      · have ⟨heu3, heo⟩ := (Finset.mem_filter.mp h).2
        set x := G.otherEnd u₃ e
        have hne : u₃ ≠ x := (G.otherEnd_ne heu3).symm
        have hex : G.Incident x e := G.otherEnd_incident heu3
        refine le_trans (card_conflict_le_of_parts G D₂ hne heu3 hex
          (a := 0) (b := 3) (c := 4) (d := 9) ?_ (card_incD_le_sub_one G D₂ hΔ hex heD2) ?_
          (card_n2D_le G D₂ hΔ hex)) (by omega)
        · exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (hD2_no_u23 u₃ (by simp))))
        · have hsub : ((Finset.univ.filter (fun g : E => G.Incident u₃ g)).erase e).biUnion
              (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd u₃ g) f)).erase g) ⊆
              toOut u₁ ∪ toOut w₂ := by
            intro f hf
            obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
            have ⟨hge, hgu3'⟩ := Finset.mem_erase.mp hg
            have hgu3 := (Finset.mem_filter.mp hgu3').2
            have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg
            have ⟨hfD2, hfinc⟩ := Finset.mem_filter.mp hfd
            by_cases hgo : G.otherEnd u₃ g ∈ U
            · rcases hu3_inU g hgu3 hgo with ho | ho | ho
              · have hm := hD2_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hfD2, ho ▸ hfinc⟩)
                simp [hu12, hu13] at hm; exact Finset.mem_union_left _ hm
              · exact absurd (ho ▸ hfinc) (hD2_no_u23 u₂ (by simp) f hfD2)
              · have hm := hD2_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hfD2, ho ▸ hfinc⟩)
                simp [hu2w2.symm, hu3w2.symm] at hm; exact Finset.mem_union_right _ hm
            · have hg_in : g ∈ toOut u₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu3, hgo⟩
              have hpair : ({e, g} : Finset E) ⊆ toOut u₃ := by
                intro y hy; simp at hy; rcases hy with rfl | rfl; exact h; exact hg_in
              have h2 := Finset.card_le_card hpair
              rw [Finset.card_pair hge.symm] at h2; omega
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have h := avail_card_ge_of_conflict_le G D₂ φ₂ e hconf_le; dsimp only [D₂, D₁, D₀] at h; omega)
  -- Now `D₃ = D₂ ∪ T₃` contains ALL outer edges and NO internal edges!
  let D₃ : Finset E := D₂ ∪ T₃
  have hD3_inc : ∀ z ∈ U, D₃.filter (fun f => G.Incident z f) ⊆ toOut z := by
    intro z hz f hf
    have ⟨hf3, hfz⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_union.mp hf3 with hf2 | hfT3
    · have hm := hD2_inc z hz (Finset.mem_filter.mpr ⟨hf2, hfz⟩)
      split_ifs at hm with h23
      · simp at hm
      · exact hm
    · rcases Finset.mem_union.mp hfT3 with hu2 | hu3
      · by_cases hzu : z = u₂; exact hzu ▸ hu2
        exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzu) hu2)
      · by_cases hzu : z = u₃; exact hzu ▸ hu3
        exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzu) hu3)
  have hD3_not_inU : ∀ e : E, (G.ends e).1 ∈ U → (G.ends e).2 ∈ U → e ∉ D₃ := by
    intro e h1 h2 he3
    have hm := hD3_inc (G.ends e).1 h1 (Finset.mem_filter.mpr ⟨he3, Or.inl rfl⟩)
    have ho : G.otherEnd (G.ends e).1 e = (G.ends e).2 := by unfold otherEnd; simp
    exact (Finset.mem_filter.mp hm).2.2 (ho ▸ h2)
  have he_not_D3 : ∀ {e : E} {a b : V}, a ∈ U → b ∈ U → a ≠ b → G.Incident a e → G.Incident b e → e ∉ D₃ := by
    intro e a b ha hb hne hea heb he3
    have hm := hD3_inc a ha (Finset.mem_filter.mpr ⟨he3, hea⟩)
    exact (Finset.mem_filter.mp hm).2.2 (G.incident_otherEnd_of_ne hea heb hne.symm ▸ hb)
  -- Tier 4: `{e_w12}` on `D₃` (conflicts ≤ 18 => ≥ 2 ≥ 1)
  have hew12_not_D3 : e_w12 ∉ D₃ := he_not_D3 (by simp [U]) (by simp [U]) hw12 hew12_1 hew12_2
  obtain ⟨φ₄, hφ₄, _⟩ := extend_single_of_avail_pos G hφ₃ hew12_not_D3 (by
    have hconf_le : (D₃.filter (fun f => G.Conflict e_w12 f)).card ≤ 18 := by
      refine le_trans (card_conflict_le_of_parts G D₃ hw12 hew12_1 hew12_2 (a := 2) (b := 2) (c := 7) (d := 7)
        (le_trans (Finset.card_le_card (hD3_inc w₁ (by simp [U]))) hto_w1)
        (le_trans (Finset.card_le_card (hD3_inc w₂ (by simp [U]))) hto_w2) ?_ ?_) (by omega)
      · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₁ g)).erase e_w12).biUnion
            (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) ⊆
            toOut u₂ ∪ (toOut w₁).biUnion (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) := by
          intro f hf
          obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
          have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg
          have hgw := (Finset.mem_filter.mp hgw').2
          by_cases hgo : G.otherEnd w₁ g ∈ U
          · rcases hw1_inU g hgw hgo with ho | ho
            · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg
              have ⟨hf3, hfinc⟩ := Finset.mem_filter.mp hfd
              exact Finset.mem_union_left _ (hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩))
            · exact absurd (simple_eq_of_incident_both' G hsimp hw12 hgw (ho ▸ G.otherEnd_incident hgw) hew12_1 hew12_2) hge
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩)
        have hN := card_n2_out_le G D₃ hΔ w₁ (toOut w₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
      · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₂ g)).erase e_w12).biUnion
            (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g) ⊆
            toOut u₃ ∪ (toOut w₂).biUnion (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g) := by
          intro f hf
          obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
          have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg
          have hgw := (Finset.mem_filter.mp hgw').2
          by_cases hgo : G.otherEnd w₂ g ∈ U
          · rcases hw2_inU g hgw hgo with ho | ho
            · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg
              have ⟨hf3, hfinc⟩ := Finset.mem_filter.mp hfd
              exact Finset.mem_union_left _ (hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩))
            · exact absurd (simple_eq_of_incident_both' G hsimp hw12 (ho ▸ G.otherEnd_incident hgw) hgw hew12_1 hew12_2) hge
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩)
        have hN := card_n2_out_le G D₃ hΔ w₂ (toOut w₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have h := avail_card_ge_of_conflict_le G D₃ φ₃ e_w12 hconf_le; dsimp only [D₃, D₂, D₁, D₀] at h; omega)
  -- Tier 5: `T₅ = {e_u2w1, e_u3w2}` (≤ 2) on `D₄ = D₃ ∪ {e_w12}` (each sees ≤ 18 => ≥ 2)
  let D₄ : Finset E := D₃ ∪ {e_w12}
  let T₅ : Finset E := {e_u2w1, e_u3w2}
  have hT5_card : T₅.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
  have hne_u2w1_w12 : e_u2w1 ≠ e_w12 := fun h => hu2w2 (by
    have h1 := G.incident_otherEnd_of_ne heu2w1_w heu2w1_u hu2w1
    have h2 := G.incident_otherEnd_of_ne hew12_1 hew12_2 hw12.symm
    rw [h] at h1; exact h1.trans h2.symm)
  have hne_u3w2_w12 : e_u3w2 ≠ e_w12 := fun h => hu3w1 (by
    have h1 := G.incident_otherEnd_of_ne heu3w2_w heu3w2_u hu3w2
    have h2 := G.incident_otherEnd_of_ne hew12_2 hew12_1 hw12
    rw [h] at h1; exact h1.trans h2.symm)
  have hD4_disj_T5 : Disjoint D₄ T₅ := by
    rw [Finset.disjoint_left]; intro e he4 he5
    simp only [T₅, Finset.mem_insert, Finset.mem_singleton] at he5
    rcases Finset.mem_union.mp he4 with he3 | hew
    · rcases he5 with rfl | rfl
      · exact he_not_D3 (by simp [U]) (by simp [U]) hu2w1 heu2w1_u heu2w1_w he3
      · exact he_not_D3 (by simp [U]) (by simp [U]) hu3w2 heu3w2_u heu3w2_w he3
    · have h := Finset.mem_singleton.mp hew
      rcases he5 with rfl | rfl; exact hne_u2w1_w12 h; exact hne_u3w2_w12 h
  have hD4_inc_no_w : ∀ z ∈ ({u₁, u₂, u₃} : Finset V), D₄.filter (fun f => G.Incident z f) ⊆ toOut z := by
    intro z hz f hf
    have ⟨hf4, hfz⟩ := Finset.mem_filter.mp hf
    have hzU : z ∈ U := by simp [U] at hz ⊢; tauto
    rcases Finset.mem_union.mp hf4 with hf3 | hfw
    · exact hD3_inc z hzU (Finset.mem_filter.mpr ⟨hf3, hfz⟩)
    · rw [Finset.mem_singleton.mp hfw] at hfz
      have hne1 : z ≠ w₁ := by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hne2 : z ≠ w₂ := by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have := G.incident_otherEnd_of_ne hew12_1 hfz hne1 |>.trans hew12_o
      exact absurd this hne2
  obtain ⟨φ₅, hφ₅, _⟩ := extend_greedy_of_card_le_avail G hφ₄ hD4_disj_T5 hT5_card (by
    intro e he
    have hconf_le : (D₄.filter (fun f => G.Conflict e f)).card ≤ 18 := by
      simp only [T₅, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with heq | heq <;> rw [heq]
      · refine le_trans (card_conflict_le_of_parts G D₄ hu2w1 heu2w1_u heu2w1_w (a := 1) (b := 3) (c := 6) (d := 8)
          (le_trans (Finset.card_le_card (hD4_inc_no_w u₂ (by simp))) hto_u2) ?_ ?_ ?_) (by omega)
        · have hsub : D₄.filter (fun f => G.Incident w₁ f) ⊆ {e_w12} ∪ toOut w₁ := by
            intro f hf; have ⟨hf4, hfw⟩ := Finset.mem_filter.mp hf
            rcases Finset.mem_union.mp hf4 with hf3 | hfe
            · exact Finset.mem_union_right _ (hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, hfw⟩))
            · exact Finset.mem_union_left _ hfe
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by simp; omega))
        · have hsub : ((Finset.univ.filter (fun g : E => G.Incident u₂ g)).erase e_u2w1).biUnion
              (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g) ⊆
              toOut u₁ ∪ toOut u₃ ∪ (toOut u₂).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g) := by
            intro f hf
            obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
            have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg
            have hgu := (Finset.mem_filter.mp hgu').2
            by_cases hgo : G.otherEnd u₂ g ∈ U
            · rcases hu2_inU g hgu hgo with ho | ho | ho
              · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf4, hfinc⟩ := Finset.mem_filter.mp hfd
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD4_inc_no_w u₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩)))
              · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf4, hfinc⟩ := Finset.mem_filter.mp hfd
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD4_inc_no_w u₃ (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩)))
              · exact absurd (simple_eq_of_incident_both' G hsimp hu2w1 hgu (ho ▸ G.otherEnd_incident hgu) heu2w1_u heu2w1_w) hge
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩)
          have hN := card_n2_out_le G D₄ hΔ u₂ (toOut u₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le (toOut u₁ ∪ toOut u₃) ((toOut u₂).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g))
          have h3 := Finset.card_union_le (toOut u₁) (toOut u₃); omega
        · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₁ g)).erase e_u2w1).biUnion
              (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) ⊆
              toOut w₂ ∪ (toOut w₁).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) := by
            intro f hf
            obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
            have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg
            have hgw := (Finset.mem_filter.mp hgw').2
            by_cases hgo : G.otherEnd w₁ g ∈ U
            · rcases hw1_inU g hgw hgo with ho | ho
              · exact absurd (simple_eq_of_incident_both' G hsimp hu2w1 (ho ▸ G.otherEnd_incident hgw) hgw heu2w1_u heu2w1_w) hge
              · have ⟨hfg_ne, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf4, hfinc⟩ := Finset.mem_filter.mp hfd
                have hgw12 : g = e_w12 := simple_eq_of_incident_both' G hsimp hw12 hgw (ho ▸ G.otherEnd_incident hgw) hew12_1 hew12_2
                rcases Finset.mem_union.mp hf4 with hf3 | hfw
                · exact Finset.mem_union_left _ (hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩))
                · exact absurd ((Finset.mem_singleton.mp hfw).trans hgw12.symm) hfg_ne
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩)
          have hN := card_n2_out_le G D₄ hΔ w₁ (toOut w₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
      · refine le_trans (card_conflict_le_of_parts G D₄ hu3w2 heu3w2_u heu3w2_w (a := 1) (b := 3) (c := 6) (d := 8)
          (le_trans (Finset.card_le_card (hD4_inc_no_w u₃ (by simp))) hto_u3) ?_ ?_ ?_) (by omega)
        · have hsub : D₄.filter (fun f => G.Incident w₂ f) ⊆ {e_w12} ∪ toOut w₂ := by
            intro f hf; have ⟨hf4, hfw⟩ := Finset.mem_filter.mp hf
            rcases Finset.mem_union.mp hf4 with hf3 | hfe
            · exact Finset.mem_union_right _ (hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, hfw⟩))
            · exact Finset.mem_union_left _ hfe
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by simp; omega))
        · have hsub : ((Finset.univ.filter (fun g : E => G.Incident u₃ g)).erase e_u3w2).biUnion
              (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₃ g) f)).erase g) ⊆
              toOut u₁ ∪ toOut u₂ ∪ (toOut u₃).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₃ g) f)).erase g) := by
            intro f hf
            obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
            have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg
            have hgu := (Finset.mem_filter.mp hgu').2
            by_cases hgo : G.otherEnd u₃ g ∈ U
            · rcases hu3_inU g hgu hgo with ho | ho | ho
              · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf4, hfinc⟩ := Finset.mem_filter.mp hfd
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD4_inc_no_w u₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩)))
              · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf4, hfinc⟩ := Finset.mem_filter.mp hfd
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD4_inc_no_w u₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩)))
              · exact absurd (simple_eq_of_incident_both' G hsimp hu3w2 hgu (ho ▸ G.otherEnd_incident hgu) heu3w2_u heu3w2_w) hge
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩)
          have hN := card_n2_out_le G D₄ hΔ u₃ (toOut u₃) (fun g hg => (Finset.mem_filter.mp hg).2.1)
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le (toOut u₁ ∪ toOut u₂) ((toOut u₃).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₃ g) f)).erase g))
          have h3 := Finset.card_union_le (toOut u₁) (toOut u₂); omega
        · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₂ g)).erase e_u3w2).biUnion
              (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g) ⊆
              toOut w₁ ∪ (toOut w₂).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g) := by
            intro f hf
            obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
            have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg
            have hgw := (Finset.mem_filter.mp hgw').2
            by_cases hgo : G.otherEnd w₂ g ∈ U
            · rcases hw2_inU g hgw hgo with ho | ho
              · exact absurd (simple_eq_of_incident_both' G hsimp hu3w2 (ho ▸ G.otherEnd_incident hgw) hgw heu3w2_u heu3w2_w) hge
              · have ⟨hfg_ne, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf4, hfinc⟩ := Finset.mem_filter.mp hfd
                have hgw12 : g = e_w12 := simple_eq_of_incident_both' G hsimp hw12 (ho ▸ G.otherEnd_incident hgw) hgw hew12_1 hew12_2
                rcases Finset.mem_union.mp hf4 with hf3 | hfw
                · exact Finset.mem_union_left _ (hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩))
                · exact absurd ((Finset.mem_singleton.mp hfw).trans hgw12.symm) hfg_ne
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩)
          have hN := card_n2_out_le G D₄ hΔ w₂ (toOut w₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have h := avail_card_ge_of_conflict_le G D₄ φ₄ e hconf_le; dsimp only [D₄, D₃, D₂, D₁, D₀] at h; omega)
  -- Tier 6: color `e_u12`, then `e_u13`, then `e_u23` one by one!
  let D₅ : Finset E := D₄ ∪ T₅
  let Int5 : Finset E := {e_w12, e_u2w1, e_u3w2}
  have hInt5_card : Int5.card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (by linarith [Finset.card_insert_le e_u2w1 ({e_u3w2} : Finset E), Finset.card_singleton e_u3w2])
  -- Helper: any edge `f ∈ D₅` is either in `Int5` or in `D₃`
  have hD5_cases : ∀ f ∈ D₅, f ∈ Int5 ∨ f ∈ D₃ := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf4 | hf5
    · rcases Finset.mem_union.mp hf4 with hf3 | hfw
      · exact Or.inr hf3
      · exact Or.inl (by simp [Int5, Finset.mem_singleton.mp hfw])
    · simp only [T₅, Finset.mem_insert, Finset.mem_singleton] at hf5
      rcases hf5 with rfl | rfl <;> exact Or.inl (by simp [Int5])
  -- Distinctness of triangle edges from `Int5`
  have htri_not_Int5 : ∀ e : E, ∀ a b : V, a ∈ ({u₁, u₂, u₃} : Finset V) → b ∈ ({u₁, u₂, u₃} : Finset V) →
      a ≠ b → G.Incident a e → G.Incident b e → e ∉ Int5 := by
    intro e a b ha hb hne hea heb heI
    have hne_w1 : a ≠ w₁ ∧ b ≠ w₁ := ⟨by simp at ha; rcases ha with rfl | rfl | rfl <;> assumption,
                                       by simp at hb; rcases hb with rfl | rfl | rfl <;> assumption⟩
    have hne_w2 : a ≠ w₂ ∧ b ≠ w₂ := ⟨by simp at ha; rcases ha with rfl | rfl | rfl <;> assumption,
                                       by simp at hb; rcases hb with rfl | rfl | rfl <;> assumption⟩
    simp only [Int5, Finset.mem_insert, Finset.mem_singleton] at heI
    rcases heI with rfl | rfl | rfl
    · have := G.incident_otherEnd_of_ne hew12_1 hea hne_w1.1 |>.trans hew12_o; exact hne_w2.1 this
    · have h1 := G.incident_otherEnd_of_ne heu2w1_w hea hne_w1.1
      have h2 := G.incident_otherEnd_of_ne heu2w1_w heb hne_w1.2
      exact hne (h1.trans h2.symm)
    · have h1 := G.incident_otherEnd_of_ne heu3w2_w hea hne_w2.1
      have h2 := G.incident_otherEnd_of_ne heu3w2_w heb hne_w2.2
      exact hne (h1.trans h2.symm)
  -- Tier 6a: `e_u12` on `D₅` (cover size ≤ 18 => ≥ 2 ≥ 1)
  have heu12_not_D5 : e_u12 ∉ D₅ := fun h => by
    rcases hD5_cases e_u12 h with hI | h3
    · exact htri_not_Int5 e_u12 u₁ u₂ (by simp) (by simp) hu12 heu12_1 heu12_2 hI
    · exact he_not_D3 (by simp [U]) (by simp [U]) hu12 heu12_1 heu12_2 h3
  obtain ⟨φ₆, hφ₆, _⟩ := extend_single_of_avail_pos G hφ₅ heu12_not_D5 (by
    let N2u1 := (toOut u₁).biUnion (fun g => (D₅.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g)
    let N2u2 := (toOut u₂).biUnion (fun g => (D₅.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g)
    let Cov := Int5 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁ ∪ N2u1 ∪ N2u2
    have hsub : D₅.filter (fun f => G.Conflict e_u12 f) ⊆ Cov := by
      intro f hf
      have hf5 := (Finset.mem_filter.mp hf).1
      rcases hD5_cases f hf5 with hfI | hf3
      · simp [Cov, hfI]
      have hcov := conflict_cover_general G D₅ hu12 heu12_1 heu12_2 hf
      rcases Finset.mem_union.mp hcov with hL | hN2u2
      · rcases Finset.mem_union.mp hL with hInc | hN2u1
        · rcases Finset.mem_union.mp hInc with hI1 | hI2
          · have hm := hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI1).2⟩)
            simp [Cov, hm]
          · have hm := hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI2).2⟩)
            simp [Cov, hm]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2u1
          have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
          by_cases hgo : G.otherEnd u₁ g ∈ U
          · rcases hu1_inU g hgu hgo with ho | ho
            · exact absurd (simple_eq_of_incident_both' G hsimp hu12 hgu (ho ▸ G.otherEnd_incident hgu) heu12_1 heu12_2) hge
            · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
              have hm := hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
              simp [Cov, hm]
          · have hm : f ∈ N2u1 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
            simp [Cov, hm]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2u2
        have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
        by_cases hgo : G.otherEnd u₂ g ∈ U
        · rcases hu2_inU g hgu hgo with ho | ho | ho
          · exact absurd (simple_eq_of_incident_both' G hsimp hu12 (ho ▸ G.otherEnd_incident hgu) hgu heu12_1 heu12_2) hge
          · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            have hm := hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
            simp [Cov, hm]
          · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            have hm := hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
            simp [Cov, hm]
        · have hm : f ∈ N2u2 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hN1 := card_n2_out_le G D₅ hΔ u₁ (toOut u₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hN2 := card_n2_out_le G D₅ hΔ u₂ (toOut u₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₅.filter (fun f => G.Conflict e_u12 f)).card ≤ 18 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (Int5 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁ ∪ N2u1) N2u2
      have := Finset.card_union_le (Int5 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁) N2u1
      have := Finset.card_union_le (Int5 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃) (toOut w₁)
      have := Finset.card_union_le (Int5 ∪ toOut u₁ ∪ toOut u₂) (toOut u₃)
      have := Finset.card_union_le (Int5 ∪ toOut u₁) (toOut u₂)
      have := Finset.card_union_le Int5 (toOut u₁)
      change N2u1.card ≤ (toOut u₁).card * 3 at hN1
      change N2u2.card ≤ (toOut u₂).card * 3 at hN2
      omega
    have h := avail_card_ge_of_conflict_le G D₅ φ₅ e_u12 hconf_le; dsimp only [D₅, D₄, D₃, D₂, D₁, D₀] at h; omega)
  -- Tier 6b: `e_u13` on `D₆ = D₅ ∪ {e_u12}` (cover size ≤ 19 => ≥ 1)
  let D₆ : Finset E := D₅ ∪ {e_u12}
  let Int6 : Finset E := insert e_u12 Int5
  have hInt6_card : Int6.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by omega)
  have hD6_cases : ∀ f ∈ D₆, f ∈ Int6 ∨ f ∈ D₃ := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf5 | hfe
    · rcases hD5_cases f hf5 with hI | h3
      · exact Or.inl (Finset.mem_insert_of_mem hI)
      · exact Or.inr h3
    · exact Or.inl (Finset.mem_singleton.mp hfe ▸ Finset.mem_insert_self _ _)
  have hne_u13_u12 : e_u13 ≠ e_u12 := fun h => hu23 (by
    have h1 := heu13_o; rw [h] at h1; exact heu12_o.symm.trans h1)
  have heu13_not_D6 : e_u13 ∉ D₆ := fun h => by
    rcases Finset.mem_union.mp h with h5 | h12
    · rcases hD5_cases e_u13 h5 with hI | h3
      · exact htri_not_Int5 e_u13 u₁ u₃ (by simp) (by simp) hu13 heu13_1 heu13_3 hI
      · exact he_not_D3 (by simp [U]) (by simp [U]) hu13 heu13_1 heu13_3 h3
    · exact hne_u13_u12 (Finset.mem_singleton.mp h12)
  obtain ⟨φ₇, hφ₇, _⟩ := extend_single_of_avail_pos G hφ₆ heu13_not_D6 (by
    let N2u1 := (toOut u₁).biUnion (fun g => (D₆.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g)
    let N2u3 := (toOut u₃).biUnion (fun g => (D₆.filter (fun f => G.Incident (G.otherEnd u₃ g) f)).erase g)
    let Cov := Int6 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₂ ∪ N2u1 ∪ N2u3
    have hsub : D₆.filter (fun f => G.Conflict e_u13 f) ⊆ Cov := by
      intro f hf
      have hf6 := (Finset.mem_filter.mp hf).1
      rcases hD6_cases f hf6 with hfI | hf3
      · simp [Cov, hfI]
      have hcov := conflict_cover_general G D₆ hu13 heu13_1 heu13_3 hf
      rcases Finset.mem_union.mp hcov with hL | hN2u3
      · rcases Finset.mem_union.mp hL with hInc | hN2u1
        · rcases Finset.mem_union.mp hInc with hI1 | hI3
          · have hm := hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI1).2⟩)
            simp [Cov, hm]
          · have hm := hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI3).2⟩)
            simp [Cov, hm]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2u1
          have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
          by_cases hgo : G.otherEnd u₁ g ∈ U
          · rcases hu1_inU g hgu hgo with ho | ho
            · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
              have hm := hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
              simp [Cov, hm]
            · exact absurd (simple_eq_of_incident_both' G hsimp hu13 hgu (ho ▸ G.otherEnd_incident hgu) heu13_1 heu13_3) hge
          · have hm : f ∈ N2u1 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
            simp [Cov, hm]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2u3
        have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
        by_cases hgo : G.otherEnd u₃ g ∈ U
        · rcases hu3_inU g hgu hgo with ho | ho | ho
          · exact absurd (simple_eq_of_incident_both' G hsimp hu13 (ho ▸ G.otherEnd_incident hgu) hgu heu13_1 heu13_3) hge
          · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            have hm := hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
            simp [Cov, hm]
          · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            have hm := hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
            simp [Cov, hm]
        · have hm : f ∈ N2u3 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hN1 := card_n2_out_le G D₆ hΔ u₁ (toOut u₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hN3 := card_n2_out_le G D₆ hΔ u₃ (toOut u₃) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₆.filter (fun f => G.Conflict e_u13 f)).card ≤ 19 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (Int6 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₂ ∪ N2u1) N2u3
      have := Finset.card_union_le (Int6 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₂) N2u1
      have := Finset.card_union_le (Int6 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃) (toOut w₂)
      have := Finset.card_union_le (Int6 ∪ toOut u₁ ∪ toOut u₂) (toOut u₃)
      have := Finset.card_union_le (Int6 ∪ toOut u₁) (toOut u₂)
      have := Finset.card_union_le Int6 (toOut u₁)
      change N2u1.card ≤ (toOut u₁).card * 3 at hN1
      change N2u3.card ≤ (toOut u₃).card * 3 at hN3
      omega
    have h := avail_card_ge_of_conflict_le G D₆ φ₆ e_u13 hconf_le; dsimp only [D₆, D₅, D₄, D₃, D₂, D₁, D₀] at h; omega)
  -- Tier 6c: `e_u23` on `D₇ = D₆ ∪ {e_u13}` (cover size ≤ 19 => ≥ 1)
  let D₇ : Finset E := D₆ ∪ {e_u13}
  let Int7 : Finset E := insert e_u13 Int6
  have hInt7_card : Int7.card ≤ 5 := le_trans (Finset.card_insert_le _ _) (by omega)
  have hD7_cases : ∀ f ∈ D₇, f ∈ Int7 ∨ f ∈ D₃ := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf6 | hfe
    · rcases hD6_cases f hf6 with hI | h3
      · exact Or.inl (Finset.mem_insert_of_mem hI)
      · exact Or.inr h3
    · exact Or.inl (Finset.mem_singleton.mp hfe ▸ Finset.mem_insert_self _ _)
  have hne_u23_u12 : e_u23 ≠ e_u12 := fun h => hu13 (by
    have h1 := G.incident_otherEnd_of_ne heu23_2 heu23_3 hu23.symm
    have h2 := G.incident_otherEnd_of_ne heu12_2 heu12_1 hu12
    rw [h] at h1; exact h2.trans h1.symm)
  have hne_u23_u13 : e_u23 ≠ e_u13 := fun h => hu12 (by
    have h1 := G.incident_otherEnd_of_ne heu23_3 heu23_2 hu23
    have h2 := G.incident_otherEnd_of_ne heu13_3 heu13_1 hu13
    rw [h] at h1; exact h2.trans h1.symm)
  have heu23_not_D7 : e_u23 ∉ D₇ := fun h => by
    rcases Finset.mem_union.mp h with h6 | h13
    · rcases Finset.mem_union.mp h6 with h5 | h12
      · rcases hD5_cases e_u23 h5 with hI | h3
        · exact htri_not_Int5 e_u23 u₂ u₃ (by simp) (by simp) hu23 heu23_2 heu23_3 hI
        · exact he_not_D3 (by simp [U]) (by simp [U]) hu23 heu23_2 heu23_3 h3
      · exact hne_u23_u12 (Finset.mem_singleton.mp h12)
    · exact hne_u23_u13 (Finset.mem_singleton.mp h13)
  obtain ⟨φ₈, hφ₈, _⟩ := extend_single_of_avail_pos G hφ₇ heu23_not_D7 (by
    let N2u2 := (toOut u₂).biUnion (fun g => (D₇.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g)
    let N2u3 := (toOut u₃).biUnion (fun g => (D₇.filter (fun f => G.Incident (G.otherEnd u₃ g) f)).erase g)
    let Cov := Int7 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁ ∪ toOut w₂ ∪ N2u2 ∪ N2u3
    have hsub : D₇.filter (fun f => G.Conflict e_u23 f) ⊆ Cov := by
      intro f hf
      have hf7 := (Finset.mem_filter.mp hf).1
      rcases hD7_cases f hf7 with hfI | hf3
      · simp [Cov, hfI]
      have hcov := conflict_cover_general G D₇ hu23 heu23_2 heu23_3 hf
      rcases Finset.mem_union.mp hcov with hL | hN2u3
      · rcases Finset.mem_union.mp hL with hInc | hN2u2
        · rcases Finset.mem_union.mp hInc with hI2 | hI3
          · have hm := hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI2).2⟩)
            simp [Cov, hm]
          · have hm := hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI3).2⟩)
            simp [Cov, hm]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2u2
          have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
          by_cases hgo : G.otherEnd u₂ g ∈ U
          · rcases hu2_inU g hgu hgo with ho | ho | ho
            · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
              have hm := hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
              simp [Cov, hm]
            · exact absurd (simple_eq_of_incident_both' G hsimp hu23 hgu (ho ▸ G.otherEnd_incident hgu) heu23_2 heu23_3) hge
            · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
              have hm := hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
              simp [Cov, hm]
          · have hm : f ∈ N2u2 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
            simp [Cov, hm]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2u3
        have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
        by_cases hgo : G.otherEnd u₃ g ∈ U
        · rcases hu3_inU g hgu hgo with ho | ho | ho
          · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            have hm := hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
            simp [Cov, hm]
          · exact absurd (simple_eq_of_incident_both' G hsimp hu23 (ho ▸ G.otherEnd_incident hgu) hgu heu23_2 heu23_3) hge
          · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            have hm := hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)
            simp [Cov, hm]
        · have hm : f ∈ N2u3 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hN2 := card_n2_out_le G D₇ hΔ u₂ (toOut u₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hN3 := card_n2_out_le G D₇ hΔ u₃ (toOut u₃) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₇.filter (fun f => G.Conflict e_u23 f)).card ≤ 19 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (Int7 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁ ∪ toOut w₂ ∪ N2u2) N2u3
      have := Finset.card_union_le (Int7 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁ ∪ toOut w₂) N2u2
      have := Finset.card_union_le (Int7 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁) (toOut w₂)
      have := Finset.card_union_le (Int7 ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃) (toOut w₁)
      have := Finset.card_union_le (Int7 ∪ toOut u₁ ∪ toOut u₂) (toOut u₃)
      have := Finset.card_union_le (Int7 ∪ toOut u₁) (toOut u₂)
      have := Finset.card_union_le Int7 (toOut u₁)
      change N2u2.card ≤ (toOut u₂).card * 3 at hN2
      change N2u3.card ≤ (toOut u₃).card * 3 at hN3
      omega
    have h := avail_card_ge_of_conflict_le G D₇ φ₇ e_u23 hconf_le; dsimp only [D₇, D₆, D₅, D₄, D₃, D₂, D₁, D₀] at h; omega)
  -- Show `D₇ ∪ {e_u23} = Finset.univ`!
  have huniv : D₇ ∪ {e_u23} = Finset.univ := by
    ext e; simp only [Finset.mem_univ, iff_true]
    have mem_D0 : e ∈ D₀ → e ∈ D₇ ∪ {e_u23} := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ h)))))))
    have mem_T1 : e ∈ T₁ → e ∈ D₇ ∪ {e_u23} := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ h)))))))
    have mem_T2 : e ∈ T₂ → e ∈ D₇ ∪ {e_u23} := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ h))))))
    have mem_T3 : e ∈ T₃ → e ∈ D₇ ∪ {e_u23} := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))))
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · have hm := h_inU_mem e h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))
    · have hmem : e ∈ toOut (G.ends e).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ?_⟩
        have ho : G.otherEnd (G.ends e).1 e = (G.ends e).2 := by unfold otherEnd; simp
        rwa [ho]
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hmem
      · exact mem_T2 hmem
      · exact mem_T3 (Finset.mem_union_left _ hmem)
      · exact mem_T3 (Finset.mem_union_right _ hmem)
      · exact mem_T1 (Finset.mem_union_left _ hmem)
      · exact mem_T1 (Finset.mem_union_right _ hmem)
    · have hmem : e ∈ toOut (G.ends e).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ?_⟩
        have ho : G.otherEnd (G.ends e).2 e = (G.ends e).1 := by unfold otherEnd; simp [G.loopless e]
        rwa [ho]
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2 <;> rw [h2] at hmem
      · exact mem_T2 hmem
      · exact mem_T3 (Finset.mem_union_left _ hmem)
      · exact mem_T3 (Finset.mem_union_right _ hmem)
      · exact mem_T1 (Finset.mem_union_left _ hmem)
      · exact mem_T1 (Finset.mem_union_right _ hmem)
    · exact mem_D0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  exact ⟨φ₈, G.isStrongColoring_of_partial_univ (by rw [← huniv]; exact hφ₈)⟩

/-- **Minimal Counterexample is House-Free at `k = 20` (`Δ ≤ 4`, Unconditional):**
    No triangle shares an edge with a 4-cycle (equivalently, every triangle's 6 outer neighbors
    are pairwise distinct and form an independent set!). -/
theorem minimal_counterexample_no_house_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (u₁ u₂ u₃ w₁ w₂ : V)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂)
    (hu23 : u₂ ≠ u₃) (hu2w1 : u₂ ≠ w₁) (hu2w2 : u₂ ≠ w₂)
    (hu3w1 : u₃ ≠ w₁) (hu3w2 : u₃ ≠ w₂) (hw12 : w₁ ≠ w₂)
    (h_u12 : G.Adj u₁ u₂) (h_u13 : G.Adj u₁ u₃) (h_u23 : G.Adj u₂ u₃)
    (h_u2w1 : G.Adj u₂ w₁) (h_u3w2 : G.Adj u₃ w₂) (h_w12 : G.Adj w₁ w₂) : False := by
  have hsimp : G.IsSimple := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  -- Every chord inside the house creates a diamond, eliminated by `minimal_counterexample_no_diamond_19`!
  have hno_u1w1 : ¬ G.Adj u₁ w₁ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₁ u₂ u₃ w₁
      hu12 hu13 hu1w1 hu23 hu2w1 hu3w1 h_u12 h_u13 h h_u23 h_u2w1
  have hno_u1w2 : ¬ G.Adj u₁ w₂ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₁ u₃ u₂ w₂
      hu13 hu12 hu1w2 hu23.symm hu3w2 hu2w2 h_u13 h_u12 h (G.adj_symm h_u23) h_u3w2
  have hno_u2w2 : ¬ G.Adj u₂ w₂ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₂ u₃ u₁ w₂
      hu23 hu12.symm hu2w2 hu13.symm hu3w2 hu1w2 h_u23 (G.adj_symm h_u12) h (G.adj_symm h_u13) h_u3w2
  have hno_u3w1 : ¬ G.Adj u₃ w₁ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₃ u₂ u₁ w₁
      hu23.symm hu13.symm hu3w1 hu12.symm hu2w1 hu1w1 (G.adj_symm h_u23) (G.adj_symm h_u13) h (G.adj_symm h_u12) h_u2w1
  let U : Finset V := {u₁, u₂, u₃, w₁, w₂}
  have hcol := hmin _ _ (G.deleteVertices U) (G.deleteVertices_maxDegreeLe U hΔ)
    (G.deleteVertices_size_lt U ⟨u₁, by simp [U]⟩)
  exact hcounter (house_reduction_20 G hsimp hΔ u₁ u₂ u₃ w₁ w₂
    hu12 hu13 hu1w1 hu1w2 hu23 hu2w1 hu2w2 hu3w1 hu3w2 hw12
    h_u12 h_u13 h_u23 h_u2w1 h_u3w2 h_w12 hno_u1w1 hno_u1w2 hno_u2w2 hno_u3w1 hcol)

/-! ### Part 2: Unconditional Dumbbell Reduction (`Δ ≤ 4, k = 20`) -/

/--
**Dumbbell Reduction (`Δ ≤ 4, k = 20`):**
Let `G` be a simple graph with `Δ(G) ≤ 4` containing an induced dumbbell
`U = {u₁, u₂, u₃, w₁, w₂, w₃}` (two vertex-disjoint triangles joined by a single bridge `u₁-w₁`,
with no other cross-edges between them). If `G - U` admits a strong `20`-edge-coloring, then `G`
admits a strong `20`-edge-coloring.
-/
theorem dumbbell_reduction_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (u₁ u₂ u₃ w₁ w₂ w₃ : V)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂) (hu1w3 : u₁ ≠ w₃)
    (hu2w1 : u₂ ≠ w₁) (hu2w2 : u₂ ≠ w₂) (hu2w3 : u₂ ≠ w₃)
    (hu3w1 : u₃ ≠ w₁) (hu3w2 : u₃ ≠ w₂) (hu3w3 : u₃ ≠ w₃)
    (h_u12 : G.Adj u₁ u₂) (h_u13 : G.Adj u₁ u₃) (h_u23 : G.Adj u₂ u₃)
    (h_w12 : G.Adj w₁ w₂) (h_w13 : G.Adj w₁ w₃) (h_w23 : G.Adj w₂ w₃)
    (h_u1w1 : G.Adj u₁ w₁)
    (hno_u1w2 : ¬ G.Adj u₁ w₂) (hno_u1w3 : ¬ G.Adj u₁ w₃)
    (hno_u2w1 : ¬ G.Adj u₂ w₁) (hno_u2w2 : ¬ G.Adj u₂ w₂) (hno_u2w3 : ¬ G.Adj u₂ w₃)
    (hno_u3w1 : ¬ G.Adj u₃ w₁) (hno_u3w2 : ¬ G.Adj u₃ w₂) (hno_u3w3 : ¬ G.Adj u₃ w₃)
    (hcol : (G.deleteVertices ({u₁, u₂, u₃, w₁, w₂, w₃} : Finset V)).HasStrongColoring 20) :
    G.HasStrongColoring 20 := by
  let U : Finset V := {u₁, u₂, u₃, w₁, w₂, w₃}
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  obtain ⟨φ₀, hφ₀⟩ := G.partialColoring_of_deleteVertices U (by omega : 0 < 20) hcol
  -- Pick the 7 internal edges
  obtain ⟨e_u12, heu12_1, heu12_2, heu12_o⟩ := exists_edge_between G h_u12
  obtain ⟨e_u13, heu13_1, heu13_3, heu13_o⟩ := exists_edge_between G h_u13
  obtain ⟨e_u23, heu23_2, heu23_3, heu23_o⟩ := exists_edge_between G h_u23
  obtain ⟨e_w12, hew12_1, hew12_2, hew12_o⟩ := exists_edge_between G h_w12
  obtain ⟨e_w13, hew13_1, hew13_3, hew13_o⟩ := exists_edge_between G h_w13
  obtain ⟨e_w23, hew23_2, hew23_3, hew23_o⟩ := exists_edge_between G h_w23
  obtain ⟨e_b, heb_u, heb_w, heb_o⟩ := exists_edge_between G h_u1w1
  -- Outer edge sets & budgets
  let toOut (z : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∉ U)
  have hto_u1 : (toOut u₁).card ≤ 1 := by
    have h := card_edges_to_outside_le G hΔ U u₁ {u₂, u₃, w₁} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl; exact h_u12; exact h_u13; exact h_u1w1)
    have hc : ({u₂, u₃, w₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hu3w1]; simp [hu23, hu2w1]
    rw [hc] at h; exact h
  have hto_u2 : (toOut u₂).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U u₂ {u₁, u₃} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_u12; exact h_u23)
    rw [Finset.card_pair hu13] at h; exact h
  have hto_u3 : (toOut u₃).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U u₃ {u₁, u₂} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_u13; exact G.adj_symm h_u23)
    rw [Finset.card_pair hu12] at h; exact h
  have hto_w1 : (toOut w₁).card ≤ 1 := by
    have h := card_edges_to_outside_le G hΔ U w₁ {w₂, w₃, u₁} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl; exact h_w12; exact h_w13; exact G.adj_symm h_u1w1)
    have hc : ({w₂, w₃, u₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hu1w3.symm]; simp [hw23, hu1w2.symm]
    rw [hc] at h; exact h
  have hto_w2 : (toOut w₂).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U w₂ {w₁, w₃} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_w12; exact h_w23)
    rw [Finset.card_pair hw13] at h; exact h
  have hto_w3 : (toOut w₃).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U w₃ {w₁, w₂} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_w13; exact G.adj_symm h_w23)
    rw [Finset.card_pair hw12] at h; exact h
  have htoOut_not_inc : ∀ {z₁ z₂ : V} {e : E}, z₁ ∈ U → z₂ ∈ U → z₁ ≠ z₂ → e ∈ toOut z₁ → ¬ G.Incident z₂ e := by
    intro z₁ z₂ e _ hz2U hne he hz2
    have ⟨hz1, ho⟩ := (Finset.mem_filter.mp he).2
    exact ho (G.incident_otherEnd_of_ne hz1 hz2 hne.symm ▸ hz2U)
  have hD0_noU : ∀ z ∈ U, ∀ f ∈ D₀, ¬ G.Incident z f := by
    intro z hz f hf hinc
    have hO := (Finset.mem_filter.mp hf).2
    rcases hinc with rfl | rfl; exact hO.1 hz; exact hO.2 hz
  -- Neighbors inside `U` for each vertex of `U`
  have hu1_inU : ∀ g : E, G.Incident u₁ g → G.otherEnd u₁ g ∈ U →
      G.otherEnd u₁ g = u₂ ∨ G.otherEnd u₁ g = u₃ ∨ G.otherEnd u₁ g = w₁ := by
    intro g hgu hgo
    have hadj : G.Adj u₁ (G.otherEnd u₁ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact absurd h (G.otherEnd_ne hgu)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hadj) hno_u1w2
    · exact absurd (h ▸ hadj) hno_u1w3
  have hu2_inU : ∀ g : E, G.Incident u₂ g → G.otherEnd u₂ g ∈ U → G.otherEnd u₂ g = u₁ ∨ G.otherEnd u₂ g = u₃ := by
    intro g hgu hgo
    have hadj : G.Adj u₂ (G.otherEnd u₂ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd h (G.otherEnd_ne hgu)
    · exact Or.inr h
    · exact absurd (h ▸ hadj) hno_u2w1
    · exact absurd (h ▸ hadj) hno_u2w2
    · exact absurd (h ▸ hadj) hno_u2w3
  have hu3_inU : ∀ g : E, G.Incident u₃ g → G.otherEnd u₃ g ∈ U → G.otherEnd u₃ g = u₁ ∨ G.otherEnd u₃ g = u₂ := by
    intro g hgu hgo
    have hadj : G.Adj u₃ (G.otherEnd u₃ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (G.otherEnd_ne hgu)
    · exact absurd (h ▸ hadj) hno_u3w1
    · exact absurd (h ▸ hadj) hno_u3w2
    · exact absurd (h ▸ hadj) hno_u3w3
  have hw1_inU : ∀ g : E, G.Incident w₁ g → G.otherEnd w₁ g ∈ U →
      G.otherEnd w₁ g = w₂ ∨ G.otherEnd w₁ g = w₃ ∨ G.otherEnd w₁ g = u₁ := by
    intro g hgw hgo
    have hadj : G.Adj w₁ (G.otherEnd w₁ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw).symm, g, hgw, G.otherEnd_incident hgw⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact Or.inr (Or.inr h)
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2w1
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u3w1
    · exact absurd h (G.otherEnd_ne hgw)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hw2_inU : ∀ g : E, G.Incident w₂ g → G.otherEnd w₂ g ∈ U → G.otherEnd w₂ g = w₁ ∨ G.otherEnd w₂ g = w₃ := by
    intro g hgw hgo
    have hadj : G.Adj w₂ (G.otherEnd w₂ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw).symm, g, hgw, G.otherEnd_incident hgw⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1w2
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2w2
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u3w2
    · exact Or.inl h
    · exact absurd h (G.otherEnd_ne hgw)
    · exact Or.inr h
  have hw3_inU : ∀ g : E, G.Incident w₃ g → G.otherEnd w₃ g ∈ U → G.otherEnd w₃ g = w₁ ∨ G.otherEnd w₃ g = w₂ := by
    intro g hgw hgo
    have hadj : G.Adj w₃ (G.otherEnd w₃ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw).symm, g, hgw, G.otherEnd_incident hgw⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1w3
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2w3
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u3w3
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (G.otherEnd_ne hgw)
  -- Classify all edges with both endpoints in `U`
  have h_inU_mem : ∀ g : E, (G.ends g).1 ∈ U → (G.ends g).2 ∈ U →
      g ∈ ({e_b, e_u23, e_w23, e_u12, e_u13, e_w12, e_w13} : Finset E) := by
    intro g h1 h2
    have hne := G.loopless g
    have hadj : G.Adj (G.ends g).1 (G.ends g).2 := ⟨g, Or.inl rfl⟩
    have hg1 : G.Incident (G.ends g).1 g := Or.inl rfl
    have hg2 : G.Incident (G.ends g).2 g := Or.inr rfl
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
      try (exact absurd (h1.trans h2.symm) hne)
    · right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu12 (h1 ▸ hg1) (h2 ▸ hg2) heu12_1 heu12_2
    · right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu13 (h1 ▸ hg1) (h2 ▸ hg2) heu13_1 heu13_3
    · left; exact simple_eq_of_incident_both' G hsimp hu1w1 (h1 ▸ hg1) (h2 ▸ hg2) heb_u heb_w
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1w2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1w3
    · right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu12 (h2 ▸ hg2) (h1 ▸ hg1) heu12_1 heu12_2
    · right; left; exact simple_eq_of_incident_both' G hsimp hu23 (h1 ▸ hg1) (h2 ▸ hg2) heu23_2 heu23_3
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2w1
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2w2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2w3
    · right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu13 (h2 ▸ hg2) (h1 ▸ hg1) heu13_1 heu13_3
    · right; left; exact simple_eq_of_incident_both' G hsimp hu23 (h2 ▸ hg2) (h1 ▸ hg1) heu23_2 heu23_3
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u3w1
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u3w2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u3w3
    · left; exact simple_eq_of_incident_both' G hsimp hu1w1 (h2 ▸ hg2) (h1 ▸ hg1) heb_u heb_w
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2w1
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u3w1
    · right; right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hw12 (h1 ▸ hg1) (h2 ▸ hg2) hew12_1 hew12_2
    · right; right; right; right; right; right; exact simple_eq_of_incident_both' G hsimp hw13 (h1 ▸ hg1) (h2 ▸ hg2) hew13_1 hew13_3
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1w2
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2w2
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u3w2
    · right; right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hw12 (h2 ▸ hg2) (h1 ▸ hg1) hew12_1 hew12_2
    · right; right; left; exact simple_eq_of_incident_both' G hsimp hw23 (h1 ▸ hg1) (h2 ▸ hg2) hew23_2 hew23_3
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1w3
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2w3
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u3w3
    · right; right; right; right; right; right; exact simple_eq_of_incident_both' G hsimp hw13 (h2 ▸ hg2) (h1 ▸ hg1) hew13_1 hew13_3
    · right; right; left; exact simple_eq_of_incident_both' G hsimp hw23 (h2 ▸ hg2) (h1 ▸ hg1) hew23_2 hew23_3
  -- Tier 1: `X₁ = toOut u₂ ∪ toOut u₃` (≤ 4) on `D₀` (≤ 15 => ≥ 5)
  let X₁ : Finset E := toOut u₂ ∪ toOut u₃
  have hX1_card : X₁.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by omega)
  have hD0_disj_X1 : Disjoint D₀ X₁ := by
    rw [Finset.disjoint_left]; intro e he0 he1
    rcases Finset.mem_union.mp he1 with h | h
    · exact hD0_noU u₂ (by simp [U]) e he0 (Finset.mem_filter.mp h).2.1
    · exact hD0_noU u₃ (by simp [U]) e he0 (Finset.mem_filter.mp h).2.1
  obtain ⟨φ₁, hφ₁, _⟩ := extend_greedy_of_card_le_avail G hφ₀ hD0_disj_X1 hX1_card (by
    intro e he
    have heD0 : e ∉ D₀ := Finset.disjoint_right.mp hD0_disj_X1 he
    have hconf_le : (D₀.filter (fun f => G.Conflict e f)).card ≤ 15 := by
      rcases Finset.mem_union.mp he with h | h
      · have ⟨heu, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₀ (by simp [U]) heo heu (G.otherEnd_incident heu) heD0
          (hD0_noU u₂ (by simp [U])) (fun g _ hgo => hD0_noU _ hgo) hto_u2
      · have ⟨heu, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₀ (by simp [U]) heo heu (G.otherEnd_incident heu) heD0
          (hD0_noU u₃ (by simp [U])) (fun g _ hgo => hD0_noU _ hgo) hto_u3
    have h := avail_card_ge_of_conflict_le G D₀ φ₀ e hconf_le; dsimp only [D₀] at h; omega)
  -- Tier 2: `X₂ = toOut w₂ ∪ toOut w₃` (≤ 4) on `D₁ = D₀ ∪ X₁` (≤ 15 => ≥ 5)
  let D₁ : Finset E := D₀ ∪ X₁
  let X₂ : Finset E := toOut w₂ ∪ toOut w₃
  have hX2_card : X₂.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by omega)
  have hD1_no_w : ∀ z ∈ ({u₁, w₁, w₂, w₃} : Finset V), ∀ f ∈ D₁, ¬ G.Incident z f := by
    intro z hz f hf hinc
    have hzU : z ∈ U := by simp [U] at hz ⊢; tauto
    rcases Finset.mem_union.mp hf with hf0 | hf1
    · exact hD0_noU z hzU f hf0 hinc
    · rcases Finset.mem_union.mp hf1 with hu2 | hu3
      · have hne : u₂ ≠ z := by
          simp at hz; rcases hz with rfl | rfl | rfl | rfl
          exact hu12.symm; exact hu2w1; exact hu2w2; exact hu2w3
        exact htoOut_not_inc (by simp [U]) hzU hne hu2 hinc
      · have hne : u₃ ≠ z := by
          simp at hz; rcases hz with rfl | rfl | rfl | rfl
          exact hu13.symm; exact hu3w1; exact hu3w2; exact hu3w3
        exact htoOut_not_inc (by simp [U]) hzU hne hu3 hinc
  have hD1_disj_X2 : Disjoint D₁ X₂ := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_union.mp he2 with h | h
    · exact hD1_no_w w₂ (by simp) e he1 (Finset.mem_filter.mp h).2.1
    · exact hD1_no_w w₃ (by simp) e he1 (Finset.mem_filter.mp h).2.1
  obtain ⟨φ₂, hφ₂, _⟩ := extend_greedy_of_card_le_avail G hφ₁ hD1_disj_X2 hX2_card (by
    intro e he
    have heD1 : e ∉ D₁ := Finset.disjoint_right.mp hD1_disj_X2 he
    have hconf_le : (D₁.filter (fun f => G.Conflict e f)).card ≤ 15 := by
      rcases Finset.mem_union.mp he with h | h
      · have ⟨hew, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₁ (by simp [U]) heo hew (G.otherEnd_incident hew) heD1
          (hD1_no_w w₂ (by simp))
          (fun g hgw hgo => by rcases hw2_inU g hgw hgo with ho | ho <;> exact ho ▸ hD1_no_w _ (by simp))
          hto_w2
      · have ⟨hew, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₁ (by simp [U]) heo hew (G.otherEnd_incident hew) heD1
          (hD1_no_w w₃ (by simp))
          (fun g hgw hgo => by rcases hw3_inU g hgw hgo with ho | ho <;> exact ho ▸ hD1_no_w _ (by simp))
          hto_w3
    have h := avail_card_ge_of_conflict_le G D₁ φ₁ e hconf_le; dsimp only [D₁, D₀] at h; omega)
  -- Tier 3: `Xb = toOut u₁ ∪ toOut w₁` (≤ 2) on `D₂ = D₁ ∪ X₂` (each sees ≤ 16 => ≥ 4)
  let D₂ : Finset E := D₁ ∪ X₂
  let Xb : Finset E := toOut u₁ ∪ toOut w₁
  have hXb_card : Xb.card ≤ 2 := le_trans (Finset.card_union_le _ _) (by omega)
  have hD2_inc : ∀ z ∈ U, D₂.filter (fun f => G.Incident z f) ⊆
      if z = u₁ ∨ z = w₁ then ∅ else toOut z := by
    intro z hz f hf
    have ⟨hf2, hfz⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_union.mp hf2 with hf1 | hfX2
    · rcases Finset.mem_union.mp hf1 with hf0 | hfX1
      · exact absurd hfz (hD0_noU z hz f hf0)
      · rcases Finset.mem_union.mp hfX1 with hu2 | hu3
        · by_cases hzu : z = u₂; subst hzu; simp [hu12.symm, hu2w1, hu2]
          exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzu) hu2)
        · by_cases hzu : z = u₃; subst hzu; simp [hu13.symm, hu3w1, hu3]
          exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzu) hu3)
    · rcases Finset.mem_union.mp hfX2 with hw2 | hw3
      · by_cases hzw : z = w₂; subst hzw; simp [hu1w2.symm, hw12.symm, hw2]
        exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzw) hw2)
      · by_cases hzw : z = w₃; subst hzw; simp [hu1w3.symm, hw13.symm, hw3]
        exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzw) hw3)
  have hD2_no_b : ∀ z ∈ ({u₁, w₁} : Finset V), ∀ f ∈ D₂, ¬ G.Incident z f := by
    intro z hz f hf hinc
    have hzU : z ∈ U := by simp [U] at hz ⊢; tauto
    have hm := hD2_inc z hzU (Finset.mem_filter.mpr ⟨hf, hinc⟩)
    simp at hz; rcases hz with rfl | rfl <;> simp at hm
  have hD2_disj_Xb : Disjoint D₂ Xb := by
    rw [Finset.disjoint_left]; intro e he2 heb
    rcases Finset.mem_union.mp heb with h | h
    · exact hD2_no_b u₁ (by simp) e he2 (Finset.mem_filter.mp h).2.1
    · exact hD2_no_b w₁ (by simp) e he2 (Finset.mem_filter.mp h).2.1
  obtain ⟨φ₃, hφ₃, _⟩ := extend_greedy_of_card_le_avail G hφ₂ hD2_disj_Xb hXb_card (by
    intro e he
    have heD2 : e ∉ D₂ := Finset.disjoint_right.mp hD2_disj_Xb he
    have hconf_le : (D₂.filter (fun f => G.Conflict e f)).card ≤ 16 := by
      rcases Finset.mem_union.mp he with h | h
      · have ⟨heu1, heo⟩ := (Finset.mem_filter.mp h).2
        set x := G.otherEnd u₁ e
        have hne : u₁ ≠ x := (G.otherEnd_ne heu1).symm
        have hex : G.Incident x e := G.otherEnd_incident heu1
        refine le_trans (card_conflict_le_of_parts G D₂ hne heu1 hex
          (a := 0) (b := 3) (c := 4) (d := 9) ?_ (card_incD_le_sub_one G D₂ hΔ hex heD2) ?_
          (card_n2D_le G D₂ hΔ hex)) (by omega)
        · exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (hD2_no_b u₁ (by simp))))
        · have hsub : ((Finset.univ.filter (fun g : E => G.Incident u₁ g)).erase e).biUnion
              (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g) ⊆
              toOut u₂ ∪ toOut u₃ := by
            intro f hf
            obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
            have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
            have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf2, hfinc⟩ := Finset.mem_filter.mp hfd
            by_cases hgo : G.otherEnd u₁ g ∈ U
            · rcases hu1_inU g hgu hgo with ho | ho | ho
              · have hm := hD2_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf2, ho ▸ hfinc⟩)
                simp [hu12.symm, hu2w1] at hm; exact Finset.mem_union_left _ hm
              · have hm := hD2_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf2, ho ▸ hfinc⟩)
                simp [hu13.symm, hu3w1] at hm; exact Finset.mem_union_right _ hm
              · exact absurd (ho ▸ hfinc) (hD2_no_b w₁ (by simp) f hf2)
            · have hg_in : g ∈ toOut u₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩
              have hpair : ({e, g} : Finset E) ⊆ toOut u₁ := by
                intro y hy; simp at hy; rcases hy with rfl | rfl; exact h; exact hg_in
              have h2 := Finset.card_le_card hpair; rw [Finset.card_pair hge.symm] at h2; omega
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
      · have ⟨hew1, heo⟩ := (Finset.mem_filter.mp h).2
        set x := G.otherEnd w₁ e
        have hne : w₁ ≠ x := (G.otherEnd_ne hew1).symm
        have hex : G.Incident x e := G.otherEnd_incident hew1
        refine le_trans (card_conflict_le_of_parts G D₂ hne hew1 hex
          (a := 0) (b := 3) (c := 4) (d := 9) ?_ (card_incD_le_sub_one G D₂ hΔ hex heD2) ?_
          (card_n2D_le G D₂ hΔ hex)) (by omega)
        · exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (hD2_no_b w₁ (by simp))))
        · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₁ g)).erase e).biUnion
              (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) ⊆
              toOut w₂ ∪ toOut w₃ := by
            intro f hf
            obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
            have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg; have hgw := (Finset.mem_filter.mp hgw').2
            have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf2, hfinc⟩ := Finset.mem_filter.mp hfd
            by_cases hgo : G.otherEnd w₁ g ∈ U
            · rcases hw1_inU g hgw hgo with ho | ho | ho
              · have hm := hD2_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf2, ho ▸ hfinc⟩)
                simp [hu1w2.symm, hw12.symm] at hm; exact Finset.mem_union_left _ hm
              · have hm := hD2_inc w₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf2, ho ▸ hfinc⟩)
                simp [hu1w3.symm, hw13.symm] at hm; exact Finset.mem_union_right _ hm
              · exact absurd (ho ▸ hfinc) (hD2_no_b u₁ (by simp) f hf2)
            · have hg_in : g ∈ toOut w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩
              have hpair : ({e, g} : Finset E) ⊆ toOut w₁ := by
                intro y hy; simp at hy; rcases hy with rfl | rfl; exact h; exact hg_in
              have h2 := Finset.card_le_card hpair; rw [Finset.card_pair hge.symm] at h2; omega
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have h := avail_card_ge_of_conflict_le G D₂ φ₂ e hconf_le; dsimp only [D₂, D₁, D₀] at h; omega)
  -- `D₃ = D₂ ∪ Xb` has all outer edges and NO internal edges
  let D₃ : Finset E := D₂ ∪ Xb
  have hD3_inc : ∀ z ∈ U, D₃.filter (fun f => G.Incident z f) ⊆ toOut z := by
    intro z hz f hf
    have ⟨hf3, hfz⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_union.mp hf3 with hf2 | hfXb
    · have hm := hD2_inc z hz (Finset.mem_filter.mpr ⟨hf2, hfz⟩)
      split_ifs at hm with h1; simp at hm; exact hm
    · rcases Finset.mem_union.mp hfXb with hu1 | hw1
      · by_cases hzu : z = u₁; exact hzu ▸ hu1
        exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzu) hu1)
      · by_cases hzw : z = w₁; exact hzw ▸ hw1
        exact absurd hfz (htoOut_not_inc (by simp [U]) hz (Ne.symm hzw) hw1)
  have he_not_D3 : ∀ {e : E} {a b : V}, a ∈ U → b ∈ U → a ≠ b → G.Incident a e → G.Incident b e → e ∉ D₃ := by
    intro e a b ha hb hne hea heb he3
    have hm := hD3_inc a ha (Finset.mem_filter.mpr ⟨he3, hea⟩)
    exact (Finset.mem_filter.mp hm).2.2 (G.incident_otherEnd_of_ne hea heb hne.symm ▸ hb)
  -- Tier 4: Bridge `e_b` on `D₃` (conflicts ≤ 16 => ≥ 4 ≥ 1)
  have heb_not_D3 : e_b ∉ D₃ := he_not_D3 (by simp [U]) (by simp [U]) hu1w1 heb_u heb_w
  obtain ⟨φ₄, hφ₄, _⟩ := extend_single_of_avail_pos G hφ₃ heb_not_D3 (by
    have hconf_le : (D₃.filter (fun f => G.Conflict e_b f)).card ≤ 16 := by
      refine le_trans (card_conflict_le_of_parts G D₃ hu1w1 heb_u heb_w (a := 1) (b := 1) (c := 7) (d := 7)
        (le_trans (Finset.card_le_card (hD3_inc u₁ (by simp [U]))) hto_u1)
        (le_trans (Finset.card_le_card (hD3_inc w₁ (by simp [U]))) hto_w1) ?_ ?_) (by omega)
      · have hsub : ((Finset.univ.filter (fun g : E => G.Incident u₁ g)).erase e_b).biUnion
            (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g) ⊆
            toOut u₂ ∪ toOut u₃ ∪ (toOut u₁).biUnion (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g) := by
          intro f hf
          obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
          have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
          by_cases hgo : G.otherEnd u₁ g ∈ U
          · rcases hu1_inU g hgu hgo with ho | ho | ho
            · have hf3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1
              have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)))
            · have hf3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1
              have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)))
            · exact absurd (simple_eq_of_incident_both' G hsimp hu1w1 hgu (ho ▸ G.otherEnd_incident hgu) heb_u heb_w) hge
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩)
        have hN := card_n2_out_le G D₃ hΔ u₁ (toOut u₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
        have := Finset.card_le_card hsub
        have := Finset.card_union_le (toOut u₂ ∪ toOut u₃) ((toOut u₁).biUnion (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g))
        have := Finset.card_union_le (toOut u₂) (toOut u₃); omega
      · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₁ g)).erase e_b).biUnion
            (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) ⊆
            toOut w₂ ∪ toOut w₃ ∪ (toOut w₁).biUnion (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) := by
          intro f hf
          obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
          have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg; have hgw := (Finset.mem_filter.mp hgw').2
          by_cases hgo : G.otherEnd w₁ g ∈ U
          · rcases hw1_inU g hgw hgo with ho | ho | ho
            · have hf3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1
              have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)))
            · have hf3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1
              have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD3_inc w₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)))
            · exact absurd (simple_eq_of_incident_both' G hsimp hu1w1 (ho ▸ G.otherEnd_incident hgw) hgw heb_u heb_w) hge
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩)
        have hN := card_n2_out_le G D₃ hΔ w₁ (toOut w₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
        have := Finset.card_le_card hsub
        have := Finset.card_union_le (toOut w₂ ∪ toOut w₃) ((toOut w₁).biUnion (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g))
        have := Finset.card_union_le (toOut w₂) (toOut w₃); omega
    have h := avail_card_ge_of_conflict_le G D₃ φ₃ e_b hconf_le; dsimp only [D₃, D₂, D₁, D₀] at h; omega)
  -- Step 2: Color the 6 triangle edges `{e_u23, e_w23, e_u12, e_u13, e_w12, e_w13}` on `D₄ = D₃ ∪ {e_b}`!
  let D₄ : Finset E := D₃ ∪ {e_b}
  have hD4_cases : ∀ f ∈ D₄, f = e_b ∨ f ∈ D₃ := fun f hf => by
    rcases Finset.mem_union.mp hf with h3 | hb; exact Or.inr h3; exact Or.inl (Finset.mem_singleton.mp hb)
  -- Bound conflicts in `D₄` for `e_u23` (≤ 18), `e_w23` (≤ 18), `e_u12` (≤ 16), `e_u13` (≤ 16), `e_w12` (≤ 16), `e_w13` (≤ 16)!
  have hP_card : 2 ≤ (G.avail D₄ φ₄ e_u23).card := by
    let N2 := (toOut u₂).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g)
    let N3 := (toOut u₃).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₃ g) f)).erase g)
    let Cov := ({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ N2 ∪ N3
    have hsub : D₄.filter (fun f => G.Conflict e_u23 f) ⊆ Cov := by
      intro f hf
      rcases hD4_cases f (Finset.mem_filter.mp hf).1 with rfl | hf3; simp [Cov]
      have hcov := conflict_cover_general G D₄ hu23 heu23_2 heu23_3 hf
      rcases Finset.mem_union.mp hcov with hL | hN3
      · rcases Finset.mem_union.mp hL with hInc | hN2
        · rcases Finset.mem_union.mp hInc with hI2 | hI3
          · simp [Cov, hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI2).2⟩)]
          · simp [Cov, hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI3).2⟩)]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2
          have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
          by_cases hgo : G.otherEnd u₂ g ∈ U
          · rcases hu2_inU g hgu hgo with ho | ho
            · simp [Cov, hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2⟩)]
            · exact absurd (simple_eq_of_incident_both' G hsimp hu23 hgu (ho ▸ G.otherEnd_incident hgu) heu23_2 heu23_3) hge
          · have hm : f ∈ N2 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
            simp [Cov, hm]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN3
        have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
        by_cases hgo : G.otherEnd u₃ g ∈ U
        · rcases hu3_inU g hgu hgo with ho | ho
          · simp [Cov, hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2⟩)]
          · exact absurd (simple_eq_of_incident_both' G hsimp hu23 (ho ▸ G.otherEnd_incident hgu) hgu heu23_2 heu23_3) hge
        · have hm : f ∈ N3 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hN2 := card_n2_out_le G D₄ hΔ u₂ (toOut u₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hN3 := card_n2_out_le G D₄ hΔ u₃ (toOut u₃) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₄.filter (fun f => G.Conflict e_u23 f)).card ≤ 18 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ N2) N3
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃) N2
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂) (toOut u₃)
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁) (toOut u₂)
      have := Finset.card_union_le ({e_b} : Finset E) (toOut u₁)
      change N2.card ≤ (toOut u₂).card * 3 at hN2
      change N3.card ≤ (toOut u₃).card * 3 at hN3
      simp only [Finset.card_singleton] at *; omega
    have := avail_card_ge_of_conflict_le G D₄ φ₄ e_u23 hconf_le; omega
  have hQ_card : 2 ≤ (G.avail D₄ φ₄ e_w23).card := by
    let N2 := (toOut w₂).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g)
    let N3 := (toOut w₃).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₃ g) f)).erase g)
    let Cov := ({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂ ∪ toOut w₃ ∪ N2 ∪ N3
    have hsub : D₄.filter (fun f => G.Conflict e_w23 f) ⊆ Cov := by
      intro f hf
      rcases hD4_cases f (Finset.mem_filter.mp hf).1 with rfl | hf3; simp [Cov]
      have hcov := conflict_cover_general G D₄ hw23 hew23_2 hew23_3 hf
      rcases Finset.mem_union.mp hcov with hL | hN3
      · rcases Finset.mem_union.mp hL with hInc | hN2
        · rcases Finset.mem_union.mp hInc with hI2 | hI3
          · simp [Cov, hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI2).2⟩)]
          · simp [Cov, hD3_inc w₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI3).2⟩)]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2
          have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg; have hgw := (Finset.mem_filter.mp hgw').2
          by_cases hgo : G.otherEnd w₂ g ∈ U
          · rcases hw2_inU g hgw hgo with ho | ho
            · simp [Cov, hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2⟩)]
            · exact absurd (simple_eq_of_incident_both' G hsimp hw23 hgw (ho ▸ G.otherEnd_incident hgw) hew23_2 hew23_3) hge
          · have hm : f ∈ N2 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩
            simp [Cov, hm]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN3
        have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg; have hgw := (Finset.mem_filter.mp hgw').2
        by_cases hgo : G.otherEnd w₃ g ∈ U
        · rcases hw3_inU g hgw hgo with ho | ho
          · simp [Cov, hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2⟩)]
          · exact absurd (simple_eq_of_incident_both' G hsimp hw23 (ho ▸ G.otherEnd_incident hgw) hgw hew23_2 hew23_3) hge
        · have hm : f ∈ N3 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hN2 := card_n2_out_le G D₄ hΔ w₂ (toOut w₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hN3 := card_n2_out_le G D₄ hΔ w₃ (toOut w₃) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₄.filter (fun f => G.Conflict e_w23 f)).card ≤ 18 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂ ∪ toOut w₃ ∪ N2) N3
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂ ∪ toOut w₃) N2
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂) (toOut w₃)
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁) (toOut w₂)
      have := Finset.card_union_le ({e_b} : Finset E) (toOut w₁)
      change N2.card ≤ (toOut w₂).card * 3 at hN2
      change N3.card ≤ (toOut w₃).card * 3 at hN3
      simp only [Finset.card_singleton] at *; omega
    have := avail_card_ge_of_conflict_le G D₄ φ₄ e_w23 hconf_le; omega
  -- Helper for `e_u12` and `e_u13` (each ≤ 16 => ≥ 4)
  have hA_card : ∀ (z : V) (e : E), z ∈ ({u₂, u₃} : Finset V) → u₁ ≠ z →
      G.Incident u₁ e → G.Incident z e → (toOut z).card ≤ 2 →
      (∀ g : E, G.Incident z g → G.otherEnd z g ∈ U → G.otherEnd z g = u₁ ∨ G.otherEnd z g = u₂ ∨ G.otherEnd z g = u₃) →
      4 ≤ (G.avail D₄ φ₄ e).card := by
    intro z e hz hne he1 hez hto_z hz_inU
    let N1 := (toOut u₁).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g)
    let Nz := (toOut z).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g)
    let Cov := ({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁ ∪ N1 ∪ Nz
    have hsub : D₄.filter (fun f => G.Conflict e f) ⊆ Cov := by
      intro f hf
      rcases hD4_cases f (Finset.mem_filter.mp hf).1 with rfl | hf3; simp [Cov]
      have hcov := conflict_cover_general G D₄ hne he1 hez hf
      rcases Finset.mem_union.mp hcov with hL | hNz
      · rcases Finset.mem_union.mp hL with hInc | hN1
        · rcases Finset.mem_union.mp hInc with hI1 | hIz
          · simp [Cov, hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI1).2⟩)]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzu | hzu
            · simp [Cov, hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, hzu ▸ (Finset.mem_filter.mp hIz).2⟩)]
            · simp [Cov, hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, hzu ▸ (Finset.mem_filter.mp hIz).2⟩)]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN1
          have hgu := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          by_cases hgo : G.otherEnd u₁ g ∈ U
          · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            rcases hu1_inU g hgu hgo with ho | ho | ho
            · simp [Cov, hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
            · simp [Cov, hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
            · simp [Cov, hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
          · have hm : f ∈ N1 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
            simp [Cov, hm]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hNz
        have hgz := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
        by_cases hgo : G.otherEnd z g ∈ U
        · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
          rcases hz_inU g hgz hgo with ho | ho | ho
          · simp [Cov, hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
          · simp [Cov, hD3_inc u₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
          · simp [Cov, hD3_inc u₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
        · have hm : f ∈ Nz := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hN1 := card_n2_out_le G D₄ hΔ u₁ (toOut u₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hNz := card_n2_out_le G D₄ hΔ z (toOut z) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₄.filter (fun f => G.Conflict e f)).card ≤ 16 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁ ∪ N1) Nz
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃ ∪ toOut w₁) N1
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂ ∪ toOut u₃) (toOut w₁)
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁ ∪ toOut u₂) (toOut u₃)
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut u₁) (toOut u₂)
      have := Finset.card_union_le ({e_b} : Finset E) (toOut u₁)
      change N1.card ≤ (toOut u₁).card * 3 at hN1
      change Nz.card ≤ (toOut z).card * 3 at hNz
      simp only [Finset.card_singleton] at *; omega
    have := avail_card_ge_of_conflict_le G D₄ φ₄ e hconf_le; omega
  have hB_card : ∀ (z : V) (e : E), z ∈ ({w₂, w₃} : Finset V) → w₁ ≠ z →
      G.Incident w₁ e → G.Incident z e → (toOut z).card ≤ 2 →
      (∀ g : E, G.Incident z g → G.otherEnd z g ∈ U → G.otherEnd z g = w₁ ∨ G.otherEnd z g = w₂ ∨ G.otherEnd z g = w₃) →
      4 ≤ (G.avail D₄ φ₄ e).card := by
    intro z e hz hne he1 hez hto_z hz_inU
    let N1 := (toOut w₁).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g)
    let Nz := (toOut z).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g)
    let Cov := ({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂ ∪ toOut w₃ ∪ toOut u₁ ∪ N1 ∪ Nz
    have hsub : D₄.filter (fun f => G.Conflict e f) ⊆ Cov := by
      intro f hf
      rcases hD4_cases f (Finset.mem_filter.mp hf).1 with rfl | hf3; simp [Cov]
      have hcov := conflict_cover_general G D₄ hne he1 hez hf
      rcases Finset.mem_union.mp hcov with hL | hNz
      · rcases Finset.mem_union.mp hL with hInc | hN1
        · rcases Finset.mem_union.mp hInc with hI1 | hIz
          · simp [Cov, hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, (Finset.mem_filter.mp hI1).2⟩)]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzw | hzw
            · simp [Cov, hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, hzw ▸ (Finset.mem_filter.mp hIz).2⟩)]
            · simp [Cov, hD3_inc w₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, hzw ▸ (Finset.mem_filter.mp hIz).2⟩)]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN1
          have hgw := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          by_cases hgo : G.otherEnd w₁ g ∈ U
          · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            rcases hw1_inU g hgw hgo with ho | ho | ho
            · simp [Cov, hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
            · simp [Cov, hD3_inc w₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
            · simp [Cov, hD3_inc u₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
          · have hm : f ∈ N1 := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩
            simp [Cov, hm]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hNz
        have hgz := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
        by_cases hgo : G.otherEnd z g ∈ U
        · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
          rcases hz_inU g hgz hgo with ho | ho | ho
          · simp [Cov, hD3_inc w₁ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
          · simp [Cov, hD3_inc w₂ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
          · simp [Cov, hD3_inc w₃ (by simp [U]) (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩)]
        · have hm : f ∈ Nz := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hN1 := card_n2_out_le G D₄ hΔ w₁ (toOut w₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hNz := card_n2_out_le G D₄ hΔ z (toOut z) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₄.filter (fun f => G.Conflict e f)).card ≤ 16 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂ ∪ toOut w₃ ∪ toOut u₁ ∪ N1) Nz
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂ ∪ toOut w₃ ∪ toOut u₁) N1
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂ ∪ toOut w₃) (toOut u₁)
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁ ∪ toOut w₂) (toOut w₃)
      have := Finset.card_union_le (({e_b} : Finset E) ∪ toOut w₁) (toOut w₂)
      have := Finset.card_union_le ({e_b} : Finset E) (toOut w₁)
      change N1.card ≤ (toOut w₁).card * 3 at hN1
      change Nz.card ≤ (toOut z).card * 3 at hNz
      simp only [Finset.card_singleton] at *; omega
    have := avail_card_ge_of_conflict_le G D₄ φ₄ e hconf_le; omega
  have hA1_card : 4 ≤ (G.avail D₄ φ₄ e_u12).card :=
    hA_card u₂ e_u12 (by simp) hu12 heu12_1 heu12_2 hto_u2 (fun g hgu hgo => by rcases hu2_inU g hgu hgo with h | h; exact Or.inl h; exact Or.inr (Or.inr h))
  have hA2_card : 4 ≤ (G.avail D₄ φ₄ e_u13).card :=
    hA_card u₃ e_u13 (by simp) hu13 heu13_1 heu13_3 hto_u3 (fun g hgu hgo => by rcases hu3_inU g hgu hgo with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
  have hB1_card : 4 ≤ (G.avail D₄ φ₄ e_w12).card :=
    hB_card w₂ e_w12 (by simp) hw12 hew12_1 hew12_2 hto_w2 (fun g hgw hgo => by rcases hw2_inU g hgw hgo with h | h; exact Or.inl h; exact Or.inr (Or.inr h))
  have hB2_card : 4 ≤ (G.avail D₄ φ₄ e_w13).card :=
    hB_card w₃ e_w13 (by simp) hw13 hew13_1 hew13_3 hto_w3 (fun g hgw hgo => by rcases hw3_inU g hgw hgo with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
  -- Apply `dumbbell_colors_exists`!
  obtain ⟨cp, cq, ca1, ca2, cb1, cb2, hcp, hcq, hca1, hca2, hcb1, hcb2,
    hca1_p, hca2_p, hcb1_q, hcb2_q, ha12, ha1b1, ha1b2, ha2b1, ha2b2, hb12⟩ :=
    dumbbell_colors_exists _ _ _ _ _ _ hP_card hQ_card hA1_card hA2_card hB1_card hB2_card
  -- Non-conflict helper: two edges with endpoints `(a₁, b₁)` and `(a₂, b₂)` do not conflict when all 4 cross-pairs are non-equal and non-adjacent!
  have no_conf_of : ∀ {e₁ e₂ : E} {a₁ b₁ a₂ b₂ : V},
      a₁ ≠ b₁ → a₂ ≠ b₂ → G.Incident a₁ e₁ → G.Incident b₁ e₁ → G.Incident a₂ e₂ → G.Incident b₂ e₂ →
      a₁ ≠ a₂ → a₁ ≠ b₂ → b₁ ≠ a₂ → b₁ ≠ b₂ →
      ¬ G.Adj a₁ a₂ → ¬ G.Adj a₁ b₂ → ¬ G.Adj b₁ a₂ → ¬ G.Adj b₁ b₂ → ¬ G.Conflict e₁ e₂ := by
    intro e₁ e₂ a₁ b₁ a₂ b₂ hne1 hne2 h1a h1b h2a h2b h11 h12 h21 h22 ha11 ha12 ha21 ha22 ⟨x, y, hx, hy, hxy⟩
    have hx_eq : x = a₁ ∨ x = b₁ := by
      by_cases hxa : x = a₁; exact Or.inl hxa
      exact Or.inr ((G.incident_otherEnd_of_ne h1a hx hxa).trans (G.incident_otherEnd_of_ne h1a h1b hne1.symm).symm)
    have hy_eq : y = a₂ ∨ y = b₂ := by
      by_cases hya : y = a₂; exact Or.inl hya
      exact Or.inr ((G.incident_otherEnd_of_ne h2a hy hya).trans (G.incident_otherEnd_of_ne h2a h2b hne2.symm).symm)
    rcases hx_eq with rfl | rfl <;> rcases hy_eq with rfl | rfl <;> rcases hxy with heq | hadj
    all_goals first | exact h11 heq | exact h12 heq | exact h21 heq | exact h22 heq |
      exact ha11 hadj | exact ha12 hadj | exact ha21 hadj | exact ha22 hadj
  have hnc_pq : ¬ G.Conflict e_w23 e_u23 :=
    no_conf_of hw23 hu23 hew23_2 hew23_3 heu23_2 heu23_3 hu2w2.symm hu3w2.symm hu2w3.symm hu3w3.symm
      (fun h => hno_u2w2 (G.adj_symm h)) (fun h => hno_u3w2 (G.adj_symm h))
      (fun h => hno_u2w3 (G.adj_symm h)) (fun h => hno_u3w3 (G.adj_symm h))
  have hnc_a1q : ¬ G.Conflict e_u12 e_w23 :=
    no_conf_of hu12 hw23 heu12_1 heu12_2 hew23_2 hew23_3 hu1w2 hu1w3 hu2w2 hu2w3
      hno_u1w2 hno_u1w3 hno_u2w2 hno_u2w3
  have hnc_a2q : ¬ G.Conflict e_u13 e_w23 :=
    no_conf_of hu13 hw23 heu13_1 heu13_3 hew23_2 hew23_3 hu1w2 hu1w3 hu3w2 hu3w3
      hno_u1w2 hno_u1w3 hno_u3w2 hno_u3w3
  have hnc_b1p : ¬ G.Conflict e_w12 e_u23 :=
    no_conf_of hw12 hu23 hew12_1 hew12_2 heu23_2 heu23_3 hu2w1.symm hu3w1.symm hu2w2.symm hu3w2.symm
      (fun h => hno_u2w1 (G.adj_symm h)) (fun h => hno_u3w1 (G.adj_symm h))
      (fun h => hno_u2w2 (G.adj_symm h)) (fun h => hno_u3w2 (G.adj_symm h))
  have hnc_b2p : ¬ G.Conflict e_w13 e_u23 :=
    no_conf_of hw13 hu23 hew13_1 hew13_3 heu23_2 heu23_3 hu2w1.symm hu3w1.symm hu2w3.symm hu3w3.symm
      (fun h => hno_u2w1 (G.adj_symm h)) (fun h => hno_u3w1 (G.adj_symm h))
      (fun h => hno_u2w3 (G.adj_symm h)) (fun h => hno_u3w3 (G.adj_symm h))
  -- Distinctness helper for internal edges
  have ne_of_not_inc : ∀ {e₁ e₂ : E} {x : V}, G.Incident x e₁ → ¬ G.Incident x e₂ → e₁ ≠ e₂ :=
    fun h1 h2 heq => h2 (heq ▸ h1)
  have not_inc_of_ends : ∀ {e : E} {a b c : V}, a ≠ b → G.Incident a e → G.Incident b e → c ≠ a → c ≠ b → ¬ G.Incident c e :=
    fun hab ha hb hca hcb hc => hcb ((G.incident_otherEnd_of_ne ha hc hca).trans (G.incident_otherEnd_of_ne ha hb hab.symm).symm)
  -- Membership exclusion checks for the 6 sequential extensions
  have hnot_p : e_u23 ∉ D₄ := fun h => by
    rcases hD4_cases e_u23 h with hb | h3
    · exact not_inc_of_ends hu1w1 heb_u heb_w hu12.symm hu2w1 (hb ▸ heu23_2)
    · exact he_not_D3 (by simp [U]) (by simp [U]) hu23 heu23_2 heu23_3 h3
  have hnot_q : e_w23 ∉ D₄ ∪ {e_u23} := fun h => by
    rcases Finset.mem_union.mp h with h4 | hp
    · rcases hD4_cases e_w23 h4 with hb | h3
      · exact not_inc_of_ends hu1w1 heb_u heb_w hu1w2.symm hw12.symm (hb ▸ hew23_2)
      · exact he_not_D3 (by simp [U]) (by simp [U]) hw23 hew23_2 hew23_3 h3
    · exact not_inc_of_ends hu23 heu23_2 heu23_3 hu2w2.symm hu3w2.symm (Finset.mem_singleton.mp hp ▸ hew23_2)
  have hnot_a1 : e_u12 ∉ D₄ ∪ {e_u23} ∪ {e_w23} := fun h => by
    rcases Finset.mem_union.mp h with h5 | hq
    · rcases Finset.mem_union.mp h5 with h4 | hp
      · rcases hD4_cases e_u12 h4 with hb | h3
        · exact not_inc_of_ends hu1w1 heb_u heb_w hu12.symm hu2w1 (hb ▸ heu12_2)
        · exact he_not_D3 (by simp [U]) (by simp [U]) hu12 heu12_1 heu12_2 h3
      · exact not_inc_of_ends hu23 heu23_2 heu23_3 hu12 hu13 (Finset.mem_singleton.mp hp ▸ heu12_1)
    · exact not_inc_of_ends hw23 hew23_2 hew23_3 hu1w2 hu1w3 (Finset.mem_singleton.mp hq ▸ heu12_1)
  have hnot_a2 : e_u13 ∉ D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} := fun h => by
    rcases Finset.mem_union.mp h with h6 | ha1
    · rcases Finset.mem_union.mp h6 with h5 | hq
      · rcases Finset.mem_union.mp h5 with h4 | hp
        · rcases hD4_cases e_u13 h4 with hb | h3
          · exact not_inc_of_ends hu1w1 heb_u heb_w hu13.symm hu3w1 (hb ▸ heu13_3)
          · exact he_not_D3 (by simp [U]) (by simp [U]) hu13 heu13_1 heu13_3 h3
        · exact not_inc_of_ends hu23 heu23_2 heu23_3 hu12 hu13 (Finset.mem_singleton.mp hp ▸ heu13_1)
      · exact not_inc_of_ends hw23 hew23_2 hew23_3 hu1w2 hu1w3 (Finset.mem_singleton.mp hq ▸ heu13_1)
    · exact not_inc_of_ends hu12 heu12_1 heu12_2 hu13.symm hu23.symm (Finset.mem_singleton.mp ha1 ▸ heu13_3)
  have hnot_b1 : e_w12 ∉ D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13} := fun h => by
    rcases Finset.mem_union.mp h with h7 | ha2
    · rcases Finset.mem_union.mp h7 with h6 | ha1
      · rcases Finset.mem_union.mp h6 with h5 | hq
        · rcases Finset.mem_union.mp h5 with h4 | hp
          · rcases hD4_cases e_w12 h4 with hb | h3
            · exact not_inc_of_ends hu1w1 heb_u heb_w hu1w2.symm hw12.symm (hb ▸ hew12_2)
            · exact he_not_D3 (by simp [U]) (by simp [U]) hw12 hew12_1 hew12_2 h3
          · exact not_inc_of_ends hu23 heu23_2 heu23_3 hu2w1.symm hu3w1.symm (Finset.mem_singleton.mp hp ▸ hew12_1)
        · exact not_inc_of_ends hw23 hew23_2 hew23_3 hw12 hw13 (Finset.mem_singleton.mp hq ▸ hew12_1)
      · exact not_inc_of_ends hu12 heu12_1 heu12_2 hu1w1.symm hu2w1.symm (Finset.mem_singleton.mp ha1 ▸ hew12_1)
    · exact not_inc_of_ends hu13 heu13_1 heu13_3 hu1w1.symm hu3w1.symm (Finset.mem_singleton.mp ha2 ▸ hew12_1)
  have hnot_b2 : e_w13 ∉ D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13} ∪ {e_w12} := fun h => by
    rcases Finset.mem_union.mp h with h8 | hb1
    · rcases Finset.mem_union.mp h8 with h7 | ha2
      · rcases Finset.mem_union.mp h7 with h6 | ha1
        · rcases Finset.mem_union.mp h6 with h5 | hq
          · rcases Finset.mem_union.mp h5 with h4 | hp
            · rcases hD4_cases e_w13 h4 with hb | h3
              · exact not_inc_of_ends hu1w1 heb_u heb_w hu1w3.symm hw13.symm (hb ▸ hew13_3)
              · exact he_not_D3 (by simp [U]) (by simp [U]) hw13 hew13_1 hew13_3 h3
            · exact not_inc_of_ends hu23 heu23_2 heu23_3 hu2w1.symm hu3w1.symm (Finset.mem_singleton.mp hp ▸ hew13_1)
          · exact not_inc_of_ends hw23 hew23_2 hew23_3 hw12 hw13 (Finset.mem_singleton.mp hq ▸ hew13_1)
        · exact not_inc_of_ends hu12 heu12_1 heu12_2 hu1w1.symm hu2w1.symm (Finset.mem_singleton.mp ha1 ▸ hew13_1)
      · exact not_inc_of_ends hu13 heu13_1 heu13_3 hu1w1.symm hu3w1.symm (Finset.mem_singleton.mp ha2 ▸ hew13_1)
    · exact not_inc_of_ends hw12 hew12_1 hew12_2 hw13.symm hw23.symm (Finset.mem_singleton.mp hb1 ▸ hew13_3)
  -- Execute the 6 explicit extensions!
  let ψ1 := Function.update φ₄ e_u23 cp
  have hψ1 : G.IsPartialStrongColoring (D₄ ∪ {e_u23}) ψ1 :=
    extend_single_with_color G (by dsimp only [D₄, D₃, D₂, D₁, D₀]; exact hφ₄) hnot_p hcp
  have hcq1 : cq ∈ G.avail (D₄ ∪ {e_u23}) ψ1 e_w23 :=
    mem_avail_update_of_mem_avail G hnot_p hcq (fun h => absurd h hnc_pq)
  let ψ2 := Function.update ψ1 e_w23 cq
  have hψ2 : G.IsPartialStrongColoring (D₄ ∪ {e_u23} ∪ {e_w23}) ψ2 :=
    extend_single_with_color G hψ1 hnot_q hcq1
  have hca1_2 : ca1 ∈ G.avail (D₄ ∪ {e_u23} ∪ {e_w23}) ψ2 e_u12 :=
    mem_avail_update_of_mem_avail G hnot_q
      (mem_avail_update_of_mem_avail G hnot_p hca1 (fun _ => hca1_p)) (fun h => absurd h hnc_a1q)
  let ψ3 := Function.update ψ2 e_u12 ca1
  have hψ3 : G.IsPartialStrongColoring (D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12}) ψ3 :=
    extend_single_with_color G hψ2 hnot_a1 hca1_2
  have hca2_3 : ca2 ∈ G.avail (D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12}) ψ3 e_u13 :=
    mem_avail_update_of_mem_avail G hnot_a1
      (mem_avail_update_of_mem_avail G hnot_q
        (mem_avail_update_of_mem_avail G hnot_p hca2 (fun _ => hca2_p)) (fun h => absurd h hnc_a2q))
      (fun _ => ha12.symm)
  let ψ4 := Function.update ψ3 e_u13 ca2
  have hψ4 : G.IsPartialStrongColoring (D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13}) ψ4 :=
    extend_single_with_color G hψ3 hnot_a2 hca2_3
  have hcb1_4 : cb1 ∈ G.avail (D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13}) ψ4 e_w12 :=
    mem_avail_update_of_mem_avail G hnot_a2
      (mem_avail_update_of_mem_avail G hnot_a1
        (mem_avail_update_of_mem_avail G hnot_q
          (mem_avail_update_of_mem_avail G hnot_p hcb1 (fun h => absurd h hnc_b1p))
          (fun _ => hcb1_q)) (fun _ => ha1b1.symm)) (fun _ => ha2b1.symm)
  let ψ5 := Function.update ψ4 e_w12 cb1
  have hψ5 : G.IsPartialStrongColoring (D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13} ∪ {e_w12}) ψ5 :=
    extend_single_with_color G hψ4 hnot_b1 hcb1_4
  have hcb2_5 : cb2 ∈ G.avail (D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13} ∪ {e_w12}) ψ5 e_w13 :=
    mem_avail_update_of_mem_avail G hnot_b1
      (mem_avail_update_of_mem_avail G hnot_a2
        (mem_avail_update_of_mem_avail G hnot_a1
          (mem_avail_update_of_mem_avail G hnot_q
            (mem_avail_update_of_mem_avail G hnot_p hcb2 (fun h => absurd h hnc_b2p))
            (fun _ => hcb2_q)) (fun _ => ha1b2.symm)) (fun _ => ha2b2.symm)) (fun _ => hb12.symm)
  let ψ6 := Function.update ψ5 e_w13 cb2
  have hψ6 : G.IsPartialStrongColoring (D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13} ∪ {e_w12} ∪ {e_w13}) ψ6 :=
    extend_single_with_color G hψ5 hnot_b2 hcb2_5
  have huniv : D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13} ∪ {e_w12} ∪ {e_w13} = Finset.univ := by
    ext e; simp only [Finset.mem_univ, iff_true]
    have mem_D4 : e ∈ D₄ → e ∈ D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13} ∪ {e_w12} ∪ {e_w13} := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))))
    have mem_D3 : e ∈ D₃ → e ∈ D₄ ∪ {e_u23} ∪ {e_w23} ∪ {e_u12} ∪ {e_u13} ∪ {e_w12} ∪ {e_w13} :=
      fun h => mem_D4 (Finset.mem_union_left _ h)
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · have hm := h_inU_mem e h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_D4 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · have hmem : e ∈ toOut (G.ends e).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ?_⟩
        have ho : G.otherEnd (G.ends e).1 e = (G.ends e).2 := by unfold otherEnd; simp
        rwa [ho]
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hmem
      · exact mem_D3 (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))
      · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))))
      · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))))
      · exact mem_D3 (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))
      · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))
      · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))
    · have hmem : e ∈ toOut (G.ends e).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ?_⟩
        have ho : G.otherEnd (G.ends e).2 e = (G.ends e).1 := by unfold otherEnd; simp [G.loopless e]
        rwa [ho]
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at hmem
      · exact mem_D3 (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))
      · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))))
      · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))))
      · exact mem_D3 (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))
      · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))
      · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))
    · exact mem_D3 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))))
  exact ⟨ψ6, G.isStrongColoring_of_partial_univ (by rw [← huniv]; exact hψ6)⟩

/-- **Minimal Counterexample is Dumbbell-Free at `k = 20` (`Δ ≤ 4`, Unconditional):**
    No edge joins two triangles (all triangles lie at distance `≥ 2`!). -/
theorem minimal_counterexample_no_dumbbell_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (u₁ u₂ u₃ w₁ w₂ w₃ : V)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂) (hu1w3 : u₁ ≠ w₃)
    (hu2w1 : u₂ ≠ w₁) (hu2w2 : u₂ ≠ w₂) (hu2w3 : u₂ ≠ w₃)
    (hu3w1 : u₃ ≠ w₁) (hu3w2 : u₃ ≠ w₂) (hu3w3 : u₃ ≠ w₃)
    (h_u12 : G.Adj u₁ u₂) (h_u13 : G.Adj u₁ u₃) (h_u23 : G.Adj u₂ u₃)
    (h_w12 : G.Adj w₁ w₂) (h_w13 : G.Adj w₁ w₃) (h_w23 : G.Adj w₂ w₃)
    (h_u1w1 : G.Adj u₁ w₁) : False := by
  have hsimp : G.IsSimple := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  -- Non-bridge cross-edges incident to u₁ or w₁ create diamonds; edges between {u₂,u₃} and {w₂,w₃} create houses!
  have hno_u1w2 : ¬ G.Adj u₁ w₂ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin w₁ w₂ w₃ u₁
      hw12 hw13 hu1w1.symm hw23 hu1w2.symm hu1w3.symm h_w12 h_w13 (G.adj_symm h_u1w1) h_w23 (G.adj_symm h)
  have hno_u1w3 : ¬ G.Adj u₁ w₃ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin w₁ w₃ w₂ u₁
      hw13 hw12 hu1w1.symm hw23.symm hu1w3.symm hu1w2.symm h_w13 h_w12 (G.adj_symm h_u1w1) (G.adj_symm h_w23) (G.adj_symm h)
  have hno_u2w1 : ¬ G.Adj u₂ w₁ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₁ u₂ u₃ w₁
      hu12 hu13 hu1w1 hu23 hu2w1 hu3w1 h_u12 h_u13 h_u1w1 h_u23 h
  have hno_u3w1 : ¬ G.Adj u₃ w₁ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₁ u₃ u₂ w₁
      hu13 hu12 hu1w1 hu23.symm hu3w1 hu2w1 h_u13 h_u12 h_u1w1 (G.adj_symm h_u23) h
  have hno_u2w2 : ¬ G.Adj u₂ w₂ := fun h =>
    minimal_counterexample_no_house_20 G hΔ hcounter hmin u₃ u₁ u₂ w₁ w₂
      hu13.symm hu23.symm hu3w1 hu3w2 hu12 hu1w1 hu1w2 hu2w1 hu2w2 hw12
      (G.adj_symm h_u13) (G.adj_symm h_u23) h_u12 h_u1w1 h h_w12
  have hno_u2w3 : ¬ G.Adj u₂ w₃ := fun h =>
    minimal_counterexample_no_house_20 G hΔ hcounter hmin u₃ u₁ u₂ w₁ w₃
      hu13.symm hu23.symm hu3w1 hu3w3 hu12 hu1w1 hu1w3 hu2w1 hu2w3 hw13
      (G.adj_symm h_u13) (G.adj_symm h_u23) h_u12 h_u1w1 h h_w13
  have hno_u3w2 : ¬ G.Adj u₃ w₂ := fun h =>
    minimal_counterexample_no_house_20 G hΔ hcounter hmin u₂ u₁ u₃ w₁ w₂
      hu12.symm hu23 hu2w1 hu2w2 hu13 hu1w1 hu1w2 hu3w1 hu3w2 hw12
      (G.adj_symm h_u12) h_u23 h_u13 h_u1w1 h h_w12
  have hno_u3w3 : ¬ G.Adj u₃ w₃ := fun h =>
    minimal_counterexample_no_house_20 G hΔ hcounter hmin u₂ u₁ u₃ w₁ w₃
      hu12.symm hu23 hu2w1 hu2w3 hu13 hu1w1 hu1w3 hu3w1 hu3w3 hw13
      (G.adj_symm h_u12) h_u23 h_u13 h_u1w1 h h_w13
  let U : Finset V := {u₁, u₂, u₃, w₁, w₂, w₃}
  have hcol := hmin _ _ (G.deleteVertices U) (G.deleteVertices_maxDegreeLe U hΔ)
    (G.deleteVertices_size_lt U ⟨u₁, by simp [U]⟩)
  exact hcounter (dumbbell_reduction_20 G hsimp hΔ u₁ u₂ u₃ w₁ w₂ w₃
    hu12 hu13 hu23 hw12 hw13 hw23 hu1w1 hu1w2 hu1w3 hu2w1 hu2w2 hu2w3 hu3w1 hu3w2 hu3w3
    h_u12 h_u13 h_u23 h_w12 h_w13 h_w23 h_u1w1
    hno_u1w2 hno_u1w3 hno_u2w1 hno_u2w2 hno_u2w3 hno_u3w1 hno_u3w2 hno_u3w3 hcol)

/-! ### Part 3: Unconditional `C₃ + C₄` Vertex-Sharing Reduction (`Δ ≤ 4, k = 20`) -/

/--
**`C₃ + C₄` Vertex-Sharing Reduction (`Δ ≤ 4, k = 20`):**
Let `G` be a simple graph with `Δ(G) ≤ 4` containing an induced `C₃ + C₄` sharing vertex `v`,
`U = {v, u₁, u₂, w₁, w₂, z}` (triangle `v-u₁-u₂`, 4-cycle `v-w₁-z-w₂`, no chords inside `U`).
If `G - U` admits a strong `20`-edge-coloring, then `G` admits a strong `20`-edge-coloring.
-/
theorem c3_c4_vertex_reduction_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (v u₁ u₂ w₁ w₂ z : V)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvw1 : v ≠ w₁) (hvw2 : v ≠ w₂) (hvz : v ≠ z)
    (hu12 : u₁ ≠ u₂) (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂) (hu1z : u₁ ≠ z)
    (hu2w1 : u₂ ≠ w₁) (hu2w2 : u₂ ≠ w₂) (hu2z : u₂ ≠ z)
    (hw12 : w₁ ≠ w₂) (hw1z : w₁ ≠ z) (hw2z : w₂ ≠ z)
    (h_vu1 : G.Adj v u₁) (h_vu2 : G.Adj v u₂) (h_u12 : G.Adj u₁ u₂)
    (h_vw1 : G.Adj v w₁) (h_vw2 : G.Adj v w₂) (h_w1z : G.Adj w₁ z) (h_w2z : G.Adj w₂ z)
    (hno_w12 : ¬ G.Adj w₁ w₂) (hno_vz : ¬ G.Adj v z)
    (hno_u1w1 : ¬ G.Adj u₁ w₁) (hno_u1w2 : ¬ G.Adj u₁ w₂)
    (hno_u2w1 : ¬ G.Adj u₂ w₁) (hno_u2w2 : ¬ G.Adj u₂ w₂)
    (hno_u1z : ¬ G.Adj u₁ z) (hno_u2z : ¬ G.Adj u₂ z)
    (hcol : (G.deleteVertices ({v, u₁, u₂, w₁, w₂, z} : Finset V)).HasStrongColoring 20) :
    G.HasStrongColoring 20 := by
  let U : Finset V := {v, u₁, u₂, w₁, w₂, z}
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  obtain ⟨φ₀, hφ₀⟩ := G.partialColoring_of_deleteVertices U (by omega : 0 < 20) hcol
  -- Pick the 7 internal edges
  obtain ⟨e_vu1, hevu1_v, hevu1_u, hevu1_o⟩ := exists_edge_between G h_vu1
  obtain ⟨e_vu2, hevu2_v, hevu2_u, hevu2_o⟩ := exists_edge_between G h_vu2
  obtain ⟨e_u12, heu12_1, heu12_2, heu12_o⟩ := exists_edge_between G h_u12
  obtain ⟨e_vw1, hevw1_v, hevw1_w, hevw1_o⟩ := exists_edge_between G h_vw1
  obtain ⟨e_vw2, hevw2_v, hevw2_w, hevw2_o⟩ := exists_edge_between G h_vw2
  obtain ⟨e_w1z, hew1z_w, hew1z_z, hew1z_o⟩ := exists_edge_between G h_w1z
  obtain ⟨e_w2z, hew2z_w, hew2z_z, hew2z_o⟩ := exists_edge_between G h_w2z
  -- Every edge at `v` is one of `{e_vu1, e_vu2, e_vw1, e_vw2}` (since `deg(v) ≤ 4`)!
  have hv_edges : ∀ g : E, G.Incident v g → g = e_vu1 ∨ g = e_vu2 ∨ g = e_vw1 ∨ g = e_vw2 := by
    let S4 : Finset E := {e_vu1, e_vu2, e_vw1, e_vw2}
    have h12 : e_vu1 ≠ e_vu2 := fun h => hu12 (hevu1_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevu2_o))
    have h13 : e_vu1 ≠ e_vw1 := fun h => hu1w1 (hevu1_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw1_o))
    have h14 : e_vu1 ≠ e_vw2 := fun h => hu1w2 (hevu1_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw2_o))
    have h23 : e_vu2 ≠ e_vw1 := fun h => hu2w1 (hevu2_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw1_o))
    have h24 : e_vu2 ≠ e_vw2 := fun h => hu2w2 (hevu2_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw2_o))
    have h34 : e_vw1 ≠ e_vw2 := fun h => hw12 (hevw1_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw2_o))
    have hS4_card : S4.card = 4 := by
      dsimp [S4]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, h13, h14, h23, h24, h34]
    have hsub : S4 ⊆ Finset.univ.filter (fun g : E => G.Incident v g) := by
      intro g hg; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hg with rfl | rfl | rfl | rfl <;> assumption
    have heq := Finset.eq_of_subset_of_card_le hsub (by have := hΔ v; unfold degree at this; omega)
    intro g hgv; have : g ∈ S4 := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv⟩; simpa [S4] using this
  -- Outer edge sets & budgets
  let toOut (x : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident x g ∧ G.otherEnd x g ∉ U)
  have hto_u1 : (toOut u₁).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U u₁ {v, u₂} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_vu1; exact h_u12)
    rw [Finset.card_pair hvu2] at h; exact h
  have hto_u2 : (toOut u₂).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U u₂ {v, u₁} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_vu2; exact G.adj_symm h_u12)
    rw [Finset.card_pair hvu1] at h; exact h
  have hto_w1 : (toOut w₁).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U w₁ {v, z} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_vw1; exact h_w1z)
    rw [Finset.card_pair hvz] at h; exact h
  have hto_w2 : (toOut w₂).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U w₂ {v, z} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_vw2; exact h_w2z)
    rw [Finset.card_pair hvz] at h; exact h
  have hto_z : (toOut z).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U z {w₁, w₂} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_w1z; exact G.adj_symm h_w2z)
    rw [Finset.card_pair hw12] at h; exact h
  have htoOut_not_inc : ∀ {z₁ z₂ : V} {e : E}, z₁ ∈ U → z₂ ∈ U → z₁ ≠ z₂ → e ∈ toOut z₁ → ¬ G.Incident z₂ e := by
    intro z₁ z₂ e _ hz2U hne he hz2
    have ⟨hz1, ho⟩ := (Finset.mem_filter.mp he).2
    exact ho (G.incident_otherEnd_of_ne hz1 hz2 hne.symm ▸ hz2U)
  have hD0_noU : ∀ x ∈ U, ∀ f ∈ D₀, ¬ G.Incident x f := by
    intro x hx f hf hinc
    have hO := (Finset.mem_filter.mp hf).2
    rcases hinc with rfl | rfl; exact hO.1 hx; exact hO.2 hx
  -- Neighbors inside `U`
  have hu1_inU : ∀ g : E, G.Incident u₁ g → G.otherEnd u₁ g ∈ U → G.otherEnd u₁ g = v ∨ G.otherEnd u₁ g = u₂ := by
    intro g hgu hgo
    have hadj : G.Adj u₁ (G.otherEnd u₁ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd h (G.otherEnd_ne hgu)
    · exact Or.inr h
    · exact absurd (h ▸ hadj) hno_u1w1
    · exact absurd (h ▸ hadj) hno_u1w2
    · exact absurd (h ▸ hadj) hno_u1z
  have hu2_inU : ∀ g : E, G.Incident u₂ g → G.otherEnd u₂ g ∈ U → G.otherEnd u₂ g = v ∨ G.otherEnd u₂ g = u₁ := by
    intro g hgu hgo
    have hadj : G.Adj u₂ (G.otherEnd u₂ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (G.otherEnd_ne hgu)
    · exact absurd (h ▸ hadj) hno_u2w1
    · exact absurd (h ▸ hadj) hno_u2w2
    · exact absurd (h ▸ hadj) hno_u2z
  have hw1_inU : ∀ g : E, G.Incident w₁ g → G.otherEnd w₁ g ∈ U → G.otherEnd w₁ g = v ∨ G.otherEnd w₁ g = z := by
    intro g hgw hgo
    have hadj : G.Adj w₁ (G.otherEnd w₁ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw).symm, g, hgw, G.otherEnd_incident hgw⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1w1
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2w1
    · exact absurd h (G.otherEnd_ne hgw)
    · exact absurd (h ▸ hadj) hno_w12
    · exact Or.inr h
  have hw2_inU : ∀ g : E, G.Incident w₂ g → G.otherEnd w₂ g ∈ U → G.otherEnd w₂ g = v ∨ G.otherEnd w₂ g = z := by
    intro g hgw hgo
    have hadj : G.Adj w₂ (G.otherEnd w₂ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw).symm, g, hgw, G.otherEnd_incident hgw⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1w2
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2w2
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_w12
    · exact absurd h (G.otherEnd_ne hgw)
    · exact Or.inr h
  have hz_inU : ∀ g : E, G.Incident z g → G.otherEnd z g ∈ U → G.otherEnd z g = w₁ ∨ G.otherEnd z g = w₂ := by
    intro g hgz hgo
    have hadj : G.Adj z (G.otherEnd z g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgz).symm, g, hgz, G.otherEnd_incident hgz⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
    rcases hgo with h | h | h | h | h | h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_vz
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1z
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2z
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (G.otherEnd_ne hgz)
  -- Classify all edges with both endpoints in `U`
  have h_inU_mem : ∀ g : E, (G.ends g).1 ∈ U → (G.ends g).2 ∈ U →
      g ∈ ({e_w1z, e_w2z, e_vw1, e_vw2, e_u12, e_vu1, e_vu2} : Finset E) := by
    intro g h1 h2
    have hne := G.loopless g
    have hadj : G.Adj (G.ends g).1 (G.ends g).2 := ⟨g, Or.inl rfl⟩
    have hg1 : G.Incident (G.ends g).1 g := Or.inl rfl
    have hg2 : G.Incident (G.ends g).2 g := Or.inr rfl
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
      try (exact absurd (h1.trans h2.symm) hne)
    · right; right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hvu1 (h1 ▸ hg1) (h2 ▸ hg2) hevu1_v hevu1_u
    · right; right; right; right; right; right; exact simple_eq_of_incident_both' G hsimp hvu2 (h1 ▸ hg1) (h2 ▸ hg2) hevu2_v hevu2_u
    · right; right; left; exact simple_eq_of_incident_both' G hsimp hvw1 (h1 ▸ hg1) (h2 ▸ hg2) hevw1_v hevw1_w
    · right; right; right; left; exact simple_eq_of_incident_both' G hsimp hvw2 (h1 ▸ hg1) (h2 ▸ hg2) hevw2_v hevw2_w
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_vz
    · right; right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hvu1 (h2 ▸ hg2) (h1 ▸ hg1) hevu1_v hevu1_u
    · right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu12 (h1 ▸ hg1) (h2 ▸ hg2) heu12_1 heu12_2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1w1
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1w2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1z
    · right; right; right; right; right; right; exact simple_eq_of_incident_both' G hsimp hvu2 (h2 ▸ hg2) (h1 ▸ hg1) hevu2_v hevu2_u
    · right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hu12 (h2 ▸ hg2) (h1 ▸ hg1) heu12_1 heu12_2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2w1
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2w2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2z
    · right; right; left; exact simple_eq_of_incident_both' G hsimp hvw1 (h2 ▸ hg2) (h1 ▸ hg1) hevw1_v hevw1_w
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1w1
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2w1
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_w12
    · left; exact simple_eq_of_incident_both' G hsimp hw1z (h1 ▸ hg1) (h2 ▸ hg2) hew1z_w hew1z_z
    · right; right; right; left; exact simple_eq_of_incident_both' G hsimp hvw2 (h2 ▸ hg2) (h1 ▸ hg1) hevw2_v hevw2_w
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1w2
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2w2
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_w12
    · right; left; exact simple_eq_of_incident_both' G hsimp hw2z (h1 ▸ hg1) (h2 ▸ hg2) hew2z_w hew2z_z
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_vz
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1z
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2z
    · left; exact simple_eq_of_incident_both' G hsimp hw1z (h2 ▸ hg2) (h1 ▸ hg1) hew1z_w hew1z_z
    · right; left; exact simple_eq_of_incident_both' G hsimp hw2z (h2 ▸ hg2) (h1 ▸ hg1) hew2z_w hew2z_z
  -- Tier 1: `X₁ = toOut u₁ ∪ toOut u₂` (≤ 4) on `D₀` (≤ 15 => ≥ 5)
  let X₁ : Finset E := toOut u₁ ∪ toOut u₂
  have hX1_card : X₁.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by omega)
  have hD0_disj_X1 : Disjoint D₀ X₁ := by
    rw [Finset.disjoint_left]; intro e he0 he1
    rcases Finset.mem_union.mp he1 with h | h
    · exact hD0_noU u₁ (by simp [U]) e he0 (Finset.mem_filter.mp h).2.1
    · exact hD0_noU u₂ (by simp [U]) e he0 (Finset.mem_filter.mp h).2.1
  obtain ⟨φ₁, hφ₁, _⟩ := extend_greedy_of_card_le_avail G hφ₀ hD0_disj_X1 hX1_card (by
    intro e he
    have heD0 : e ∉ D₀ := Finset.disjoint_right.mp hD0_disj_X1 he
    have hconf_le : (D₀.filter (fun f => G.Conflict e f)).card ≤ 15 := by
      rcases Finset.mem_union.mp he with h | h
      · have ⟨heu, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₀ (by simp [U]) heo heu (G.otherEnd_incident heu) heD0
          (hD0_noU u₁ (by simp [U])) (fun g _ hgo => hD0_noU _ hgo) hto_u1
      · have ⟨heu, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₀ (by simp [U]) heo heu (G.otherEnd_incident heu) heD0
          (hD0_noU u₂ (by simp [U])) (fun g _ hgo => hD0_noU _ hgo) hto_u2
    have h := avail_card_ge_of_conflict_le G D₀ φ₀ e hconf_le; dsimp only [D₀] at h; omega)
  -- Tier 2: `Xz = toOut z` (≤ 2) on `D₁ = D₀ ∪ X₁` (≤ 15 => ≥ 5)
  let D₁ : Finset E := D₀ ∪ X₁
  let Xz : Finset E := toOut z
  have hD1_no_c4 : ∀ x ∈ ({v, w₁, w₂, z} : Finset V), ∀ f ∈ D₁, ¬ G.Incident x f := by
    intro x hx f hf hinc
    have hxU : x ∈ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    rcases Finset.mem_union.mp hf with hf0 | hf1
    · exact hD0_noU x hxU f hf0 hinc
    · rcases Finset.mem_union.mp hf1 with hu1 | hu2
      · have hne : u₁ ≠ x := by
          simp at hx; rcases hx with rfl | rfl | rfl | rfl
          exact hvu1.symm; exact hu1w1; exact hu1w2; exact hu1z
        exact htoOut_not_inc (by simp [U]) hxU hne hu1 hinc
      · have hne : u₂ ≠ x := by
          simp at hx; rcases hx with rfl | rfl | rfl | rfl
          exact hvu2.symm; exact hu2w1; exact hu2w2; exact hu2z
        exact htoOut_not_inc (by simp [U]) hxU hne hu2 hinc
  have hD1_disj_Xz : Disjoint D₁ Xz := by
    rw [Finset.disjoint_left]; intro e he1 hez
    exact hD1_no_c4 z (by simp) e he1 (Finset.mem_filter.mp hez).2.1
  obtain ⟨φ₂, hφ₂, _⟩ := extend_greedy_of_card_le_avail G hφ₁ hD1_disj_Xz hto_z (by
    intro e he
    have heD1 : e ∉ D₁ := Finset.disjoint_right.mp hD1_disj_Xz he
    have ⟨hez, heo⟩ := (Finset.mem_filter.mp he).2
    have hconf_le : (D₁.filter (fun f => G.Conflict e f)).card ≤ 15 :=
      card_boundary_conflicts_in_D_le G hΔ U D₁ (by simp [U]) heo hez (G.otherEnd_incident hez) heD1
        (hD1_no_c4 z (by simp))
        (fun g hgz hgo => by rcases hz_inU g hgz hgo with ho | ho <;> exact ho ▸ hD1_no_c4 _ (by simp))
        hto_z
    have h := avail_card_ge_of_conflict_le G D₁ φ₁ e hconf_le; dsimp only [D₁, D₀] at h; omega)
  -- Tier 3a: `Xw1 = toOut w₁` (≤ 2) on `D₂ = D₁ ∪ Xz` (each sees ≤ 17 => ≥ 3 ≥ 2!)
  let D₂ : Finset E := D₁ ∪ Xz
  let Xw1 : Finset E := toOut w₁
  have hD2_inc_z : D₂.filter (fun f => G.Incident z f) ⊆ toOut z := by
    intro f hf; have ⟨hf2, hfz⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_union.mp hf2 with hf1 | hfz'
    · exact absurd hfz (hD1_no_c4 z (by simp) f hf1)
    · exact hfz'
  have hD2_no_vw : ∀ x ∈ ({v, w₁, w₂} : Finset V), ∀ f ∈ D₂, ¬ G.Incident x f := by
    intro x hx f hf hinc
    have hxU : x ∈ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    rcases Finset.mem_union.mp hf with hf1 | hfz
    · exact hD1_no_c4 x (by simp at hx ⊢; tauto) f hf1 hinc
    · have hne : z ≠ x := by
        simp at hx; rcases hx with rfl | rfl | rfl
        exact hvz.symm; exact hw1z.symm; exact hw2z.symm
      exact htoOut_not_inc (by simp [U]) hxU hne hfz hinc
  have hD2_disj_Xw1 : Disjoint D₂ Xw1 := by
    rw [Finset.disjoint_left]; intro e he2 hew
    exact hD2_no_vw w₁ (by simp) e he2 (Finset.mem_filter.mp hew).2.1
  obtain ⟨φ₃, hφ₃, _⟩ := extend_greedy_of_card_le_avail G hφ₂ hD2_disj_Xw1 hto_w1 (by
    intro e he
    have heD2 : e ∉ D₂ := Finset.disjoint_right.mp hD2_disj_Xw1 he
    have ⟨hew1, heo⟩ := (Finset.mem_filter.mp he).2
    set x := G.otherEnd w₁ e
    have hne : w₁ ≠ x := (G.otherEnd_ne hew1).symm
    have hex : G.Incident x e := G.otherEnd_incident hew1
    have hconf_le : (D₂.filter (fun f => G.Conflict e f)).card ≤ 17 := by
      refine le_trans (card_conflict_le_of_parts G D₂ hne hew1 hex
        (a := 0) (b := 3) (c := 5) (d := 9) ?_ (card_incD_le_sub_one G D₂ hΔ hex heD2) ?_
        (card_n2D_le G D₂ hΔ hex)) (by omega)
      · exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (hD2_no_vw w₁ (by simp))))
      · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₁ g)).erase e).biUnion
            (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) ⊆
            toOut z ∪ ((toOut w₁).erase e).biUnion (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) := by
          intro f hf
          obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
          have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg; have hgw := (Finset.mem_filter.mp hgw').2
          by_cases hgo : G.otherEnd w₁ g ∈ U
          · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf2, hfinc⟩ := Finset.mem_filter.mp hfd
            rcases hw1_inU g hgw hgo with ho | ho
            · exact absurd (ho ▸ hfinc) (hD2_no_vw v (by simp) f hf2)
            · exact Finset.mem_union_left _ (hD2_inc_z (Finset.mem_filter.mpr ⟨hf2, ho ▸ hfinc⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩⟩, hfg⟩)
        have hN := card_n2_out_le G D₂ hΔ w₁ ((toOut w₁).erase e) (fun g hg => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2.1)
        have hce : ((toOut w₁).erase e).card ≤ 1 := by dsimp only [Xw1] at he; rw [Finset.card_erase_of_mem he]; omega
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have h := avail_card_ge_of_conflict_le G D₂ φ₂ e hconf_le; dsimp only [D₂, D₁, D₀] at h; omega)
  -- Tier 3b: `Xw2 = toOut w₂` (≤ 2) on `D₃ = D₂ ∪ Xw1` (each sees ≤ 17 => ≥ 3 ≥ 2!)
  let D₃ : Finset E := D₂ ∪ Xw1
  let Xw2 : Finset E := toOut w₂
  have hD3_inc_z : D₃.filter (fun f => G.Incident z f) ⊆ toOut z := by
    intro f hf; have ⟨hf3, hfz⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_union.mp hf3 with hf2 | hfw1
    · exact hD2_inc_z (Finset.mem_filter.mpr ⟨hf2, hfz⟩)
    · exact absurd hfz (htoOut_not_inc (by simp [U]) (by simp [U]) hw1z hfw1)
  have hD3_no_vw2 : ∀ x ∈ ({v, w₂} : Finset V), ∀ f ∈ D₃, ¬ G.Incident x f := by
    intro x hx f hf hinc
    have hxU : x ∈ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    rcases Finset.mem_union.mp hf with hf2 | hfw1
    · exact hD2_no_vw x (by simp at hx ⊢; tauto) f hf2 hinc
    · have hne : w₁ ≠ x := by simp at hx; rcases hx with rfl | rfl; exact hvw1.symm; exact hw12
      exact htoOut_not_inc (by simp [U]) hxU hne hfw1 hinc
  have hD3_disj_Xw2 : Disjoint D₃ Xw2 := by
    rw [Finset.disjoint_left]; intro e he3 hew
    exact hD3_no_vw2 w₂ (by simp) e he3 (Finset.mem_filter.mp hew).2.1
  obtain ⟨φ₄, hφ₄, _⟩ := extend_greedy_of_card_le_avail G hφ₃ hD3_disj_Xw2 hto_w2 (by
    intro e he
    have heD3 : e ∉ D₃ := Finset.disjoint_right.mp hD3_disj_Xw2 he
    have ⟨hew2, heo⟩ := (Finset.mem_filter.mp he).2
    set x := G.otherEnd w₂ e
    have hne : w₂ ≠ x := (G.otherEnd_ne hew2).symm
    have hex : G.Incident x e := G.otherEnd_incident hew2
    have hconf_le : (D₃.filter (fun f => G.Conflict e f)).card ≤ 17 := by
      refine le_trans (card_conflict_le_of_parts G D₃ hne hew2 hex
        (a := 0) (b := 3) (c := 5) (d := 9) ?_ (card_incD_le_sub_one G D₃ hΔ hex heD3) ?_
        (card_n2D_le G D₃ hΔ hex)) (by omega)
      · exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (hD3_no_vw2 w₂ (by simp))))
      · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₂ g)).erase e).biUnion
            (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g) ⊆
            toOut z ∪ ((toOut w₂).erase e).biUnion (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g) := by
          intro f hf
          obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
          have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg; have hgw := (Finset.mem_filter.mp hgw').2
          by_cases hgo : G.otherEnd w₂ g ∈ U
          · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg; have ⟨hf3, hfinc⟩ := Finset.mem_filter.mp hfd
            rcases hw2_inU g hgw hgo with ho | ho
            · exact absurd (ho ▸ hfinc) (hD3_no_vw2 v (by simp) f hf3)
            · exact Finset.mem_union_left _ (hD3_inc_z (Finset.mem_filter.mpr ⟨hf3, ho ▸ hfinc⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩⟩, hfg⟩)
        have hN := card_n2_out_le G D₃ hΔ w₂ ((toOut w₂).erase e) (fun g hg => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2.1)
        have hce : ((toOut w₂).erase e).card ≤ 1 := by dsimp only [Xw2] at he; rw [Finset.card_erase_of_mem he]; omega
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have h := avail_card_ge_of_conflict_le G D₃ φ₃ e hconf_le; dsimp only [D₃, D₂, D₁, D₀] at h; omega)
  -- `D₄ = D₃ ∪ Xw2` has ALL 10 outer edges and NO internal edges!
  let D₄ : Finset E := D₃ ∪ Xw2
  have hD4_no_v : ∀ f ∈ D₄, ¬ G.Incident v f := by
    intro f hf hinc
    rcases Finset.mem_union.mp hf with hf3 | hfw2
    · exact hD3_no_vw2 v (by simp) f hf3 hinc
    · exact htoOut_not_inc (by simp [U]) (by simp [U]) hvw2.symm hfw2 hinc
  have hD4_inc : ∀ x ∈ ({u₁, u₂, w₁, w₂, z} : Finset V), D₄.filter (fun f => G.Incident x f) ⊆ toOut x := by
    intro x hx f hf
    have ⟨hf4, hfx⟩ := Finset.mem_filter.mp hf
    have hxU : x ∈ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    rcases Finset.mem_union.mp hf4 with hf3 | hfw2
    · rcases Finset.mem_union.mp hf3 with hf2 | hfw1
      · rcases Finset.mem_union.mp hf2 with hf1 | hfz
        · rcases Finset.mem_union.mp hf1 with hf0 | hfX1
          · exact absurd hfx (hD0_noU x hxU f hf0)
          · rcases Finset.mem_union.mp hfX1 with hu1 | hu2
            · by_cases h : x = u₁; exact h ▸ hu1
              exact absurd hfx (htoOut_not_inc (by simp [U]) hxU (Ne.symm h) hu1)
            · by_cases h : x = u₂; exact h ▸ hu2
              exact absurd hfx (htoOut_not_inc (by simp [U]) hxU (Ne.symm h) hu2)
        · by_cases h : x = z; exact h ▸ hfz
          exact absurd hfx (htoOut_not_inc (by simp [U]) hxU (Ne.symm h) hfz)
      · by_cases h : x = w₁; exact h ▸ hfw1
        exact absurd hfx (htoOut_not_inc (by simp [U]) hxU (Ne.symm h) hfw1)
    · by_cases h : x = w₂; exact h ▸ hfw2
      exact absurd hfx (htoOut_not_inc (by simp [U]) hxU (Ne.symm h) hfw2)
  have he_not_D4 : ∀ {e : E} {a b : V}, a ∈ U → b ∈ U → a ≠ b → G.Incident a e → G.Incident b e → e ∉ D₄ := by
    intro e a b ha hb hne hea heb he4
    by_cases hav : a = v
    · exact hD4_no_v e he4 (hav ▸ hea)
    · have ha5 : a ∈ ({u₁, u₂, w₁, w₂, z} : Finset V) := by simp [U] at ha; simp; tauto
      have hm := hD4_inc a ha5 (Finset.mem_filter.mpr ⟨he4, hea⟩)
      exact (Finset.mem_filter.mp hm).2.2 (G.incident_otherEnd_of_ne hea heb hne.symm ▸ hb)
  -- Step 2: List size lower bounds in `D₄` for the 7 internal edges!
  have hLw1z : 2 ≤ (G.avail D₄ φ₄ e_w1z).card := by
    refine avail_card_ge_of_conflict_le G D₄ φ₄ e_w1z (b := 18) ?_ |>.trans' (by omega)
    refine le_trans (card_conflict_le_of_parts G D₄ hw1z hew1z_w hew1z_z (a := 2) (b := 2) (c := 6) (d := 8)
      (le_trans (Finset.card_le_card (hD4_inc w₁ (by simp))) hto_w1)
      (le_trans (Finset.card_le_card (hD4_inc z (by simp))) hto_z) ?_ ?_) (by omega)
    · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₁ g)).erase e_w1z).biUnion
          (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) ⊆
          (toOut w₁).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) := by
        intro f hf; obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
        have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg; have hgw := (Finset.mem_filter.mp hgw').2
        by_cases hgo : G.otherEnd w₁ g ∈ U
        · rcases hw1_inU g hgw hgo with ho | ho
          · exact absurd (ho ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2)
              (hD4_no_v f (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1)
          · exact absurd (simple_eq_of_incident_both' G hsimp hw1z hgw (ho ▸ G.otherEnd_incident hgw) hew1z_w hew1z_z) hge
        · exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩
      have hN := card_n2_out_le G D₄ hΔ w₁ (toOut w₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
      exact le_trans (Finset.card_le_card hsub) (by omega)
    · have hsub : ((Finset.univ.filter (fun g : E => G.Incident z g)).erase e_w1z).biUnion
          (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g) ⊆
          toOut w₂ ∪ (toOut z).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g) := by
        intro f hf; obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
        have ⟨hge, hgz'⟩ := Finset.mem_erase.mp hg; have hgz := (Finset.mem_filter.mp hgz').2
        by_cases hgo : G.otherEnd z g ∈ U
        · rcases hz_inU g hgz hgo with ho | ho
          · exact absurd (simple_eq_of_incident_both' G hsimp hw1z (ho ▸ G.otherEnd_incident hgz) hgz hew1z_w hew1z_z) hge
          · have hf4 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1
            have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            exact Finset.mem_union_left _ (hD4_inc w₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz, hgo⟩, hfg⟩)
      have hN := card_n2_out_le G D₄ hΔ z (toOut z) (fun g hg => (Finset.mem_filter.mp hg).2.1)
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hLw2z : 2 ≤ (G.avail D₄ φ₄ e_w2z).card := by
    refine avail_card_ge_of_conflict_le G D₄ φ₄ e_w2z (b := 18) ?_ |>.trans' (by omega)
    refine le_trans (card_conflict_le_of_parts G D₄ hw2z hew2z_w hew2z_z (a := 2) (b := 2) (c := 6) (d := 8)
      (le_trans (Finset.card_le_card (hD4_inc w₂ (by simp))) hto_w2)
      (le_trans (Finset.card_le_card (hD4_inc z (by simp))) hto_z) ?_ ?_) (by omega)
    · have hsub : ((Finset.univ.filter (fun g : E => G.Incident w₂ g)).erase e_w2z).biUnion
          (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g) ⊆
          (toOut w₂).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g) := by
        intro f hf; obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
        have ⟨hge, hgw'⟩ := Finset.mem_erase.mp hg; have hgw := (Finset.mem_filter.mp hgw').2
        by_cases hgo : G.otherEnd w₂ g ∈ U
        · rcases hw2_inU g hgw hgo with ho | ho
          · exact absurd (ho ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2)
              (hD4_no_v f (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1)
          · exact absurd (simple_eq_of_incident_both' G hsimp hw2z hgw (ho ▸ G.otherEnd_incident hgw) hew2z_w hew2z_z) hge
        · exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩
      have hN := card_n2_out_le G D₄ hΔ w₂ (toOut w₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
      exact le_trans (Finset.card_le_card hsub) (by omega)
    · have hsub : ((Finset.univ.filter (fun g : E => G.Incident z g)).erase e_w2z).biUnion
          (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g) ⊆
          toOut w₁ ∪ (toOut z).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g) := by
        intro f hf; obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
        have ⟨hge, hgz'⟩ := Finset.mem_erase.mp hg; have hgz := (Finset.mem_filter.mp hgz').2
        by_cases hgo : G.otherEnd z g ∈ U
        · rcases hz_inU g hgz hgo with ho | ho
          · have hf4 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1
            have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
            exact Finset.mem_union_left _ (hD4_inc w₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩))
          · exact absurd (simple_eq_of_incident_both' G hsimp hw2z (ho ▸ G.otherEnd_incident hgz) hgz hew2z_w hew2z_z) hge
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz, hgo⟩, hfg⟩)
      have hN := card_n2_out_le G D₄ hΔ z (toOut z) (fun g hg => (Finset.mem_filter.mp hg).2.1)
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hLu12 : 4 ≤ (G.avail D₄ φ₄ e_u12).card := by
    refine avail_card_ge_of_conflict_le G D₄ φ₄ e_u12 (b := 16) ?_ |>.trans' (by omega)
    refine le_trans (card_conflict_le_of_parts G D₄ hu12 heu12_1 heu12_2 (a := 2) (b := 2) (c := 6) (d := 6)
      (le_trans (Finset.card_le_card (hD4_inc u₁ (by simp))) hto_u1)
      (le_trans (Finset.card_le_card (hD4_inc u₂ (by simp))) hto_u2) ?_ ?_) (by omega)
    · have hsub : ((Finset.univ.filter (fun g : E => G.Incident u₁ g)).erase e_u12).biUnion
          (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g) ⊆
          (toOut u₁).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g) := by
        intro f hf; obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
        have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
        by_cases hgo : G.otherEnd u₁ g ∈ U
        · rcases hu1_inU g hgu hgo with ho | ho
          · exact absurd (ho ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2)
              (hD4_no_v f (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1)
          · exact absurd (simple_eq_of_incident_both' G hsimp hu12 hgu (ho ▸ G.otherEnd_incident hgu) heu12_1 heu12_2) hge
        · exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
      have hN := card_n2_out_le G D₄ hΔ u₁ (toOut u₁) (fun g hg => (Finset.mem_filter.mp hg).2.1)
      exact le_trans (Finset.card_le_card hsub) (by omega)
    · have hsub : ((Finset.univ.filter (fun g : E => G.Incident u₂ g)).erase e_u12).biUnion
          (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g) ⊆
          (toOut u₂).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g) := by
        intro f hf; obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
        have ⟨hge, hgu'⟩ := Finset.mem_erase.mp hg; have hgu := (Finset.mem_filter.mp hgu').2
        by_cases hgo : G.otherEnd u₂ g ∈ U
        · rcases hu2_inU g hgu hgo with ho | ho
          · exact absurd (ho ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2)
              (hD4_no_v f (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).1)
          · exact absurd (simple_eq_of_incident_both' G hsimp hu12 (ho ▸ G.otherEnd_incident hgu) hgu heu12_1 heu12_2) hge
        · exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
      have hN := card_n2_out_le G D₄ hΔ u₂ (toOut u₂) (fun g hg => (Finset.mem_filter.mp hg).2.1)
      exact le_trans (Finset.card_le_card hsub) (by omega)
  -- Helper for `e_vw1` and `e_vw2` (≤ 16 => ≥ 4)
  have hLvw : ∀ (w : V) (e : E), w ∈ ({w₁, w₂} : Finset V) → v ≠ w →
      G.Incident v e → G.Incident w e → (toOut w).card ≤ 2 →
      (∀ g : E, G.Incident w g → G.otherEnd w g ∈ U → G.otherEnd w g = v ∨ G.otherEnd w g = z) →
      4 ≤ (G.avail D₄ φ₄ e).card := by
    intro w e hw hne hev hew hto_w hw_inU
    let Nw := (toOut w).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g)
    let Cov := toOut u₁ ∪ toOut u₂ ∪ toOut w₁ ∪ toOut w₂ ∪ toOut z ∪ Nw
    have hsub : D₄.filter (fun f => G.Conflict e f) ⊆ Cov := by
      intro f hf; have hf4 := (Finset.mem_filter.mp hf).1
      have hcov := conflict_cover_general G D₄ hne hev hew hf
      rcases Finset.mem_union.mp hcov with hL | hNw
      · rcases Finset.mem_union.mp hL with hInc | hNv
        · rcases Finset.mem_union.mp hInc with hIv | hIw
          · exact absurd (Finset.mem_filter.mp hIv).2 (hD4_no_v f hf4)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hww | hww
            · simp [Cov, hD4_inc w₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, hww ▸ (Finset.mem_filter.mp hIw).2⟩)]
            · simp [Cov, hD4_inc w₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, hww ▸ (Finset.mem_filter.mp hIw).2⟩)]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hNv
          have hgv := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
          rcases hv_edges g hgv with rfl | rfl | rfl | rfl
          · simp [Cov, hD4_inc u₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, hevu1_o ▸ hfinc⟩)]
          · simp [Cov, hD4_inc u₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, hevu2_o ▸ hfinc⟩)]
          · simp [Cov, hD4_inc w₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, hevw1_o ▸ hfinc⟩)]
          · simp [Cov, hD4_inc w₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, hevw2_o ▸ hfinc⟩)]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hNw
        have hgw := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
        by_cases hgo : G.otherEnd w g ∈ U
        · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
          rcases hw_inU g hgw hgo with ho | ho
          · exact absurd (ho ▸ hfinc) (hD4_no_v f hf4)
          · simp [Cov, hD4_inc z (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩)]
        · have hm : f ∈ Nw := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hNw := card_n2_out_le G D₄ hΔ w (toOut w) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₄.filter (fun f => G.Conflict e f)).card ≤ 16 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (toOut u₁ ∪ toOut u₂ ∪ toOut w₁ ∪ toOut w₂ ∪ toOut z) Nw
      have := Finset.card_union_le (toOut u₁ ∪ toOut u₂ ∪ toOut w₁ ∪ toOut w₂) (toOut z)
      have := Finset.card_union_le (toOut u₁ ∪ toOut u₂ ∪ toOut w₁) (toOut w₂)
      have := Finset.card_union_le (toOut u₁ ∪ toOut u₂) (toOut w₁)
      have := Finset.card_union_le (toOut u₁) (toOut u₂)
      change Nw.card ≤ (toOut w).card * 3 at hNw; omega
    have := avail_card_ge_of_conflict_le G D₄ φ₄ e hconf_le; omega
  have hLvw1 : 4 ≤ (G.avail D₄ φ₄ e_vw1).card := hLvw w₁ e_vw1 (by simp) hvw1 hevw1_v hevw1_w hto_w1 hw1_inU
  have hLvw2 : 4 ≤ (G.avail D₄ φ₄ e_vw2).card := hLvw w₂ e_vw2 (by simp) hvw2 hevw2_v hevw2_w hto_w2 hw2_inU
  -- Helper for `e_vu1` and `e_vu2` (≤ 14 => ≥ 6!)
  have hLvu : ∀ (u : V) (e : E), u ∈ ({u₁, u₂} : Finset V) → v ≠ u →
      G.Incident v e → G.Incident u e → (toOut u).card ≤ 2 →
      (∀ g : E, G.Incident u g → G.otherEnd u g ∈ U → G.otherEnd u g = v ∨ G.otherEnd u g = u₁ ∨ G.otherEnd u g = u₂) →
      6 ≤ (G.avail D₄ φ₄ e).card := by
    intro u e hu hne hev heu hto_u hu_inU
    let Nu := (toOut u).biUnion (fun g => (D₄.filter (fun f => G.Incident (G.otherEnd u g) f)).erase g)
    let Cov := toOut u₁ ∪ toOut u₂ ∪ toOut w₁ ∪ toOut w₂ ∪ Nu
    have hsub : D₄.filter (fun f => G.Conflict e f) ⊆ Cov := by
      intro f hf; have hf4 := (Finset.mem_filter.mp hf).1
      have hcov := conflict_cover_general G D₄ hne hev heu hf
      rcases Finset.mem_union.mp hcov with hL | hNu
      · rcases Finset.mem_union.mp hL with hInc | hNv
        · rcases Finset.mem_union.mp hInc with hIv | hIu
          · exact absurd (Finset.mem_filter.mp hIv).2 (hD4_no_v f hf4)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with huu | huu
            · simp [Cov, hD4_inc u₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, huu ▸ (Finset.mem_filter.mp hIu).2⟩)]
            · simp [Cov, hD4_inc u₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, huu ▸ (Finset.mem_filter.mp hIu).2⟩)]
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hNv
          have hgv := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
          rcases hv_edges g hgv with rfl | rfl | rfl | rfl
          · simp [Cov, hD4_inc u₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, hevu1_o ▸ hfinc⟩)]
          · simp [Cov, hD4_inc u₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, hevu2_o ▸ hfinc⟩)]
          · simp [Cov, hD4_inc w₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, hevw1_o ▸ hfinc⟩)]
          · simp [Cov, hD4_inc w₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, hevw2_o ▸ hfinc⟩)]
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hNu
        have hgu := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
        by_cases hgo : G.otherEnd u g ∈ U
        · have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
          rcases hu_inU g hgu hgo with ho | ho | ho
          · exact absurd (ho ▸ hfinc) (hD4_no_v f hf4)
          · simp [Cov, hD4_inc u₁ (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩)]
          · simp [Cov, hD4_inc u₂ (by simp) (Finset.mem_filter.mpr ⟨hf4, ho ▸ hfinc⟩)]
        · have hm : f ∈ Nu := Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo⟩, hfg⟩
          simp [Cov, hm]
    have hNu := card_n2_out_le G D₄ hΔ u (toOut u) (fun g hg => (Finset.mem_filter.mp hg).2.1)
    have hconf_le : (D₄.filter (fun f => G.Conflict e f)).card ≤ 14 := by
      have hc := Finset.card_le_card hsub; dsimp only [Cov] at hc
      have := Finset.card_union_le (toOut u₁ ∪ toOut u₂ ∪ toOut w₁ ∪ toOut w₂) Nu
      have := Finset.card_union_le (toOut u₁ ∪ toOut u₂ ∪ toOut w₁) (toOut w₂)
      have := Finset.card_union_le (toOut u₁ ∪ toOut u₂) (toOut w₁)
      have := Finset.card_union_le (toOut u₁) (toOut u₂)
      change Nu.card ≤ (toOut u).card * 3 at hNu; omega
    have := avail_card_ge_of_conflict_le G D₄ φ₄ e hconf_le; omega
  have hLvu1 : 6 ≤ (G.avail D₄ φ₄ e_vu1).card :=
    hLvu u₁ e_vu1 (by simp) hvu1 hevu1_v hevu1_u hto_u1 (fun g hgu hgo => by rcases hu1_inU g hgu hgo with h | h; exact Or.inl h; exact Or.inr (Or.inr h))
  have hLvu2 : 6 ≤ (G.avail D₄ φ₄ e_vu2).card :=
    hLvu u₂ e_vu2 (by simp) hvu2 hevu2_v hevu2_u hto_u2 (fun g hgu hgo => by rcases hu2_inU g hgu hgo with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
  -- KEY INCLUSION: `avail D₄ φ₄ e_vu1 ∩ avail D₄ φ₄ e_vu2 ⊆ avail D₄ φ₄ e_u12`!
  have hinc : ∀ c, c ∈ G.avail D₄ φ₄ e_vu1 → c ∈ G.avail D₄ φ₄ e_vu2 → c ∈ G.avail D₄ φ₄ e_u12 := by
    intro c hc1 hc2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨f, hf, hfc⟩ := Finset.mem_image.mp hmem
    have ⟨hf4, a, b, ha, hb, hab⟩ := Finset.mem_filter.mp hf
    have ha_u : a = u₁ ∨ a = u₂ := by
      by_cases h1 : a = u₁; exact Or.inl h1
      exact Or.inr ((G.incident_otherEnd_of_ne heu12_1 ha h1).trans heu12_o)
    rcases ha_u with h1 | h2
    · exact (Finset.mem_sdiff.mp hc1).2 (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf4, a, b, h1.symm ▸ hevu1_u, hb, hab⟩, hfc⟩)
    · exact (Finset.mem_sdiff.mp hc2).2 (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf4, a, b, h2.symm ▸ hevu2_u, hb, hab⟩, hfc⟩)
  -- Apply `c3_c4_colors_exists`!
  obtain ⟨cw1, cw2, cv1, cv2, cu, ctu1, ctu2, hcw1, hcw2, hcv1, hcv2, hcu, hctu1, hctu2,
    h_w1w2, h_w1v1, h_w1v2, h_w1t1, h_w1t2, h_w2v1, h_w2v2, h_w2t1, h_w2t2,
    h_v1v2, h_v1u, h_v1t1, h_v1t2, h_v2u, h_v2t1, h_v2t2, h_ut1, h_ut2, h_t1t2⟩ :=
    c3_c4_colors_exists _ _ _ _ _ _ _ hLw1z hLw2z hLvw1 hLvw2 hLu12 hLvu1 hLvu2 hinc
  -- Non-conflict of `e_u12` with `e_w1z` and `e_w2z`!
  have no_conf_of : ∀ {e₁ e₂ : E} {a₁ b₁ a₂ b₂ : V},
      a₁ ≠ b₁ → a₂ ≠ b₂ → G.Incident a₁ e₁ → G.Incident b₁ e₁ → G.Incident a₂ e₂ → G.Incident b₂ e₂ →
      a₁ ≠ a₂ → a₁ ≠ b₂ → b₁ ≠ a₂ → b₁ ≠ b₂ →
      ¬ G.Adj a₁ a₂ → ¬ G.Adj a₁ b₂ → ¬ G.Adj b₁ a₂ → ¬ G.Adj b₁ b₂ → ¬ G.Conflict e₁ e₂ := by
    intro e₁ e₂ a₁ b₁ a₂ b₂ hne1 hne2 h1a h1b h2a h2b h11 h12 h21 h22 ha11 ha12 ha21 ha22 ⟨x, y, hx, hy, hxy⟩
    have hx_eq : x = a₁ ∨ x = b₁ := by
      by_cases hxa : x = a₁; exact Or.inl hxa
      exact Or.inr ((G.incident_otherEnd_of_ne h1a hx hxa).trans (G.incident_otherEnd_of_ne h1a h1b hne1.symm).symm)
    have hy_eq : y = a₂ ∨ y = b₂ := by
      by_cases hya : y = a₂; exact Or.inl hya
      exact Or.inr ((G.incident_otherEnd_of_ne h2a hy hya).trans (G.incident_otherEnd_of_ne h2a h2b hne2.symm).symm)
    rcases hx_eq with rfl | rfl <;> rcases hy_eq with rfl | rfl <;> rcases hxy with heq | hadj
    all_goals first | exact h11 heq | exact h12 heq | exact h21 heq | exact h22 heq |
      exact ha11 hadj | exact ha12 hadj | exact ha21 hadj | exact ha22 hadj
  have hnc_uw1 : ¬ G.Conflict e_u12 e_w1z :=
    no_conf_of hu12 hw1z heu12_1 heu12_2 hew1z_w hew1z_z hu1w1 hu1z hu2w1 hu2z
      hno_u1w1 hno_u1z hno_u2w1 hno_u2z
  have hnc_uw2 : ¬ G.Conflict e_u12 e_w2z :=
    no_conf_of hu12 hw2z heu12_1 heu12_2 hew2z_w hew2z_z hu1w2 hu1z hu2w2 hu2z
      hno_u1w2 hno_u1z hno_u2w2 hno_u2z
  -- Membership exclusion checks for the 7 sequential extensions
  have not_inc_of_ends : ∀ {e : E} {a b c : V}, a ≠ b → G.Incident a e → G.Incident b e → c ≠ a → c ≠ b → ¬ G.Incident c e :=
    fun hab ha hb hca hcb hc => hcb ((G.incident_otherEnd_of_ne ha hc hca).trans (G.incident_otherEnd_of_ne ha hb hab.symm).symm)
  have hn1 : e_w1z ∉ D₄ := he_not_D4 (by simp [U]) (by simp [U]) hw1z hew1z_w hew1z_z
  have hn2 : e_w2z ∉ D₄ ∪ {e_w1z} := fun h => by
    rcases Finset.mem_union.mp h with h4 | h1
    · exact he_not_D4 (by simp [U]) (by simp [U]) hw2z hew2z_w hew2z_z h4
    · exact not_inc_of_ends hw1z hew1z_w hew1z_z hw12.symm hw2z (Finset.mem_singleton.mp h1 ▸ hew2z_w)
  have hn3 : e_vw1 ∉ D₄ ∪ {e_w1z} ∪ {e_w2z} := fun h => by
    rcases Finset.mem_union.mp h with h5 | h2
    · rcases Finset.mem_union.mp h5 with h4 | h1
      · exact he_not_D4 (by simp [U]) (by simp [U]) hvw1 hevw1_v hevw1_w h4
      · exact not_inc_of_ends hw1z hew1z_w hew1z_z hvw1 hvz (Finset.mem_singleton.mp h1 ▸ hevw1_v)
    · exact not_inc_of_ends hw2z hew2z_w hew2z_z hvw2 hvz (Finset.mem_singleton.mp h2 ▸ hevw1_v)
  have hn4 : e_vw2 ∉ D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} := fun h => by
    rcases Finset.mem_union.mp h with h6 | h3
    · rcases Finset.mem_union.mp h6 with h5 | h2
      · rcases Finset.mem_union.mp h5 with h4 | h1
        · exact he_not_D4 (by simp [U]) (by simp [U]) hvw2 hevw2_v hevw2_w h4
        · exact not_inc_of_ends hw1z hew1z_w hew1z_z hvw1 hvz (Finset.mem_singleton.mp h1 ▸ hevw2_v)
      · exact not_inc_of_ends hw2z hew2z_w hew2z_z hvw2 hvz (Finset.mem_singleton.mp h2 ▸ hevw2_v)
    · exact not_inc_of_ends hvw1 hevw1_v hevw1_w hvw2.symm hw12.symm (Finset.mem_singleton.mp h3 ▸ hevw2_w)
  have hn5 : e_u12 ∉ D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} := fun h => by
    rcases Finset.mem_union.mp h with h7 | h4'
    · rcases Finset.mem_union.mp h7 with h6 | h3
      · rcases Finset.mem_union.mp h6 with h5 | h2
        · rcases Finset.mem_union.mp h5 with h4 | h1
          · exact he_not_D4 (by simp [U]) (by simp [U]) hu12 heu12_1 heu12_2 h4
          · exact not_inc_of_ends hw1z hew1z_w hew1z_z hu1w1 hu1z (Finset.mem_singleton.mp h1 ▸ heu12_1)
        · exact not_inc_of_ends hw2z hew2z_w hew2z_z hu1w2 hu1z (Finset.mem_singleton.mp h2 ▸ heu12_1)
      · exact not_inc_of_ends hvw1 hevw1_v hevw1_w hvu1.symm hu1w1 (Finset.mem_singleton.mp h3 ▸ heu12_1)
    · exact not_inc_of_ends hvw2 hevw2_v hevw2_w hvu1.symm hu1w2 (Finset.mem_singleton.mp h4' ▸ heu12_1)
  have hn6 : e_vu1 ∉ D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12} := fun h => by
    rcases Finset.mem_union.mp h with h8 | h5'
    · rcases Finset.mem_union.mp h8 with h7 | h4'
      · rcases Finset.mem_union.mp h7 with h6 | h3
        · rcases Finset.mem_union.mp h6 with h5 | h2
          · rcases Finset.mem_union.mp h5 with h4 | h1
            · exact he_not_D4 (by simp [U]) (by simp [U]) hvu1 hevu1_v hevu1_u h4
            · exact not_inc_of_ends hw1z hew1z_w hew1z_z hvw1 hvz (Finset.mem_singleton.mp h1 ▸ hevu1_v)
          · exact not_inc_of_ends hw2z hew2z_w hew2z_z hvw2 hvz (Finset.mem_singleton.mp h2 ▸ hevu1_v)
        · exact not_inc_of_ends hvw1 hevw1_v hevw1_w hvu1.symm hu1w1 (Finset.mem_singleton.mp h3 ▸ hevu1_u)
      · exact not_inc_of_ends hvw2 hevw2_v hevw2_w hvu1.symm hu1w2 (Finset.mem_singleton.mp h4' ▸ hevu1_u)
    · exact not_inc_of_ends hu12 heu12_1 heu12_2 hvu1 hvu2 (Finset.mem_singleton.mp h5' ▸ hevu1_v)
  have hn7 : e_vu2 ∉ D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12} ∪ {e_vu1} := fun h => by
    rcases Finset.mem_union.mp h with h9 | h6'
    · rcases Finset.mem_union.mp h9 with h8 | h5'
      · rcases Finset.mem_union.mp h8 with h7 | h4'
        · rcases Finset.mem_union.mp h7 with h6 | h3
          · rcases Finset.mem_union.mp h6 with h5 | h2
            · rcases Finset.mem_union.mp h5 with h4 | h1
              · exact he_not_D4 (by simp [U]) (by simp [U]) hvu2 hevu2_v hevu2_u h4
              · exact not_inc_of_ends hw1z hew1z_w hew1z_z hvw1 hvz (Finset.mem_singleton.mp h1 ▸ hevu2_v)
            · exact not_inc_of_ends hw2z hew2z_w hew2z_z hvw2 hvz (Finset.mem_singleton.mp h2 ▸ hevu2_v)
          · exact not_inc_of_ends hvw1 hevw1_v hevw1_w hvu2.symm hu2w1 (Finset.mem_singleton.mp h3 ▸ hevu2_u)
        · exact not_inc_of_ends hvw2 hevw2_v hevw2_w hvu2.symm hu2w2 (Finset.mem_singleton.mp h4' ▸ hevu2_u)
      · exact not_inc_of_ends hu12 heu12_1 heu12_2 hvu1 hvu2 (Finset.mem_singleton.mp h5' ▸ hevu2_v)
    · exact not_inc_of_ends hvu1 hevu1_v hevu1_u hvu2.symm hu12.symm (Finset.mem_singleton.mp h6' ▸ hevu2_u)
  -- Execute the 7 explicit extensions!
  let ψ1 := Function.update φ₄ e_w1z cw1
  have hψ1 : G.IsPartialStrongColoring (D₄ ∪ {e_w1z}) ψ1 :=
    extend_single_with_color G (by dsimp only [D₄, D₃, D₂, D₁, D₀]; exact hφ₄) hn1 hcw1
  have hcw2_1 : cw2 ∈ G.avail (D₄ ∪ {e_w1z}) ψ1 e_w2z :=
    mem_avail_update_of_mem_avail G hn1 hcw2 (fun _ => h_w1w2.symm)
  let ψ2 := Function.update ψ1 e_w2z cw2
  have hψ2 : G.IsPartialStrongColoring (D₄ ∪ {e_w1z} ∪ {e_w2z}) ψ2 :=
    extend_single_with_color G hψ1 hn2 hcw2_1
  have hcv1_2 : cv1 ∈ G.avail (D₄ ∪ {e_w1z} ∪ {e_w2z}) ψ2 e_vw1 :=
    mem_avail_update_of_mem_avail G hn2
      (mem_avail_update_of_mem_avail G hn1 hcv1 (fun _ => h_w1v1.symm)) (fun _ => h_w2v1.symm)
  let ψ3 := Function.update ψ2 e_vw1 cv1
  have hψ3 : G.IsPartialStrongColoring (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1}) ψ3 :=
    extend_single_with_color G hψ2 hn3 hcv1_2
  have hcv2_3 : cv2 ∈ G.avail (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1}) ψ3 e_vw2 :=
    mem_avail_update_of_mem_avail G hn3
      (mem_avail_update_of_mem_avail G hn2
        (mem_avail_update_of_mem_avail G hn1 hcv2 (fun _ => h_w1v2.symm)) (fun _ => h_w2v2.symm))
      (fun _ => h_v1v2.symm)
  let ψ4 := Function.update ψ3 e_vw2 cv2
  have hψ4 : G.IsPartialStrongColoring (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2}) ψ4 :=
    extend_single_with_color G hψ3 hn4 hcv2_3
  have hcu_4 : cu ∈ G.avail (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2}) ψ4 e_u12 :=
    mem_avail_update_of_mem_avail G hn4
      (mem_avail_update_of_mem_avail G hn3
        (mem_avail_update_of_mem_avail G hn2
          (mem_avail_update_of_mem_avail G hn1 hcu (fun h => absurd h hnc_uw1))
          (fun h => absurd h hnc_uw2)) (fun _ => h_v1u.symm)) (fun _ => h_v2u.symm)
  let ψ5 := Function.update ψ4 e_u12 cu
  have hψ5 : G.IsPartialStrongColoring (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12}) ψ5 :=
    extend_single_with_color G hψ4 hn5 hcu_4
  have hctu1_5 : ctu1 ∈ G.avail (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12}) ψ5 e_vu1 :=
    mem_avail_update_of_mem_avail G hn5
      (mem_avail_update_of_mem_avail G hn4
        (mem_avail_update_of_mem_avail G hn3
          (mem_avail_update_of_mem_avail G hn2
            (mem_avail_update_of_mem_avail G hn1 hctu1 (fun _ => h_w1t1.symm))
            (fun _ => h_w2t1.symm)) (fun _ => h_v1t1.symm)) (fun _ => h_v2t1.symm)) (fun _ => h_ut1.symm)
  let ψ6 := Function.update ψ5 e_vu1 ctu1
  have hψ6 : G.IsPartialStrongColoring (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12} ∪ {e_vu1}) ψ6 :=
    extend_single_with_color G hψ5 hn6 hctu1_5
  have hctu2_6 : ctu2 ∈ G.avail (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12} ∪ {e_vu1}) ψ6 e_vu2 :=
    mem_avail_update_of_mem_avail G hn6
      (mem_avail_update_of_mem_avail G hn5
        (mem_avail_update_of_mem_avail G hn4
          (mem_avail_update_of_mem_avail G hn3
            (mem_avail_update_of_mem_avail G hn2
              (mem_avail_update_of_mem_avail G hn1 hctu2 (fun _ => h_w1t2.symm))
              (fun _ => h_w2t2.symm)) (fun _ => h_v1t2.symm)) (fun _ => h_v2t2.symm)) (fun _ => h_ut2.symm))
      (fun _ => h_t1t2.symm)
  let ψ7 := Function.update ψ6 e_vu2 ctu2
  have hψ7 : G.IsPartialStrongColoring (D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12} ∪ {e_vu1} ∪ {e_vu2}) ψ7 :=
    extend_single_with_color G hψ6 hn7 hctu2_6
  have huniv : D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12} ∪ {e_vu1} ∪ {e_vu2} = Finset.univ := by
    ext e; simp only [Finset.mem_univ, iff_true]
    have mem_D4 : e ∈ D₄ → e ∈ D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12} ∪ {e_vu1} ∪ {e_vu2} := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))))
    have mem_v : (e = e_vu1 ∨ e = e_vu2 ∨ e = e_vw1 ∨ e = e_vw2) →
        e ∈ D₄ ∪ {e_w1z} ∪ {e_w2z} ∪ {e_vw1} ∪ {e_vw2} ∪ {e_u12} ∪ {e_vu1} ∪ {e_vu2} := by
      rintro (rfl | rfl | rfl | rfl)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · have hm := h_inU_mem e h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))))))
      · exact mem_v (Or.inr (Or.inr (Or.inl rfl)))
      · exact mem_v (Or.inr (Or.inr (Or.inr rfl)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      · exact mem_v (Or.inl rfl)
      · exact mem_v (Or.inr (Or.inl rfl))
    · have hmem : e ∈ toOut (G.ends e).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ?_⟩
        have ho : G.otherEnd (G.ends e).1 e = (G.ends e).2 := by unfold otherEnd; simp
        rwa [ho]
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
      · exact mem_v (hv_edges e (Or.inl h1.symm))
      · rw [h1] at hmem; exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))))
      · rw [h1] at hmem; exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))))
      · rw [h1] at hmem; exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
      · rw [h1] at hmem; exact mem_D4 (Finset.mem_union_right _ hmem)
      · rw [h1] at hmem; exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))
    · have hmem : e ∈ toOut (G.ends e).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ?_⟩
        have ho : G.otherEnd (G.ends e).2 e = (G.ends e).1 := by unfold otherEnd; simp [G.loopless e]
        rwa [ho]
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2
      · exact mem_v (hv_edges e (Or.inr h2.symm))
      · rw [h2] at hmem; exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))))
      · rw [h2] at hmem; exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))))
      · rw [h2] at hmem; exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
      · rw [h2] at hmem; exact mem_D4 (Finset.mem_union_right _ hmem)
      · rw [h2] at hmem; exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))
    · exact mem_D4 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)))))
  exact ⟨ψ7, G.isStrongColoring_of_partial_univ (by rw [← huniv]; exact hψ7)⟩

/-- **Minimal Counterexample Has All Triangles Vertex-Disjoint from All 4-Cycles (`Δ ≤ 4, k = 20`):** -/
theorem minimal_counterexample_no_c3_c4_vertex_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (v u₁ u₂ w₁ w₂ z : V)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvw1 : v ≠ w₁) (hvw2 : v ≠ w₂) (hvz : v ≠ z)
    (hu12 : u₁ ≠ u₂) (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂) (hu1z : u₁ ≠ z)
    (hu2w1 : u₂ ≠ w₁) (hu2w2 : u₂ ≠ w₂) (hu2z : u₂ ≠ z)
    (hw12 : w₁ ≠ w₂) (hw1z : w₁ ≠ z) (hw2z : w₂ ≠ z)
    (h_vu1 : G.Adj v u₁) (h_vu2 : G.Adj v u₂) (h_u12 : G.Adj u₁ u₂)
    (h_vw1 : G.Adj v w₁) (h_vw2 : G.Adj v w₂) (h_w1z : G.Adj w₁ z) (h_w2z : G.Adj w₂ z) : False := by
  have hsimp : G.IsSimple := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  -- Every chord inside U is eliminated by bowtie, diamond, or house!
  have hno_w12 : ¬ G.Adj w₁ w₂ := fun h =>
    minimal_counterexample_no_bowtie_20 G hΔ hcounter hmin v u₁ u₂ w₁ w₂
      hvu1 hvu2 hvw1 hvw2 hu12 hu1w1 hu1w2 hu2w1 hu2w2 hw12
      h_vu1 h_vu2 h_u12 h_vw1 h_vw2 h
  have hno_vz : ¬ G.Adj v z := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v z w₁ w₂
      hvz hvw1 hvw2 hw1z.symm hw2z.symm hw12 h h_vw1 h_vw2 (G.adj_symm h_w1z) (G.adj_symm h_w2z)
  have hno_u1w1 : ¬ G.Adj u₁ w₁ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v u₁ u₂ w₁
      hvu1 hvu2 hvw1 hu12 hu1w1 hu2w1 h_vu1 h_vu2 h_vw1 h_u12 h
  have hno_u1w2 : ¬ G.Adj u₁ w₂ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v u₁ u₂ w₂
      hvu1 hvu2 hvw2 hu12 hu1w2 hu2w2 h_vu1 h_vu2 h_vw2 h_u12 h
  have hno_u2w1 : ¬ G.Adj u₂ w₁ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v u₂ u₁ w₁
      hvu2 hvu1 hvw1 hu12.symm hu2w1 hu1w1 h_vu2 h_vu1 h_vw1 (G.adj_symm h_u12) h
  have hno_u2w2 : ¬ G.Adj u₂ w₂ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v u₂ u₁ w₂
      hvu2 hvu1 hvw2 hu12.symm hu2w2 hu1w2 h_vu2 h_vu1 h_vw2 (G.adj_symm h_u12) h
  have hno_u1z : ¬ G.Adj u₁ z := fun h =>
    minimal_counterexample_no_house_20 G hΔ hcounter hmin u₂ v u₁ w₁ z
      hvu2.symm hu12.symm hu2w1 hu2z hvu1 hvw1 hvz hu1w1 hu1z hw1z
      (G.adj_symm h_vu2) (G.adj_symm h_u12) h_vu1 h_vw1 h h_w1z
  have hno_u2z : ¬ G.Adj u₂ z := fun h =>
    minimal_counterexample_no_house_20 G hΔ hcounter hmin u₁ v u₂ w₁ z
      hvu1.symm hu12 hu1w1 hu1z hvu2 hvw1 hvz hu2w1 hu2z hw1z
      (G.adj_symm h_vu1) h_u12 h_vu2 h_vw1 h h_w1z
  let U : Finset V := {v, u₁, u₂, w₁, w₂, z}
  have hcol := hmin _ _ (G.deleteVertices U) (G.deleteVertices_maxDegreeLe U hΔ)
    (G.deleteVertices_size_lt U ⟨v, by simp [U]⟩)
  exact hcounter (c3_c4_vertex_reduction_20 G hsimp hΔ v u₁ u₂ w₁ w₂ z
    hvu1 hvu2 hvw1 hvw2 hvz hu12 hu1w1 hu1w2 hu1z hu2w1 hu2w2 hu2z hw12 hw1z hw2z
    h_vu1 h_vu2 h_u12 h_vw1 h_vw2 h_w1z h_w2z
    hno_w12 hno_vz hno_u1w1 hno_u1w2 hno_u2w1 hno_u2w2 hno_u1z hno_u2z hcol)

end ErdosProof
