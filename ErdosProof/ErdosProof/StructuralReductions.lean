/-
  Formal verification of Unconditional Structural Reductions for Strong Edge-Colorings:
  - Part 1: Generalized No-Parallel-Edges Reduction (`k ≥ 2Δ² - 4Δ + 2`, specializing to
    `k ≥ 18` for `Δ ≤ 4`) and minimal-counterexample simplicity corollary.
  - Part 3: Degree-3 Spacing Reduction at `k = 20` for simple graphs with `Δ ≤ 4`:
    `δ(G) ≥ 3`, no two vertices of degree ≤ 3 at distance ≤ 2, and no degree-3 vertex
    in a 3-cycle or 4-cycle.
-/

import ErdosProof.FourCutGluing

open Finset BigOperators

namespace ErdosProof

open LooplessMultigraph

namespace LooplessMultigraph

variable {V E : Type*}

/-- Two distinct edges are parallel if they share the same unordered pair of endpoints. -/
def IsParallel (G : LooplessMultigraph V E) (e₁ e₂ : E) : Prop :=
  e₁ ≠ e₂ ∧ (G.ends e₁ = G.ends e₂ ∨ G.ends e₁ = ((G.ends e₂).2, (G.ends e₂).1))

/-- A loopless multigraph is simple if it has no pair of parallel edges. -/
def IsSimple (G : LooplessMultigraph V E) : Prop :=
  ∀ e₁ e₂ : E, ¬ G.IsParallel e₁ e₂

/-- The other endpoint of an edge `e` incident to vertex `v`. -/
def otherEnd [DecidableEq V] (G : LooplessMultigraph V E) (v : V) (e : E) : V :=
  if (G.ends e).1 = v then (G.ends e).2 else (G.ends e).1

lemma otherEnd_incident [DecidableEq V] (G : LooplessMultigraph V E) {v : V} {e : E}
    (_h : G.Incident v e) : G.Incident (G.otherEnd v e) e := by
  unfold otherEnd Incident
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma otherEnd_ne [DecidableEq V] (G : LooplessMultigraph V E) {v : V} {e : E}
    (h : G.Incident v e) : G.otherEnd v e ≠ v := by
  unfold otherEnd
  have hne := G.loopless e
  split_ifs with h1
  · rw [← h1]; exact hne.symm
  · rcases h with h | h
    · exact absurd h.symm h1
    · rw [h]; exact hne

lemma incident_otherEnd_of_ne [DecidableEq V] (G : LooplessMultigraph V E) {u v : V} {e : E}
    (hu : G.Incident u e) (hv : G.Incident v e) (hne : v ≠ u) :
    v = G.otherEnd u e := by
  unfold otherEnd
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact absurd (hv.trans hu.symm) hne
  · simp [hu.symm, hv]
  · have h1 : (G.ends e).1 ≠ u := by rw [hu]; exact G.loopless e
    simp [h1, hv]
  · exact absurd (hv.trans hu.symm) hne

/-- Deleting a single edge `e₀` from `G`. -/
def deleteEdge (G : LooplessMultigraph V E) (e₀ : E) :
    LooplessMultigraph V { e : E // e ≠ e₀ } where
  ends e := G.ends e.val
  loopless e := G.loopless e.val

lemma deleteEdge_maxDegreeLe [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (e₀ : E) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ) :
    (G.deleteEdge e₀).MaxDegreeLe Δ := by
  intro v
  unfold degree
  have hinj : Function.Injective (Subtype.val : { e : E // e ≠ e₀ } → E) := Subtype.val_injective
  have hle : (Finset.univ.filter (fun e : { e : E // e ≠ e₀ } => (G.deleteEdge e₀).Incident v e)).card ≤
      G.degree v := by
    rw [← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩
  exact le_trans hle (hΔ v)

lemma deleteEdge_size_lt [Fintype V] [Fintype E] [DecidableEq E]
    (_G : LooplessMultigraph V E) (e₀ : E) :
    Fintype.card V + Fintype.card { e : E // e ≠ e₀ } < Fintype.card V + Fintype.card E := by
  have hE : Fintype.card { e : E // e ≠ e₀ } < Fintype.card E := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
    omega
  omega

/-- Deleting a vertex `v₀` and all its incident edges from `G` (induced subgraph `G - v₀`). -/
def deleteVertex (G : LooplessMultigraph V E) (v₀ : V) :
    LooplessMultigraph { v : V // v ≠ v₀ } { e : E // ¬ G.Incident v₀ e } where
  ends e :=
    (⟨(G.ends e.val).1, fun h => e.property (Or.inl h.symm)⟩,
     ⟨(G.ends e.val).2, fun h => e.property (Or.inr h.symm)⟩)
  loopless e := by
    intro h
    exact G.loopless e.val (congrArg Subtype.val h)

lemma deleteVertex_maxDegreeLe [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (v₀ : V) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ) :
    (G.deleteVertex v₀).MaxDegreeLe Δ := by
  intro v
  unfold degree
  have hinj : Function.Injective (Subtype.val : { e : E // ¬ G.Incident v₀ e } → E) := Subtype.val_injective
  have hle : (Finset.univ.filter (fun e : { e : E // ¬ G.Incident v₀ e } =>
      (G.deleteVertex v₀).Incident v e)).card ≤ G.degree v.val := by
    rw [← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have hinc := (Finset.mem_filter.mp he').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hinc with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  exact le_trans hle (hΔ v.val)

lemma deleteVertex_size_lt [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (v₀ : V) :
    Fintype.card { v : V // v ≠ v₀ } + Fintype.card { e : E // ¬ G.Incident v₀ e } <
      Fintype.card V + Fintype.card E := by
  have hV : Fintype.card { v : V // v ≠ v₀ } < Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  have hE : Fintype.card { e : E // ¬ G.Incident v₀ e } ≤ Fintype.card E :=
    Fintype.card_subtype_le _
  omega

instance [Fintype E] [DecidableEq V] (G : LooplessMultigraph V E) (u v : V) :
    Decidable (G.Adj u v) := by
  unfold Adj; infer_instance

instance [Fintype V] [Fintype E] [DecidableEq V] (G : LooplessMultigraph V E) (e₁ e₂ : E) :
    Decidable (G.Conflict e₁ e₂) := by
  unfold Conflict; infer_instance

/-- Conflicts between edges not incident to `v₀` are preserved in the induced subgraph `G - v₀`. -/
lemma conflict_deleteVertex (G : LooplessMultigraph V E) (v₀ : V)
    {e₁ e₂ : { e : E // ¬ G.Incident v₀ e }}
    (hconf : G.Conflict e₁.val e₂.val) :
    (G.deleteVertex v₀).Conflict e₁ e₂ := by
  obtain ⟨u, v, hu, hv, huv⟩ := hconf
  have hu_ne : u ≠ v₀ := fun h => e₁.property (h ▸ hu)
  have hv_ne : v ≠ v₀ := fun h => e₂.property (h ▸ hv)
  refine ⟨⟨u, hu_ne⟩, ⟨v, hv_ne⟩, ?_, ?_, ?_⟩
  · rcases hu with h | h <;> [left; right] <;> exact Subtype.ext h
  · rcases hv with h | h <;> [left; right] <;> exact Subtype.ext h
  · rcases huv with rfl | ⟨h, hh | hh⟩
    · exact Or.inl rfl
    · right
      have hnv : ¬ G.Incident v₀ h := by
        intro hinc
        rcases hinc with h1 | h2
        · rw [hh] at h1; exact hu_ne h1.symm
        · rw [hh] at h2; exact hv_ne h2.symm
      refine ⟨⟨h, hnv⟩, Or.inl ?_⟩
      exact Prod.ext (Subtype.ext (by simp [deleteVertex, hh])) (Subtype.ext (by simp [deleteVertex, hh]))
    · right
      have hnv : ¬ G.Incident v₀ h := by
        intro hinc
        rcases hinc with h1 | h2
        · rw [hh] at h1; exact hv_ne h1.symm
        · rw [hh] at h2; exact hu_ne h2.symm
      refine ⟨⟨h, hnv⟩, Or.inr ?_⟩
      exact Prod.ext (Subtype.ext (by simp [deleteVertex, hh])) (Subtype.ext (by simp [deleteVertex, hh]))

end LooplessMultigraph

/-! ### Part 1: Generalized No-Parallel-Edges Reduction (k ≥ 2Δ² - 4Δ + 2; k ≥ 18 for Δ = 4) -/

/--
**Generalized Parallel-Edge Reduction Theorem:**
If `G` is a finite loopless multigraph with `Δ(G) ≤ Δ` (`Δ ≥ 2`) containing parallel edges `e₁, e₂`,
and `G - e₁` admits a strong `k`-edge-coloring with `k ≥ 2 * Δ² - 4 * Δ + 2`, then `G` admits a
strong `k`-edge-coloring.
-/
theorem parallel_edge_reduction_general
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {Δ k : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔ : G.MaxDegreeLe Δ)
    (hk : 2 * Δ * Δ - 4 * Δ + 2 ≤ k)
    {e₁ e₂ : E} (hpar : G.IsParallel e₁ e₂)
    (hcol : (G.deleteEdge e₁).HasStrongColoring k) :
    G.HasStrongColoring k := by
  obtain ⟨φ₀, hφ₀⟩ := hcol
  set u := (G.ends e₁).1
  set v := (G.ends e₁).2
  have huv : u ≠ v := G.loopless e₁
  have he2_ne : e₂ ≠ e₁ := hpar.1.symm
  have he2_inc_u : G.Incident u e₂ := by
    rcases hpar.2 with h | h
    · left; exact congrArg Prod.fst h
    · right; exact congrArg Prod.fst h
  have he2_inc_v : G.Incident v e₂ := by
    rcases hpar.2 with h | h
    · right; exact congrArg Prod.snd h
    · left; exact congrArg Prod.snd h
  -- Edges incident to u (resp. v) other than e₁, e₂
  let Nu : Finset E := (Finset.univ.filter (fun e => G.Incident u e)).erase e₁ |>.erase e₂
  let Nv : Finset E := (Finset.univ.filter (fun e => G.Incident v e)).erase e₁ |>.erase e₂
  have hNu_card : Nu.card ≤ Δ - 2 := by
    have hdeg := hΔ u
    have h1 : e₁ ∈ Finset.univ.filter (fun e => G.Incident u e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have h2 : e₂ ∈ (Finset.univ.filter (fun e => G.Incident u e)).erase e₁ :=
      Finset.mem_erase.mpr ⟨he2_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2_inc_u⟩⟩
    dsimp [Nu]
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
    unfold degree at hdeg
    omega
  have hNv_card : Nv.card ≤ Δ - 2 := by
    have hdeg := hΔ v
    have h1 : e₁ ∈ Finset.univ.filter (fun e => G.Incident v e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
    have h2 : e₂ ∈ (Finset.univ.filter (fun e => G.Incident v e)).erase e₁ :=
      Finset.mem_erase.mpr ⟨he2_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2_inc_v⟩⟩
    dsimp [Nv]
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
    unfold degree at hdeg
    omega
  -- Distance-2 edges from u (via Nu) and from v (via Nv)
  let D2u : Finset E := Nu.biUnion (fun g =>
    (Finset.univ.filter (fun f => G.Incident (G.otherEnd u g) f)).erase g)
  let D2v : Finset E := Nv.biUnion (fun g =>
    (Finset.univ.filter (fun f => G.Incident (G.otherEnd v g) f)).erase g)
  have hD2u_card : D2u.card ≤ (Δ - 2) * (Δ - 1) := by
    calc D2u.card
        ≤ ∑ g ∈ Nu, ((Finset.univ.filter (fun f => G.Incident (G.otherEnd u g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Nu, (Δ - 1) := by
          apply Finset.sum_le_sum
          intro g hg
          have hgu : G.Incident u g := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).2
          have hg_in : g ∈ Finset.univ.filter (fun f => G.Incident (G.otherEnd u g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgu⟩
          rw [Finset.card_erase_of_mem hg_in]
          have hd := hΔ (G.otherEnd u g)
          unfold degree at hd
          omega
      _ = Nu.card * (Δ - 1) := by simp
      _ ≤ (Δ - 2) * (Δ - 1) := Nat.mul_le_mul_right (Δ - 1) hNu_card
  have hD2v_card : D2v.card ≤ (Δ - 2) * (Δ - 1) := by
    calc D2v.card
        ≤ ∑ g ∈ Nv, ((Finset.univ.filter (fun f => G.Incident (G.otherEnd v g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Nv, (Δ - 1) := by
          apply Finset.sum_le_sum
          intro g hg
          have hgv : G.Incident v g := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).2
          have hg_in : g ∈ Finset.univ.filter (fun f => G.Incident (G.otherEnd v g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgv⟩
          rw [Finset.card_erase_of_mem hg_in]
          have hd := hΔ (G.otherEnd v g)
          unfold degree at hd
          omega
      _ = Nv.card * (Δ - 1) := by simp
      _ ≤ (Δ - 2) * (Δ - 1) := Nat.mul_le_mul_right (Δ - 1) hNv_card
  -- Every edge f ≠ e₁ conflicting with e₁ lies in {e₂} ∪ Nu ∪ Nv ∪ D2u ∪ D2v
  let Cover : Finset E := {e₂} ∪ Nu ∪ Nv ∪ D2u ∪ D2v
  have hCover_card : Cover.card ≤ 2 * Δ * Δ - 4 * Δ + 1 := by
    have h1 : Cover.card ≤ ({e₂} : Finset E).card + Nu.card + Nv.card + D2u.card + D2v.card := by
      calc Cover.card
          ≤ ({e₂} ∪ Nu ∪ Nv ∪ D2u).card + D2v.card := Finset.card_union_le _ _
        _ ≤ ({e₂} ∪ Nu ∪ Nv).card + D2u.card + D2v.card := by linarith [Finset.card_union_le ({e₂} ∪ Nu ∪ Nv) D2u]
        _ ≤ ({e₂} ∪ Nu).card + Nv.card + D2u.card + D2v.card := by linarith [Finset.card_union_le ({e₂} ∪ Nu) Nv]
        _ ≤ ({e₂} : Finset E).card + Nu.card + Nv.card + D2u.card + D2v.card := by
            linarith [Finset.card_union_le ({e₂} : Finset E) Nu]
    have hsing : ({e₂} : Finset E).card = 1 := Finset.card_singleton e₂
    have hbound : 1 + (Δ - 2) + (Δ - 2) + (Δ - 2) * (Δ - 1) + (Δ - 2) * (Δ - 1) =
        2 * Δ * Δ - 4 * Δ + 1 := by
      have hΔ1 : 1 ≤ Δ := by omega
      have hge : 4 * Δ ≤ 2 * Δ * Δ := by nlinarith
      zify [hΔ2, hΔ1, hge]
      ring
    omega
  -- Collect colors used on Cover \ {e₁}
  let usedColors : Finset (Fin k) :=
    (Finset.univ.filter (fun e : { e : E // e ≠ e₁ } => e.val ∈ Cover)).image φ₀
  have hused_lt : usedColors.card < k := by
    have hle1 : usedColors.card ≤ (Finset.univ.filter (fun e : { e : E // e ≠ e₁ } => e.val ∈ Cover)).card :=
      Finset.card_image_le
    have hle2 : (Finset.univ.filter (fun e : { e : E // e ≠ e₁ } => e.val ∈ Cover)).card ≤ Cover.card := by
      have hinj : Function.Injective (Subtype.val : { e : E // e ≠ e₁ } → E) := Subtype.val_injective
      rw [← Finset.card_image_of_injective _ hinj]
      apply Finset.card_le_card
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp he').2
    omega
  have hne_avail : (Finset.univ \ usedColors).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hcard : (Finset.univ \ usedColors).card = 0 := by simp [hemp]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨c₀, hc₀_mem⟩ := hne_avail
  have hc₀ : c₀ ∉ usedColors := (Finset.mem_sdiff.mp hc₀_mem).2
  -- Helper: any edge f ≠ e₁ conflicting with e₁ belongs to Cover
  have hconf_in_cover : ∀ f : E, f ≠ e₁ → G.Conflict e₁ f → f ∈ Cover := by
    intro f hfne ⟨x, y, hx, hy, hxy⟩
    have hx_uv : x = u ∨ x = v := hx
    by_cases hf2 : f = e₂
    · subst hf2; simp [Cover]
    rcases hxy with rfl | hadj
    · rcases hx_uv with rfl | rfl
      · have : f ∈ Nu := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩⟩
        simp [Cover, this]
      · have : f ∈ Nv := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩⟩
        simp [Cover, this]
    · obtain ⟨hxy_ne, g, hgx, hgy⟩ := (G.adj_iff_exists_incident_ne).mp hadj
      by_cases hg1 : g = e₁
      · subst hg1
        rcases hy with rfl | rfl <;> rcases hgy with h1 | h1
        · have : f ∈ Nu := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm⟩⟩⟩
          simp [Cover, this]
        · have : f ∈ Nv := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm⟩⟩⟩
          simp [Cover, this]
        · have : f ∈ Nu := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1.symm⟩⟩⟩
          simp [Cover, this]
        · have : f ∈ Nv := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1.symm⟩⟩⟩
          simp [Cover, this]
      by_cases hg2 : g = e₂
      · subst hg2
        have hy_uv : y = u ∨ y = v := by
          rcases hpar.2 with hp | hp <;> rcases hgy with h1 | h1
          · left; exact h1.trans (congrArg Prod.fst hp).symm
          · right; exact h1.trans (congrArg Prod.snd hp).symm
          · right; exact h1.trans (congrArg Prod.snd hp).symm
          · left; exact h1.trans (congrArg Prod.fst hp).symm
        rcases hy_uv with rfl | rfl
        · have : f ∈ Nu := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩⟩
          simp [Cover, this]
        · have : f ∈ Nv := Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩⟩
          simp [Cover, this]
      rcases hx_uv with rfl | rfl
      · have hgNu : g ∈ Nu :=
          Finset.mem_erase.mpr ⟨hg2, Finset.mem_erase.mpr ⟨hg1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩⟩⟩
        by_cases hfg : f = g
        · subst hfg; simp [Cover, hgNu]
        · have hy_eq : y = G.otherEnd u g := G.incident_otherEnd_of_ne hgx hgy hxy_ne.symm
          have hfD2u : f ∈ D2u := Finset.mem_biUnion.mpr ⟨g, hgNu,
            Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq ▸ hy⟩⟩⟩
          simp [Cover, hfD2u]
      · have hgNv : g ∈ Nv :=
          Finset.mem_erase.mpr ⟨hg2, Finset.mem_erase.mpr ⟨hg1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩⟩⟩
        by_cases hfg : f = g
        · subst hfg; simp [Cover, hgNv]
        · have hy_eq : y = G.otherEnd v g := G.incident_otherEnd_of_ne hgx hgy hxy_ne.symm
          have hfD2v : f ∈ D2v := Finset.mem_biUnion.mpr ⟨g, hgNv,
            Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq ▸ hy⟩⟩⟩
          simp [Cover, hfD2v]
  -- Define the extended coloring φ on G
  let φ : E → Fin k := fun e => if h : e = e₁ then c₀ else φ₀ ⟨e, h⟩
  refine ⟨φ, ?_⟩
  intro f₁ f₂ hne hconf
  by_cases h1 : f₁ = e₁ <;> by_cases h2 : f₂ = e₁
  · exact absurd (h1.trans h2.symm) hne
  · subst h1
    simp only [φ, ↓reduceDIte, h2]
    intro heq
    have hmem : f₂ ∈ Cover := hconf_in_cover f₂ h2 hconf
    exact hc₀ (heq ▸ Finset.mem_image.mpr ⟨⟨f₂, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
  · subst h2
    simp only [φ, ↓reduceDIte, h1]
    intro heq
    have hmem : f₁ ∈ Cover := hconf_in_cover f₁ h1 (G.conflict_symm hconf)
    exact hc₀ (heq.symm ▸ Finset.mem_image.mpr ⟨⟨f₁, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
  · simp only [φ, h1, h2, ↓reduceDIte]
    -- Show f₁ and f₂ still conflict in G.deleteEdge e₁ (replacing e₁ with e₂ if needed!)
    obtain ⟨x, y, hx, hy, hxy⟩ := hconf
    have hconf' : (G.deleteEdge e₁).Conflict ⟨f₁, h1⟩ ⟨f₂, h2⟩ := by
      refine ⟨x, y, hx, hy, ?_⟩
      rcases hxy with rfl | ⟨g, hg | hg⟩
      · exact Or.inl rfl
      · right
        by_cases hge1 : g = e₁
        · subst hge1
          rcases hpar.2 with hp | hp
          · exact ⟨⟨e₂, he2_ne⟩, Or.inl (hp.symm.trans hg)⟩
          · refine ⟨⟨e₂, he2_ne⟩, Or.inr ?_⟩
            have h1' : (G.ends e₂).2 = x := (congrArg Prod.fst hp).symm.trans (congrArg Prod.fst hg)
            have h2' : (G.ends e₂).1 = y := (congrArg Prod.snd hp).symm.trans (congrArg Prod.snd hg)
            exact Prod.ext h2' h1'
        · exact ⟨⟨g, hge1⟩, Or.inl hg⟩
      · right
        by_cases hge1 : g = e₁
        · subst hge1
          rcases hpar.2 with hp | hp
          · exact ⟨⟨e₂, he2_ne⟩, Or.inr (hp.symm.trans hg)⟩
          · refine ⟨⟨e₂, he2_ne⟩, Or.inl ?_⟩
            have h1' : (G.ends e₂).2 = y := (congrArg Prod.fst hp).symm.trans (congrArg Prod.fst hg)
            have h2' : (G.ends e₂).1 = x := (congrArg Prod.snd hp).symm.trans (congrArg Prod.snd hg)
            exact Prod.ext h2' h1'
        · exact ⟨⟨g, hge1⟩, Or.inr hg⟩
    exact hφ₀ ⟨f₁, h1⟩ ⟨f₂, h2⟩ (fun h => hne (congrArg Subtype.val h)) hconf'

/-- **18-Color Parallel-Edge Reduction (Δ ≤ 4, k ≥ 18):** -/
theorem parallel_edge_reduction_18
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4) (hk : 18 ≤ k)
    {e₁ e₂ : E} (hpar : G.IsParallel e₁ e₂)
    (hcol : (G.deleteEdge e₁).HasStrongColoring k) :
    G.HasStrongColoring k :=
  parallel_edge_reduction_general G (Δ := 4) (by omega) hΔ (by omega) hpar hcol

/-- **Minimal-Counterexample Simplicity Corollary (Δ ≤ 4, k ≥ 18):**
    Any minimal counterexample to `χ'_s(G) ≤ k` (`k ≥ 18`) among finite loopless multigraphs
    with `Δ(G) ≤ 4` is simple (contains no parallel edges). -/
theorem minimal_counterexample_simple_18
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4) (hk : 18 ≤ k)
    (hcounter : ¬ G.HasStrongColoring k)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring k) :
    G.IsSimple := by
  intro e₁ e₂ hpar
  have hcol : (G.deleteEdge e₁).HasStrongColoring k :=
    hmin _ _ (G.deleteEdge e₁) (G.deleteEdge_maxDegreeLe e₁ hΔ) (G.deleteEdge_size_lt e₁)
  exact hcounter (parallel_edge_reduction_18 G hΔ hk hpar hcol)

/-! ### Part 3: Degree-3 Spacing Reduction at k = 20 (Δ ≤ 4) -/

/-- Helper: in a finite loopless multigraph `G` with `Δ(G) ≤ 4`, deleting vertex `v₀` leaves
    an edge `e₀` incident to `v₀` (with other endpoint `u`) conflicting with at most
    `(G.degree u - 1) + ∑_{w ∈ N_{G-v₀}(u)} (G.degree w - 1) + ∑_{u' ≠ u, u' ∈ N(v₀)} (G.degree u' - 1)`
    edges in `G - v₀` — and we bound this directly via the union of incident edge sets. -/
private lemma deg_v0_conflict_cover
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (v₀ : V) {e₀ : E}
    (hv₀ : G.Incident v₀ e₀) :
    let u := G.otherEnd v₀ e₀
    let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
    let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₀
    let Eother := (Ev0.erase e₀).biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
    let Edist2 := Eu.biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
    ∀ f : E, ¬ G.Incident v₀ f → G.Conflict e₀ f → f ∈ Eu ∪ Eother ∪ Edist2 := by
  intro u Ev0 Eu Eother Edist2 f hfv0 ⟨x, y, hx, hy, hxy⟩
  have hx_v0u : x = v₀ ∨ x = u := by
    by_cases hxv0 : x = v₀
    · exact Or.inl hxv0
    · exact Or.inr (G.incident_otherEnd_of_ne hv₀ hx hxv0)
  have hf_ne_e0 : f ≠ e₀ := fun h => hfv0 (h ▸ hv₀)
  rcases hxy with rfl | hadj
  · rcases hx_v0u with rfl | rfl
    · exact absurd hy hfv0
    · have : f ∈ Eu := Finset.mem_erase.mpr ⟨hf_ne_e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      simp [this]
  · obtain ⟨hxy_ne, g, hgx, hgy⟩ := (G.adj_iff_exists_incident_ne).mp hadj
    rcases hx_v0u with hx_eq | hx_eq
    · rw [hx_eq] at hgx hxy_ne
      by_cases hge0 : g = e₀
      · rw [hge0] at hgy
        have hyu : y = u := G.incident_otherEnd_of_ne hv₀ hgy hxy_ne.symm
        have : f ∈ Eu := Finset.mem_erase.mpr ⟨hf_ne_e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu ▸ hy⟩⟩
        simp [this]
      · have hgEv0 : g ∈ Ev0.erase e₀ :=
          Finset.mem_erase.mpr ⟨hge0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩⟩
        have hfg : f ≠ g := fun h => hfv0 (h ▸ hgx)
        have hy_eq : y = G.otherEnd v₀ g := G.incident_otherEnd_of_ne hgx hgy hxy_ne.symm
        have : f ∈ Eother := Finset.mem_biUnion.mpr ⟨g, hgEv0,
          Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq ▸ hy⟩⟩⟩
        simp [this]
    · rw [hx_eq] at hgx hxy_ne
      by_cases hge0 : g = e₀
      · rw [hge0] at hgy
        have hyv0 : y = v₀ := by
          have hu_inc : G.Incident u e₀ := G.otherEnd_incident hv₀
          have huv_ne : u ≠ v₀ := G.otherEnd_ne hv₀
          rcases hgy with h1 | h1
          · rcases hv₀ with h2 | h2
            · exact h1.trans h2.symm
            · exfalso
              have hu1 : (G.ends e₀).1 = u := by
                rcases hu_inc with ha | ha
                · exact ha.symm
                · exact absurd (ha.trans h2.symm) huv_ne
              exact hxy_ne (hu1.symm.trans h1.symm)
          · rcases hv₀ with h2 | h2
            · exfalso
              have hu2 : (G.ends e₀).2 = u := by
                rcases hu_inc with ha | ha
                · exact absurd (ha.trans h2.symm) huv_ne
                · exact ha.symm
              exact hxy_ne (hu2.symm.trans h1.symm)
            · exact h1.trans h2.symm
        exact absurd (hyv0 ▸ hy) hfv0
      · have hgEu : g ∈ Eu :=
          Finset.mem_erase.mpr ⟨hge0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩⟩
        by_cases hfg : f = g
        · subst hfg; simp [hgEu]
        · have hy_eq : y = G.otherEnd u g := G.incident_otherEnd_of_ne hgx hgy hxy_ne.symm
          have : f ∈ Edist2 := Finset.mem_biUnion.mpr ⟨g, hgEu,
            Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq ▸ hy⟩⟩⟩
          simp [this]

/-- Count bound on the conflict cover of an edge `e₀` incident to `v₀` in `G - v₀` when `Δ ≤ 4`. -/
private lemma deg_v0_conflict_card_le
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4) (v₀ : V) {e₀ : E}
    (hv₀ : G.Incident v₀ e₀) :
    let u := G.otherEnd v₀ e₀
    let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
    let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₀
    let Eother := (Ev0.erase e₀).biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
    let Edist2 := Eu.biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
    (Eu ∪ Eother ∪ Edist2).card ≤ 3 * (G.degree v₀ - 1) + 4 * (G.degree u - 1) := by
  intro u Ev0 Eu Eother Edist2
  have he0_Eu_mem : e₀ ∈ Finset.univ.filter (fun e : E => G.Incident u e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hv₀⟩
  have hEu_card : Eu.card = G.degree u - 1 := by
    dsimp [Eu, degree]; rw [Finset.card_erase_of_mem he0_Eu_mem]
  have he0_Ev0_mem : e₀ ∈ Ev0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
  have hEv0_card : (Ev0.erase e₀).card = G.degree v₀ - 1 := by
    dsimp [Ev0, degree]; rw [Finset.card_erase_of_mem he0_Ev0_mem]
  have hEother_card : Eother.card ≤ 3 * (G.degree v₀ - 1) := by
    calc Eother.card
        ≤ ∑ g ∈ Ev0.erase e₀, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Ev0.erase e₀, 3 := by
          apply Finset.sum_le_sum
          intro g hg
          have hgv0 : G.Incident v₀ g := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hg_in : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgv0⟩
          rw [Finset.card_erase_of_mem hg_in]
          have hd := hΔ (G.otherEnd v₀ g)
          unfold degree at hd; omega
      _ = (Ev0.erase e₀).card * 3 := by simp
      _ = 3 * (G.degree v₀ - 1) := by rw [hEv0_card]; ring
  have hEdist2_card : Edist2.card ≤ 3 * (G.degree u - 1) := by
    calc Edist2.card
        ≤ ∑ g ∈ Eu, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Eu, 3 := by
          apply Finset.sum_le_sum
          intro g hg
          have hgu : G.Incident u g := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hg_in : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgu⟩
          rw [Finset.card_erase_of_mem hg_in]
          have hd := hΔ (G.otherEnd u g)
          unfold degree at hd; omega
      _ = Eu.card * 3 := by simp
      _ = 3 * (G.degree u - 1) := by rw [hEu_card]; ring
  have h1 : (Eu ∪ Eother ∪ Edist2).card ≤ Eu.card + Eother.card + Edist2.card := by
    calc (Eu ∪ Eother ∪ Edist2).card
        ≤ (Eu ∪ Eother).card + Edist2.card := Finset.card_union_le _ _
      _ ≤ Eu.card + Eother.card + Edist2.card := by linarith [Finset.card_union_le Eu Eother]
  omega

/--
**Minimum Degree ≥ 3 Reduction (`k ≥ 17`, in particular `k = 20`, for `Δ ≤ 4`):**
If `G` has `Δ(G) ≤ 4`, `v₀` has degree `≤ 2`, and `G - v₀` admits a strong `k`-edge-coloring
with `k ≥ 17`, then `G` admits a strong `k`-edge-coloring.
-/
theorem deg_le_two_reduction
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4) (hk : 17 ≤ k)
    (v₀ : V) (hdeg : G.degree v₀ ≤ 2)
    (hcol : (G.deleteVertex v₀).HasStrongColoring k) :
    G.HasStrongColoring k := by
  obtain ⟨φ₀, hφ₀⟩ := hcol
  -- Helper: available colors for an edge `e₀` incident to `v₀` have size ≥ k - 15 ≥ 2!
  have havail : ∀ (e₀ : E) (hv₀ : G.Incident v₀ e₀),
      ∃ avail : Finset (Fin k),
        2 ≤ avail.card ∧
        ∀ c ∈ avail, ∀ f : { e : E // ¬ G.Incident v₀ e }, G.Conflict e₀ f.val → φ₀ f ≠ c := by
    intro e₀ hv₀
    let u := G.otherEnd v₀ e₀
    let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
    let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₀
    let Eother := (Ev0.erase e₀).biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
    let Edist2 := Eu.biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
    let Cover := Eu ∪ Eother ∪ Edist2
    have hcov_le : Cover.card ≤ 15 := by
      have h1 : Cover.card ≤ 3 * (G.degree v₀ - 1) + 4 * (G.degree u - 1) :=
        deg_v0_conflict_card_le G hΔ v₀ hv₀
      have hdu := hΔ u
      omega
    let used : Finset (Fin k) :=
      (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => f.val ∈ Cover)).image φ₀
    have hused_le : used.card ≤ 15 := by
      have h1 : used.card ≤ (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => f.val ∈ Cover)).card :=
        Finset.card_image_le
      have h2 : (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => f.val ∈ Cover)).card ≤ Cover.card := by
        have hinj : Function.Injective (Subtype.val : { e : E // ¬ G.Incident v₀ e } → E) := Subtype.val_injective
        rw [← Finset.card_image_of_injective _ hinj]
        apply Finset.card_le_card
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he').2
      omega
    refine ⟨Finset.univ \ used, ?_, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    · intro c hc f hconf heq
      have hnot : c ∉ used := (Finset.mem_sdiff.mp hc).2
      have hf_cov : f.val ∈ Cover := deg_v0_conflict_cover G v₀ hv₀ f.val f.property hconf
      exact hnot (heq ▸ Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_cov⟩, rfl⟩)
  -- Enumerate edges incident to v₀ (0, 1, or 2 edges)
  let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
  have hEv0_le : Ev0.card ≤ 2 := hdeg
  by_cases h0 : Ev0.card = 0
  · -- Degree 0: no edges incident to v₀!
    have hno : ∀ e : E, ¬ G.Incident v₀ e := by
      intro e hinc
      have : e ∈ Ev0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
      rw [Finset.card_eq_zero.mp h0] at this; exact absurd this (Finset.notMem_empty _)
    refine ⟨fun e => φ₀ ⟨e, hno e⟩, ?_⟩
    intro f₁ f₂ hne hconf
    exact hφ₀ ⟨f₁, hno f₁⟩ ⟨f₂, hno f₂⟩ (fun h => hne (congrArg Subtype.val h))
      (G.conflict_deleteVertex v₀ hconf)
  by_cases h1 : Ev0.card = 1
  · obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp h1
    have he₁_inc : G.Incident v₀ e₁ := (Finset.mem_filter.mp (he₁_eq ▸ Finset.mem_singleton_self e₁)).2
    obtain ⟨av₁, hav₁_card, hav₁⟩ := havail e₁ he₁_inc
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < av₁.card)
    refine ⟨fun e => if h : G.Incident v₀ e then c₁ else φ₀ ⟨e, h⟩, ?_⟩
    intro f₁ f₂ hne hconf
    by_cases hf1 : G.Incident v₀ f₁ <;> by_cases hf2 : G.Incident v₀ f₂
    · have h1m : f₁ = e₁ := Finset.mem_singleton.mp (he₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩)
      have h2m : f₂ = e₁ := Finset.mem_singleton.mp (he₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩)
      exact absurd (h1m.trans h2m.symm) hne
    · have h1m : f₁ = e₁ := Finset.mem_singleton.mp (he₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩)
      subst h1m; simp only [hf1, hf2, ↓reduceDIte]
      exact (hav₁ c₁ hc₁ ⟨f₂, hf2⟩ hconf).symm
    · have h2m : f₂ = e₁ := Finset.mem_singleton.mp (he₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩)
      subst h2m; simp only [hf1, hf2, ↓reduceDIte]
      exact hav₁ c₁ hc₁ ⟨f₁, hf1⟩ (G.conflict_symm hconf)
    · simp only [hf1, hf2, ↓reduceDIte]
      exact hφ₀ ⟨f₁, hf1⟩ ⟨f₂, hf2⟩ (fun h => hne (congrArg Subtype.val h))
        (G.conflict_deleteVertex v₀ hconf)
  · have h2 : Ev0.card = 2 := by omega
    obtain ⟨e₁, e₂, he12, hEq⟩ := Finset.card_eq_two.mp h2
    have he₁_inc : G.Incident v₀ e₁ := (Finset.mem_filter.mp (hEq ▸ Finset.mem_insert_self e₁ {e₂})).2
    have he₂_inc : G.Incident v₀ e₂ := (Finset.mem_filter.mp (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))).2
    obtain ⟨av₁, hav₁_card, hav₁⟩ := havail e₁ he₁_inc
    obtain ⟨av₂, hav₂_card, hav₂⟩ := havail e₂ he₂_inc
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < av₁.card)
    have hav₂_rem : 1 ≤ (av₂.erase c₁).card := by
      have := Finset.card_erase_le (s := av₂) (a := c₁)
      by_cases hmem : c₁ ∈ av₂
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨c₂, hc₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (av₂.erase c₁).card)
    have hc₂_ne : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_er).1
    have hc₂ : c₂ ∈ av₂ := (Finset.mem_erase.mp hc₂_er).2
    let φ : E → Fin k := fun e =>
      if h : G.Incident v₀ e then (if e = e₁ then c₁ else c₂) else φ₀ ⟨e, h⟩
    have hmem_Ev0 : ∀ f : E, G.Incident v₀ f → f = e₁ ∨ f = e₂ := by
      intro f hf
      have hm : f ∈ Ev0 := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩
      rw [hEq] at hm
      simpa using hm
    refine ⟨φ, ?_⟩
    intro f₁ f₂ hne hconf
    by_cases hf1 : G.Incident v₀ f₁ <;> by_cases hf2 : G.Incident v₀ f₂
    · have hf1_in := hmem_Ev0 f₁ hf1
      have hf2_in := hmem_Ev0 f₂ hf2
      simp only [φ, hf1, hf2, ↓reduceDIte]
      rcases hf1_in with rfl | rfl <;> rcases hf2_in with rfl | rfl
      · exact absurd rfl hne
      · simp [he12.symm, hc₂_ne.symm]
      · simp [he12.symm, hc₂_ne]
      · exact absurd rfl hne
    · have hf1_in := hmem_Ev0 f₁ hf1
      simp only [φ, hf1, hf2, ↓reduceDIte]
      rcases hf1_in with rfl | rfl
      · simp only [↓reduceIte]; exact (hav₁ c₁ hc₁ ⟨f₂, hf2⟩ hconf).symm
      · simp only [he12.symm, ↓reduceIte]; exact (hav₂ c₂ hc₂ ⟨f₂, hf2⟩ hconf).symm
    · have hf2_in := hmem_Ev0 f₂ hf2
      simp only [φ, hf1, hf2, ↓reduceDIte]
      rcases hf2_in with rfl | rfl
      · simp only [↓reduceIte]; exact hav₁ c₁ hc₁ ⟨f₁, hf1⟩ (G.conflict_symm hconf)
      · simp only [he12.symm, ↓reduceIte]; exact hav₂ c₂ hc₂ ⟨f₁, hf1⟩ (G.conflict_symm hconf)
    · simp only [φ, hf1, hf2, ↓reduceDIte]
      exact hφ₀ ⟨f₁, hf1⟩ ⟨f₂, hf2⟩ (fun h => hne (congrArg Subtype.val h))
        (G.conflict_deleteVertex v₀ hconf)

/--
**Degree-3 Spacing Reduction at `k = 20` (for `Δ ≤ 4`):**
Let `G` be a finite loopless multigraph with `Δ(G) ≤ 4` and a degree-3 vertex `v₀` such that
`G - v₀` admits a strong `20`-edge-coloring. If AT LEAST ONE edge `e*` incident to `v₀`
conflicts with at most `17` edges in `G - v₀`, then `G` admits a strong `20`-edge-coloring.
(In particular, this holds immediately whenever another vertex of degree `≤ 3` lies at distance
`≤ 2` from `v₀`, or `v₀` lies in a `3`-cycle or `4`-cycle — proved below!)
-/
theorem deg_three_extension_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E)
    (hΔ : G.MaxDegreeLe 4)
    (v₀ : V) (hdeg : G.degree v₀ = 3)
    (hcol : (G.deleteVertex v₀).HasStrongColoring 20)
    (e_star : E) (he_star : G.Incident v₀ e_star)
    (h_small : (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => G.Conflict e_star f.val)).card ≤ 17) :
    G.HasStrongColoring 20 := by
  obtain ⟨φ₀, hφ₀⟩ := hcol
  -- Helper: any edge `e₀` incident to `v₀` has ≥ 2 available colors in `Fin 20`
  have havail2 : ∀ (e₀ : E) (hv₀ : G.Incident v₀ e₀),
      ∃ avail : Finset (Fin 20),
        2 ≤ avail.card ∧
        ∀ c ∈ avail, ∀ f : { e : E // ¬ G.Incident v₀ e }, G.Conflict e₀ f.val → φ₀ f ≠ c := by
    intro e₀ hv₀
    let u := G.otherEnd v₀ e₀
    let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
    let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₀
    let Eother := (Ev0.erase e₀).biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
    let Edist2 := Eu.biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
    let Cover := Eu ∪ Eother ∪ Edist2
    have hcov_le : Cover.card ≤ 18 := by
      have h1 : Cover.card ≤ 3 * (G.degree v₀ - 1) + 4 * (G.degree u - 1) :=
        deg_v0_conflict_card_le G hΔ v₀ hv₀
      have hdu := hΔ u
      omega
    let used : Finset (Fin 20) :=
      (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => f.val ∈ Cover)).image φ₀
    have hused_le : used.card ≤ 18 := by
      have h1 : used.card ≤ (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => f.val ∈ Cover)).card :=
        Finset.card_image_le
      have h2 : (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => f.val ∈ Cover)).card ≤ Cover.card := by
        have hinj : Function.Injective (Subtype.val : { e : E // ¬ G.Incident v₀ e } → E) := Subtype.val_injective
        rw [← Finset.card_image_of_injective _ hinj]
        apply Finset.card_le_card
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he').2
      omega
    refine ⟨Finset.univ \ used, ?_, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    · intro c hc f hconf heq
      have hnot : c ∉ used := (Finset.mem_sdiff.mp hc).2
      have hf_cov : f.val ∈ Cover := deg_v0_conflict_cover G v₀ hv₀ f.val f.property hconf
      exact hnot (heq ▸ Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_cov⟩, rfl⟩)
  -- For `e_star`, available colors have size ≥ 3!
  let used_star : Finset (Fin 20) :=
    (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => G.Conflict e_star f.val)).image φ₀
  let av_star : Finset (Fin 20) := Finset.univ \ used_star
  have hav_star_card : 3 ≤ av_star.card := by
    have h1 : used_star.card ≤ 17 := le_trans Finset.card_image_le h_small
    dsimp [av_star]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hav_star : ∀ c ∈ av_star, ∀ f : { e : E // ¬ G.Incident v₀ e }, G.Conflict e_star f.val → φ₀ f ≠ c := by
    intro c hc f hconf heq
    exact (Finset.mem_sdiff.mp hc).2
      (heq ▸ Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconf⟩, rfl⟩)
  -- The remaining 2 edges incident to v₀:
  let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
  have he_star_mem : e_star ∈ Ev0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_star⟩
  have hEv0_eq : Ev0.card = 3 := hdeg
  have hrem2 : (Ev0.erase e_star).card = 2 := by
    rw [Finset.card_erase_of_mem he_star_mem, hEv0_eq]
  obtain ⟨e₂, e₃, he23, hEq⟩ := Finset.card_eq_two.mp hrem2
  have he₂_er : e₂ ∈ Ev0.erase e_star := hEq ▸ Finset.mem_insert_self e₂ {e₃}
  have he₃_er : e₃ ∈ Ev0.erase e_star := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₃)
  have he₂_ne : e₂ ≠ e_star := (Finset.mem_erase.mp he₂_er).1
  have he₃_ne : e₃ ≠ e_star := (Finset.mem_erase.mp he₃_er).1
  have he₂_inc : G.Incident v₀ e₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp he₂_er).2).2
  have he₃_inc : G.Incident v₀ e₃ := (Finset.mem_filter.mp (Finset.mem_erase.mp he₃_er).2).2
  obtain ⟨av₂, hav₂_card, hav₂⟩ := havail2 e₂ he₂_inc
  obtain ⟨av₃, hav₃_card, hav₃⟩ := havail2 e₃ he₃_inc
  -- Greedy choice: c₃ ∈ av₃, c₂ ∈ av₂ \ {c₃}, c₁ ∈ av_star \ {c₂, c₃}!
  obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp (by omega : 0 < av₃.card)
  have hav₂_rem : 1 ≤ (av₂.erase c₃).card := by
    by_cases hmem : c₃ ∈ av₂
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨c₂, hc₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (av₂.erase c₃).card)
  have hc₂_ne₃ : c₂ ≠ c₃ := (Finset.mem_erase.mp hc₂_er).1
  have hc₂ : c₂ ∈ av₂ := (Finset.mem_erase.mp hc₂_er).2
  have hav1_rem : 1 ≤ ((av_star.erase c₂).erase c₃).card := by
    have h1 : (av_star.erase c₂).card ≥ 2 := by
      by_cases hm : c₂ ∈ av_star
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    by_cases hm2 : c₃ ∈ av_star.erase c₂
    · rw [Finset.card_erase_of_mem hm2]; omega
    · rw [Finset.erase_eq_of_notMem hm2]; omega
  obtain ⟨c₁, hc₁_er⟩ := Finset.card_pos.mp (by omega : 0 < ((av_star.erase c₂).erase c₃).card)
  have hc₁_ne₃ : c₁ ≠ c₃ := (Finset.mem_erase.mp hc₁_er).1
  have hc₁_er2 : c₁ ∈ av_star.erase c₂ := (Finset.mem_erase.mp hc₁_er).2
  have hc₁_ne₂ : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₁_er2).1
  have hc₁ : c₁ ∈ av_star := (Finset.mem_erase.mp hc₁_er2).2
  -- Assemble the strong 20-coloring of G!
  let φ : E → Fin 20 := fun e =>
    if h : G.Incident v₀ e then
      if e = e_star then c₁ else if e = e₂ then c₂ else c₃
    else φ₀ ⟨e, h⟩
  have hmem_Ev0 : ∀ f : E, G.Incident v₀ f → f = e_star ∨ f = e₂ ∨ f = e₃ := by
    intro f hf
    by_cases hfe : f = e_star
    · exact Or.inl hfe
    · right
      have h1 : f ∈ Ev0.erase e_star :=
        Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
      rw [hEq] at h1
      simpa using h1
  refine ⟨φ, ?_⟩
  intro f₁ f₂ hne hconf
  by_cases hf1 : G.Incident v₀ f₁ <;> by_cases hf2 : G.Incident v₀ f₂
  · simp only [φ, hf1, hf2, ↓reduceDIte]
    rcases hmem_Ev0 f₁ hf1 with rfl | rfl | rfl <;> rcases hmem_Ev0 f₂ hf2 with rfl | rfl | rfl
    · exact absurd rfl hne
    · simp [he₂_ne, hc₁_ne₂]
    · simp [he₃_ne, he23.symm, hc₁_ne₃]
    · simp [he₂_ne, hc₁_ne₂.symm]
    · exact absurd rfl hne
    · simp [he₂_ne, he₃_ne, he23.symm, hc₂_ne₃]
    · simp [he₃_ne, he23.symm, hc₁_ne₃.symm]
    · simp [he₂_ne, he₃_ne, he23.symm, hc₂_ne₃.symm]
    · exact absurd rfl hne
  · simp only [φ, hf1, hf2, ↓reduceDIte]
    rcases hmem_Ev0 f₁ hf1 with rfl | rfl | rfl
    · simp only [↓reduceIte]; exact (hav_star c₁ hc₁ ⟨f₂, hf2⟩ hconf).symm
    · simp only [he₂_ne, ↓reduceIte]; exact (hav₂ c₂ hc₂ ⟨f₂, hf2⟩ hconf).symm
    · simp only [he₃_ne, he23.symm, ↓reduceIte]; exact (hav₃ c₃ hc₃ ⟨f₂, hf2⟩ hconf).symm
  · simp only [φ, hf1, hf2, ↓reduceDIte]
    rcases hmem_Ev0 f₂ hf2 with rfl | rfl | rfl
    · simp only [↓reduceIte]; exact hav_star c₁ hc₁ ⟨f₁, hf1⟩ (G.conflict_symm hconf)
    · simp only [he₂_ne, ↓reduceIte]; exact hav₂ c₂ hc₂ ⟨f₁, hf1⟩ (G.conflict_symm hconf)
    · simp only [he₃_ne, he23.symm, ↓reduceIte]; exact hav₃ c₃ hc₃ ⟨f₁, hf1⟩ (G.conflict_symm hconf)
  · simp only [φ, hf1, hf2, ↓reduceDIte]
    exact hφ₀ ⟨f₁, hf1⟩ ⟨f₂, hf2⟩ (fun h => hne (congrArg Subtype.val h))
      (G.conflict_deleteVertex v₀ hconf)

/-- Helper: bridge from `Cover.card ≤ 17` to the `≤ 17` conflicting-edges hypothesis in `deg_three_extension_20`. -/
private lemma conflict_filter_card_le_cover
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (v₀ : V) {e₀ : E} (hv₀ : G.Incident v₀ e₀) :
    let u := G.otherEnd v₀ e₀
    let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
    let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₀
    let Eother := (Ev0.erase e₀).biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
    let Edist2 := Eu.biUnion (fun g =>
      (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
    (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => G.Conflict e₀ f.val)).card ≤
      (Eu ∪ Eother ∪ Edist2).card := by
  intro u Ev0 Eu Eother Edist2
  have hinj : Function.Injective (Subtype.val : { e : E // ¬ G.Incident v₀ e } → E) := Subtype.val_injective
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  exact deg_v0_conflict_cover G v₀ hv₀ f.val f.property (Finset.mem_filter.mp hf).2

/-- **Degree-3 Spacing (Case 1 — Adjacent vertex of degree ≤ 3):** -/
theorem deg_three_adj_deg_le_three_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (v₀ : V) (hdeg : G.degree v₀ = 3)
    (hcol : (G.deleteVertex v₀).HasStrongColoring 20)
    (e₀ : E) (hv₀ : G.Incident v₀ e₀) (hdu : G.degree (G.otherEnd v₀ e₀) ≤ 3) :
    G.HasStrongColoring 20 := by
  refine deg_three_extension_20 G hΔ v₀ hdeg hcol e₀ hv₀ ?_
  have h1 := conflict_filter_card_le_cover G v₀ hv₀
  have h2 := deg_v0_conflict_card_le G hΔ v₀ hv₀
  omega

/-- **Degree-3 Spacing (Case 2 — Distance-2 vertex of degree ≤ 3):** -/
theorem deg_three_dist2_deg_le_three_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (v₀ : V) (hdeg : G.degree v₀ = 3)
    (hcol : (G.deleteVertex v₀).HasStrongColoring 20)
    (e₀ g₀ : E) (hv₀ : G.Incident v₀ e₀) (hg₀_ne : g₀ ≠ e₀)
    (hg₀_u : G.Incident (G.otherEnd v₀ e₀) g₀)
    (hdw : G.degree (G.otherEnd (G.otherEnd v₀ e₀) g₀) ≤ 3) :
    G.HasStrongColoring 20 := by
  refine deg_three_extension_20 G hΔ v₀ hdeg hcol e₀ hv₀ ?_
  refine le_trans (conflict_filter_card_le_cover G v₀ hv₀) ?_
  set u := G.otherEnd v₀ e₀
  let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
  let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₀
  let Eother := (Ev0.erase e₀).biUnion (fun g =>
    (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
  let Edist2 := Eu.biUnion (fun g =>
    (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
  have he0_Eu_mem : e₀ ∈ Finset.univ.filter (fun e : E => G.Incident u e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hv₀⟩
  have hEu_card : Eu.card = G.degree u - 1 := by
    dsimp [Eu, degree]; rw [Finset.card_erase_of_mem he0_Eu_mem]
  have hEu_le : Eu.card ≤ 3 := by have := hΔ u; omega
  have he0_Ev0_mem : e₀ ∈ Ev0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
  have hEv0_eq : Ev0.card = 3 := hdeg
  have hEv0_card : (Ev0.erase e₀).card = 2 := by
    rw [Finset.card_erase_of_mem he0_Ev0_mem, hEv0_eq]
  have hEother_card : Eother.card ≤ 6 := by
    calc Eother.card
        ≤ ∑ g ∈ Ev0.erase e₀, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Ev0.erase e₀, 3 := by
          apply Finset.sum_le_sum; intro g hg
          have hgv0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hgin : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgv0⟩
          rw [Finset.card_erase_of_mem hgin]; have := hΔ (G.otherEnd v₀ g); unfold degree at this; omega
      _ = 6 := by simp [hEv0_card]
  have hg₀_Eu : g₀ ∈ Eu := Finset.mem_erase.mpr ⟨hg₀_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀_u⟩⟩
  have hEdist2_card : Edist2.card ≤ 8 := by
    calc Edist2.card
        ≤ ∑ g ∈ Eu, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ = ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g₀) f)).erase g₀).card +
          ∑ g ∈ Eu.erase g₀, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g).card := by
          rw [← Finset.add_sum_erase _ _ hg₀_Eu]
      _ ≤ 2 + ∑ _g ∈ Eu.erase g₀, 3 := by
          apply Nat.add_le_add
          · have hgin : g₀ ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g₀) f) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hg₀_u⟩
            rw [Finset.card_erase_of_mem hgin]; unfold degree at hdw; omega
          · apply Finset.sum_le_sum; intro g hg
            have hgu := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).2
            have hgin : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgu⟩
            rw [Finset.card_erase_of_mem hgin]; have := hΔ (G.otherEnd u g); unfold degree at this; omega
      _ = 2 + (Eu.erase g₀).card * 3 := by simp
      _ ≤ 8 := by rw [Finset.card_erase_of_mem hg₀_Eu]; omega
  change (Eu ∪ Eother ∪ Edist2).card ≤ 17
  have h1 : (Eu ∪ Eother ∪ Edist2).card ≤ Eu.card + Eother.card + Edist2.card := by
    calc (Eu ∪ Eother ∪ Edist2).card
        ≤ (Eu ∪ Eother).card + Edist2.card := Finset.card_union_le _ _
      _ ≤ Eu.card + Eother.card + Edist2.card := by linarith [Finset.card_union_le Eu Eother]
  omega

/-- **Degree-3 Spacing (Case 3 — `v₀` lies in a 3-cycle `v₀ - u₁ - u₂ - v₀`):** -/
theorem deg_three_in_triangle_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (v₀ : V) (hdeg : G.degree v₀ = 3)
    (hcol : (G.deleteVertex v₀).HasStrongColoring 20)
    (e₁ e₂ h : E) (he₁ : G.Incident v₀ e₁) (he₂ : G.Incident v₀ e₂) (he12 : e₁ ≠ e₂)
    (hh_u1 : G.Incident (G.otherEnd v₀ e₁) h) (hh_u2 : G.Incident (G.otherEnd v₀ e₂) h)
    (hh_ne1 : h ≠ e₁) (hh_ne2 : h ≠ e₂) :
    G.HasStrongColoring 20 := by
  refine deg_three_extension_20 G hΔ v₀ hdeg hcol e₁ he₁ ?_
  refine le_trans (conflict_filter_card_le_cover G v₀ he₁) ?_
  set u := G.otherEnd v₀ e₁
  let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
  let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₁
  let Eother := (Ev0.erase e₁).biUnion (fun g =>
    (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
  let Edist2 := Eu.biUnion (fun g =>
    (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
  -- Key overlap: `h ∈ Eu ∩ Eother`!
  have hh_Eu : h ∈ Eu := Finset.mem_erase.mpr ⟨hh_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_u1⟩⟩
  have hh_Eother : h ∈ Eother := Finset.mem_biUnion.mpr ⟨e₂,
    Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂⟩⟩,
    Finset.mem_erase.mpr ⟨hh_ne2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_u2⟩⟩⟩
  have hinter : 1 ≤ (Eu ∩ Eother).card := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hh_Eu, hh_Eother⟩⟩
  have he1_Eu : e₁ ∈ Finset.univ.filter (fun e : E => G.Incident u e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident he₁⟩
  have hEu_le : Eu.card ≤ 3 := by
    dsimp [Eu]; rw [Finset.card_erase_of_mem he1_Eu]; have := hΔ u; unfold degree at this; omega
  have he1_Ev0 : e₁ ∈ Ev0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩
  have hEv0_eq : Ev0.card = 3 := hdeg
  have hEv0_card : (Ev0.erase e₁).card = 2 := by
    rw [Finset.card_erase_of_mem he1_Ev0, hEv0_eq]
  have hEother_le : Eother.card ≤ 6 := by
    calc Eother.card
        ≤ ∑ g ∈ Ev0.erase e₁, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Ev0.erase e₁, 3 := by
          apply Finset.sum_le_sum; intro g hg
          have hgv0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hgin : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgv0⟩
          rw [Finset.card_erase_of_mem hgin]; have := hΔ (G.otherEnd v₀ g); unfold degree at this; omega
      _ = 6 := by simp [hEv0_card]
  have hEdist2_le : Edist2.card ≤ 9 := by
    calc Edist2.card
        ≤ ∑ g ∈ Eu, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Eu, 3 := by
          apply Finset.sum_le_sum; intro g hg
          have hgu := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hgin : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgu⟩
          rw [Finset.card_erase_of_mem hgin]; have := hΔ (G.otherEnd u g); unfold degree at this; omega
      _ = Eu.card * 3 := by simp
      _ ≤ 9 := by omega
  change (Eu ∪ Eother ∪ Edist2).card ≤ 17
  have hunion1 : (Eu ∪ Eother).card + (Eu ∩ Eother).card = Eu.card + Eother.card :=
    Finset.card_union_add_card_inter Eu Eother
  have hunion2 : (Eu ∪ Eother ∪ Edist2).card ≤ (Eu ∪ Eother).card + Edist2.card :=
    Finset.card_union_le _ _
  omega

/-- **Degree-3 Spacing (Case 4 — `v₀` lies in a 4-cycle `v₀ - u₁ - w - u₂ - v₀`):** -/
theorem deg_three_in_four_cycle_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (v₀ : V) (hdeg : G.degree v₀ = 3)
    (hcol : (G.deleteVertex v₀).HasStrongColoring 20)
    (e₁ e₂ g₁ g₂ : E) (he₁ : G.Incident v₀ e₁) (he₂ : G.Incident v₀ e₂) (he12 : e₁ ≠ e₂)
    (hg₁_ne : g₁ ≠ e₁) (hg₁_u1 : G.Incident (G.otherEnd v₀ e₁) g₁)
    (hg₂_ne1 : g₂ ≠ g₁) (hg₂_ne2 : g₂ ≠ e₂)
    (hg₂_w : G.Incident (G.otherEnd (G.otherEnd v₀ e₁) g₁) g₂)
    (hg₂_u2 : G.Incident (G.otherEnd v₀ e₂) g₂) :
    G.HasStrongColoring 20 := by
  refine deg_three_extension_20 G hΔ v₀ hdeg hcol e₁ he₁ ?_
  refine le_trans (conflict_filter_card_le_cover G v₀ he₁) ?_
  set u := G.otherEnd v₀ e₁
  let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
  let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₁
  let Eother := (Ev0.erase e₁).biUnion (fun g =>
    (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
  let Edist2 := Eu.biUnion (fun g =>
    (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
  -- Key overlap: `g₂ ∈ (Eu ∪ Eother) ∩ Edist2` (in fact `g₂ ∈ Eother ∩ Edist2`)!
  have hg₂_Eother : g₂ ∈ Eother := Finset.mem_biUnion.mpr ⟨e₂,
    Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂⟩⟩,
    Finset.mem_erase.mpr ⟨hg₂_ne2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂_u2⟩⟩⟩
  have hg₁_Eu : g₁ ∈ Eu := Finset.mem_erase.mpr ⟨hg₁_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁_u1⟩⟩
  have hg₂_Edist2 : g₂ ∈ Edist2 := Finset.mem_biUnion.mpr ⟨g₁, hg₁_Eu,
    Finset.mem_erase.mpr ⟨hg₂_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂_w⟩⟩⟩
  have hinter : 1 ≤ ((Eu ∪ Eother) ∩ Edist2).card :=
    Finset.card_pos.mpr ⟨g₂, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hg₂_Eother, hg₂_Edist2⟩⟩
  have he1_Eu : e₁ ∈ Finset.univ.filter (fun e : E => G.Incident u e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident he₁⟩
  have hEu_le : Eu.card ≤ 3 := by
    dsimp [Eu]; rw [Finset.card_erase_of_mem he1_Eu]; have := hΔ u; unfold degree at this; omega
  have he1_Ev0 : e₁ ∈ Ev0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩
  have hEv0_eq : Ev0.card = 3 := hdeg
  have hEv0_card : (Ev0.erase e₁).card = 2 := by
    rw [Finset.card_erase_of_mem he1_Ev0, hEv0_eq]
  have hEother_le : Eother.card ≤ 6 := by
    calc Eother.card
        ≤ ∑ g ∈ Ev0.erase e₁, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Ev0.erase e₁, 3 := by
          apply Finset.sum_le_sum; intro g hg
          have hgv0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hgin : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgv0⟩
          rw [Finset.card_erase_of_mem hgin]; have := hΔ (G.otherEnd v₀ g); unfold degree at this; omega
      _ = 6 := by simp [hEv0_card]
  have hEdist2_le : Edist2.card ≤ 9 := by
    calc Edist2.card
        ≤ ∑ g ∈ Eu, ((Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Eu, 3 := by
          apply Finset.sum_le_sum; intro g hg
          have hgu := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hgin : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgu⟩
          rw [Finset.card_erase_of_mem hgin]; have := hΔ (G.otherEnd u g); unfold degree at this; omega
      _ = Eu.card * 3 := by simp
      _ ≤ 9 := by omega
  change (Eu ∪ Eother ∪ Edist2).card ≤ 17
  have hunion1 : (Eu ∪ Eother).card ≤ Eu.card + Eother.card := Finset.card_union_le Eu Eother
  have hunion2 : (Eu ∪ Eother ∪ Edist2).card + ((Eu ∪ Eother) ∩ Edist2).card =
      (Eu ∪ Eother).card + Edist2.card := Finset.card_union_add_card_inter (Eu ∪ Eother) Edist2
  omega

/-! ### Part 4: Simple-Graph Transfer, Subgraph Density Bound, and Minimal-Counterexample Wrappers -/

/-- Edge-induced subgraph on a subset `E' : Finset E` of edges of `G`. -/
def LooplessMultigraph.edgeSubgraph {V E : Type*} (G : LooplessMultigraph V E) (E' : Finset E) :
    LooplessMultigraph V { e : E // e ∈ E' } where
  ends e := G.ends e.val
  loopless e := G.loopless e.val

lemma LooplessMultigraph.edgeSubgraph_maxDegreeLe {V E : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (E' : Finset E) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ) :
    (G.edgeSubgraph E').MaxDegreeLe Δ := by
  intro v
  unfold degree
  have hinj : Function.Injective (Subtype.val : { e : E // e ∈ E' } → E) := Subtype.val_injective
  have hle : (Finset.univ.filter (fun e : { e : E // e ∈ E' } =>
      (G.edgeSubgraph E').Incident v e)).card ≤ G.degree v := by
    rw [← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩
  exact le_trans hle (hΔ v)

/--
**Simple-Subgraph Transfer Theorem (`k ≥ 2Δ² - 4Δ + 2`):**
If a finite loopless multigraph `G` with `Δ(G) ≤ Δ` (`Δ ≥ 2`) is NOT strongly `k`-edge-colorable
with `k ≥ 2Δ² - 4Δ + 2`, then `G` contains a **simple** spanning subgraph `G.edgeSubgraph E'`
(with `Δ ≤ Δ` and `|E'| ≤ |E|`) that is ALSO not strongly `k`-edge-colorable.
-/
theorem exists_simple_noncolorable_subgraph_general
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {Δ k : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔ : G.MaxDegreeLe Δ)
    (hk : 2 * Δ * Δ - 4 * Δ + 2 ≤ k)
    (hnot : ¬ G.HasStrongColoring k) :
    ∃ E' : Finset E,
      (G.edgeSubgraph E').IsSimple ∧
      (G.edgeSubgraph E').MaxDegreeLe Δ ∧
      ¬ (G.edgeSubgraph E').HasStrongColoring k := by
  classical
  let Bad : Finset (Finset E) :=
    (Finset.univ : Finset E).powerset.filter (fun E' => ¬ (G.edgeSubgraph E').HasStrongColoring k)
  have huniv_bad : (Finset.univ : Finset E) ∈ Bad := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩
    intro ⟨φ, hφ⟩
    apply hnot
    refine ⟨fun e => φ ⟨e, Finset.mem_univ e⟩, ?_⟩
    intro e₁ e₂ hne ⟨u, v, hu, hv, huv⟩
    apply hφ ⟨e₁, Finset.mem_univ _⟩ ⟨e₂, Finset.mem_univ _⟩ (fun h => hne (congrArg Subtype.val h))
    refine ⟨u, v, hu, hv, ?_⟩
    rcases huv with rfl | ⟨h, hh | hh⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨h, Finset.mem_univ h⟩, Or.inl hh⟩
    · exact Or.inr ⟨⟨h, Finset.mem_univ h⟩, Or.inr hh⟩
  obtain ⟨E', hE'_mem, hE'_min⟩ := Finset.exists_min_image Bad Finset.card ⟨Finset.univ, huniv_bad⟩
  have hE'_not : ¬ (G.edgeSubgraph E').HasStrongColoring k := (Finset.mem_filter.mp hE'_mem).2
  have hE'_max : (G.edgeSubgraph E').MaxDegreeLe Δ := G.edgeSubgraph_maxDegreeLe E' hΔ
  refine ⟨E', ?_, hE'_max, hE'_not⟩
  intro e₁ e₂ hpar
  let E'' := E'.erase e₁.val
  have hcard_lt : E''.card < E'.card := Finset.card_erase_lt_of_mem e₁.property
  have hE''_not_bad : E'' ∉ Bad := fun hmem => not_lt_of_ge (hE'_min E'' hmem) hcard_lt
  have hE''_col : (G.edgeSubgraph E'').HasStrongColoring k := by
    by_contra hnc
    exact hE''_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hnc⟩)
  -- Transfer the strong coloring of `G.edgeSubgraph (E'.erase e₁.val)` to `(G.edgeSubgraph E').deleteEdge e₁`
  obtain ⟨φ'', hφ''⟩ := hE''_col
  have hdel_col : ((G.edgeSubgraph E').deleteEdge e₁).HasStrongColoring k := by
    refine ⟨fun e => φ'' ⟨e.val.val, Finset.mem_erase.mpr ⟨fun h => e.property (Subtype.ext h), e.val.property⟩⟩, ?_⟩
    intro f₁ f₂ hne ⟨u, v, hu, hv, huv⟩
    apply hφ''
      ⟨f₁.val.val, Finset.mem_erase.mpr ⟨fun h => f₁.property (Subtype.ext h), f₁.val.property⟩⟩
      ⟨f₂.val.val, Finset.mem_erase.mpr ⟨fun h => f₂.property (Subtype.ext h), f₂.val.property⟩⟩
      (fun h => hne (Subtype.ext (Subtype.ext (congrArg (Subtype.val : { e : E // e ∈ E'' } → E) h))))
    refine ⟨u, v, hu, hv, ?_⟩
    rcases huv with rfl | ⟨h, hh | hh⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨h.val.val, Finset.mem_erase.mpr ⟨fun heq => h.property (Subtype.ext heq), h.val.property⟩⟩, Or.inl hh⟩
    · exact Or.inr ⟨⟨h.val.val, Finset.mem_erase.mpr ⟨fun heq => h.property (Subtype.ext heq), h.val.property⟩⟩, Or.inr hh⟩
  exact hE'_not (parallel_edge_reduction_general (G.edgeSubgraph E') hΔ2 hE'_max hk hpar hdel_col)

/--
**Pure Simple-Graph Essential 5-Edge-Connectivity Corollary (`Δ ≤ 4, k ≥ 19`):**
Even when minimality is assumed ONLY over **simple** graphs (not all loopless multigraphs),
any minimal simple counterexample `G` to `χ'_s(G) ≤ k` (`k ≥ 19`, `Δ ≤ 4`) is essentially
5-edge-connected (contains no nontrivial edge cut of size `≤ 4`).
-/
theorem minimal_simple_counterexample_no_nontrivial_4cut_19
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4) (hk : 19 ≤ k)
    (hcounter : ¬ G.HasStrongColoring k)
    (hmin_simple : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.IsSimple → H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring k)
    (S : Finset V) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card) :
    4 < (G.edgeCut S).card := by
  by_contra hle; push Not at hle
  have hcol_of_small : ∀ (T : Finset V), (G.edgeCut T).card ≤ 4 → 2 ≤ Tᶜ.card →
      (G.contractCompl T).HasStrongColoring k := by
    intro T hT hTc
    by_contra hnot
    obtain ⟨E', hsimp', hΔ', hnot'⟩ :=
      exists_simple_noncolorable_subgraph_general (G.contractCompl T) (Δ := 4) (by omega)
        (G.contractCompl_maxDegreeLe T hΔ hT) (by omega) hnot
    have hcard_lt : Fintype.card (ContractVertex T) + Fintype.card { e : ContractEdge G T // e ∈ E' } <
        Fintype.card V + Fintype.card E := by
      have h1 := G.contractCompl_size_lt T hTc
      have h2 : Fintype.card { e : ContractEdge G T // e ∈ E' } ≤ Fintype.card (ContractEdge G T) :=
        Fintype.card_subtype_le _
      omega
    exact hnot' (hmin_simple _ _ ((G.contractCompl T).edgeSubgraph E') hsimp' hΔ' hcard_lt)
  have h1 := hcol_of_small S hle hSc
  have h2 := hcol_of_small Sᶜ (by rwa [G.edgeCut_compl S]) (by simpa using hS)
  exact hcounter (gluing_strong_coloring_19 G S hΔ hle hk h1 h2)

/--
**Subgraph Density Bound from Essential 5-Edge-Connectivity (`Δ ≤ 4, k ≥ 19`):**
In any graph `G` with `Δ(G) ≤ 4` and a vertex subset `S` having `|E(S, Sᶜ)| ≥ 5`,
the number of internal edges in `G[S]` satisfies `2 * |E(G[S])| + 5 ≤ 4 * |S|`
(equivalently, `|E(G[S])| ≤ 2 * |S| - 3`). In particular, `G[S]` cannot contain `K_4`
when `|S| = 4` (since `6 > 2 * 4 - 3 = 5`).
-/
theorem subgraph_density_of_cut_ge_five
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (S : Finset V) (hcut : 5 ≤ (G.edgeCut S).card) :
    2 * (Finset.univ.filter (fun e : E => (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S)).card + 5 ≤
      4 * S.card := by
  let E_in := Finset.univ.filter (fun e : E => (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S)
  have hhandshake : ∑ v ∈ S, G.degree v = 2 * E_in.card + (G.edgeCut S).card := by
    have hsum_deg : ∑ v ∈ S, G.degree v =
        ∑ e : E, (if (G.ends e).1 ∈ S then 1 else 0) + ∑ e : E, (if (G.ends e).2 ∈ S then 1 else 0) := by
      have h1 : ∀ v ∈ S, G.degree v = ∑ e : E, ((if v = (G.ends e).1 then 1 else 0) +
          (if v = (G.ends e).2 then 1 else 0)) := by
        intro v _
        unfold degree
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hne := G.loopless e
        unfold Incident
        by_cases h1' : v = (G.ends e).1 <;> by_cases h2' : v = (G.ends e).2
        · exact absurd (h1'.symm.trans h2') hne
        · simp [h1', hne]
        · simp [h2', hne.symm]
        · simp [h1', h2']
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.sum_ite_eq']
      · refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.sum_ite_eq']
    rw [hsum_deg, ← Finset.sum_add_distrib]
    have hsplit : ∑ e : E, ((if (G.ends e).1 ∈ S then 1 else 0) + (if (G.ends e).2 ∈ S then 1 else 0)) =
        ∑ e : E, ((if (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S then 2 else 0) +
          (if G.IsCutEdge S e then 1 else 0)) := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      unfold IsCutEdge
      by_cases h1 : (G.ends e).1 ∈ S <;> by_cases h2 : (G.ends e).2 ∈ S <;> simp [h1, h2]
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · simp [E_in, Finset.sum_ite, mul_comm]
    · simp only [edgeCut, Finset.card_filter]
  have hdeg_le : ∑ v ∈ S, G.degree v ≤ 4 * S.card := by
    calc ∑ v ∈ S, G.degree v ≤ ∑ _v ∈ S, 4 := Finset.sum_le_sum (fun v _ => hΔ v)
      _ = 4 * S.card := by simp [mul_comm]
  dsimp only [E_in] at hhandshake
  omega

/-- **Minimal-Counterexample Wrapper (`δ(G) ≥ 3` for `Δ ≤ 4, k ≥ 17`):** -/
theorem minimal_counterexample_min_deg_three
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4) (hk : 17 ≤ k)
    (hcounter : ¬ G.HasStrongColoring k)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring k)
    (v₀ : V) :
    3 ≤ G.degree v₀ := by
  by_contra hlt; push Not at hlt
  have hcol := hmin _ _ (G.deleteVertex v₀) (G.deleteVertex_maxDegreeLe v₀ hΔ) (G.deleteVertex_size_lt v₀)
  exact hcounter (deg_le_two_reduction G hΔ hk v₀ (by omega) hcol)

/-- **Minimal-Counterexample Wrapper (No adjacent degree-3 vertices at `k = 20`):** -/
theorem minimal_counterexample_no_adj_deg_three_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (v₀ : V) (hdeg : G.degree v₀ = 3) (e₀ : E) (hv₀ : G.Incident v₀ e₀) :
    G.degree (G.otherEnd v₀ e₀) = 4 := by
  have hle := hΔ (G.otherEnd v₀ e₀)
  by_contra hne
  have hcol := hmin _ _ (G.deleteVertex v₀) (G.deleteVertex_maxDegreeLe v₀ hΔ) (G.deleteVertex_size_lt v₀)
  exact hcounter (deg_three_adj_deg_le_three_20 G hΔ v₀ hdeg hcol e₀ hv₀ (by omega))

/-- **Minimal-Counterexample Wrapper (No distance-2 degree-3 vertices at `k = 20`):** -/
theorem minimal_counterexample_no_dist2_deg_three_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (v₀ : V) (hdeg : G.degree v₀ = 3) (e₀ g₀ : E) (hv₀ : G.Incident v₀ e₀)
    (hg₀_ne : g₀ ≠ e₀) (hg₀_u : G.Incident (G.otherEnd v₀ e₀) g₀) :
    G.degree (G.otherEnd (G.otherEnd v₀ e₀) g₀) = 4 := by
  have hle := hΔ (G.otherEnd (G.otherEnd v₀ e₀) g₀)
  by_contra hne
  have hcol := hmin _ _ (G.deleteVertex v₀) (G.deleteVertex_maxDegreeLe v₀ hΔ) (G.deleteVertex_size_lt v₀)
  exact hcounter (deg_three_dist2_deg_le_three_20 G hΔ v₀ hdeg hcol e₀ g₀ hv₀ hg₀_ne hg₀_u (by omega))

end ErdosProof
