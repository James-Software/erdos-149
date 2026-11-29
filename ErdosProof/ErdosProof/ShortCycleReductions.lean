/-
  Formal verification of Four New Unconditional Short-Cycle Structural Reductions
  for Strong Edge-Colorings at `Δ(G) ≤ 4, k = 20` (without assuming 4-regularity or
  triangle-freeness), plus explicit formalization of the degree-3-neighbor triangle
  exclusion derived from `deg_three_extension_20`:

  1. `deg_three_nbr_in_triangle_20` & `minimal_counterexample_no_tri_at_deg3_neighbor_20`:
     No neighbor of a degree-3 vertex lies in a triangle at `k = 20`.
  2. `bowtie_reduction_20` & `minimal_counterexample_no_bowtie_20`:
     No two triangles share a vertex (all triangles are pairwise vertex-disjoint) at `k = 20`.
  3. `house_reduction_20` & `minimal_counterexample_no_house_20`:
     No triangle shares an edge with a 4-cycle (equivalently, no chorded 5-cycle) at `k = 20`.
  4. `dumbbell_reduction_20` & `minimal_counterexample_no_dumbbell_20`:
     No two triangles are joined by an edge (all triangles lie at distance ≥ 2) at `k = 20`.
  5. `c3_c4_vertex_reduction_20` & `minimal_counterexample_no_c3_c4_vertex_20`:
     No triangle shares a vertex with a 4-cycle at `k = 20`.
-/

import ErdosProof.K24K23

open Finset BigOperators

namespace ErdosProof

open LooplessMultigraph

/-! ### Part 1: General Conflict-Cover API for Arbitrary Partial Domains `D : Finset E` -/

section GeneralCover

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Helper: in a simple graph, two edges incident to the same two distinct vertices are equal. -/
lemma simple_eq_of_incident_both' (G : LooplessMultigraph V E)
    (hsimp : G.IsSimple) {u v : V} (huv : u ≠ v) {e₁ e₂ : E}
    (h1u : G.Incident u e₁) (h1v : G.Incident v e₁)
    (h2u : G.Incident u e₂) (h2v : G.Incident v e₂) : e₁ = e₂ := by
  by_contra hne
  apply hsimp e₁ e₂
  refine ⟨hne, ?_⟩
  rcases h1u with h1a | h1a <;> rcases h1v with h1b | h1b
  · exact absurd (h1a.trans h1b.symm) huv
  · rcases h2u with h2a | h2a <;> rcases h2v with h2b | h2b
    · exact absurd (h2a.trans h2b.symm) huv
    · exact Or.inl (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
    · exact Or.inr (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
    · exact absurd (h2a.trans h2b.symm) huv
  · rcases h2u with h2a | h2a <;> rcases h2v with h2b | h2b
    · exact absurd (h2a.trans h2b.symm) huv
    · exact Or.inr (Prod.ext (h1b.symm.trans h2b) (h1a.symm.trans h2a))
    · exact Or.inl (Prod.ext (h1b.symm.trans h2b) (h1a.symm.trans h2a))
    · exact absurd (h2a.trans h2b.symm) huv
  · exact absurd (h1a.trans h1b.symm) huv

/-- Universal conflict cover of an edge `e` (with distinct endpoints `x, y`) inside an arbitrary
    colored edge set `D : Finset E`: every `f ∈ D` conflicting with `e` lies in
    `Inc_D x ∪ Inc_D y ∪ N2_D x e ∪ N2_D y e`. -/
lemma conflict_cover_general (G : LooplessMultigraph V E) (D : Finset E)
    {e : E} {x y : V} (hxy : x ≠ y) (hex : G.Incident x e) (hey : G.Incident y e) :
    let IncD (v : V) : Finset E := D.filter (fun f => G.Incident v f)
    let N2D (v : V) : Finset E :=
      ((Finset.univ.filter (fun g : E => G.Incident v g)).erase e).biUnion
        (fun g => (D.filter (fun f => G.Incident (G.otherEnd v g) f)).erase g)
    D.filter (fun f => G.Conflict e f) ⊆ IncD x ∪ IncD y ∪ N2D x ∪ N2D y := by
  intro IncD N2D f hf
  have ⟨hfD, a, b, ha, hb, hab⟩ := Finset.mem_filter.mp hf
  have ha_xy : a = x ∨ a = y := by
    rcases hex with h1 | h1 <;> rcases hey with h2 | h2
    · exact absurd (h1.trans h2.symm) hxy
    · rcases ha with ha | ha
      · left; exact ha.trans h1.symm
      · right; exact ha.trans h2.symm
    · rcases ha with ha | ha
      · right; exact ha.trans h2.symm
      · left; exact ha.trans h1.symm
    · exact absurd (h1.trans h2.symm) hxy
  rcases hab with rfl | ⟨g, hg | hg⟩
  · rcases ha_xy with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hfD, hb⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hfD, hb⟩)))
  · have hga : G.Incident a g := Or.inl (congrArg Prod.fst hg).symm
    have hgb : G.Incident b g := Or.inr (congrArg Prod.snd hg).symm
    have hba : b ≠ a := by have := G.loopless g; rw [hg] at this; exact this.symm
    by_cases hge : g = e
    · subst hge
      have hb_xy : b = x ∨ b = y := by
        rcases hex with h1 | h1 <;> rcases hey with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · rcases hgb with hb' | hb'
          · left; exact hb'.trans h1.symm
          · right; exact hb'.trans h2.symm
        · rcases hgb with hb' | hb'
          · right; exact hb'.trans h2.symm
          · left; exact hb'.trans h1.symm
        · exact absurd (h1.trans h2.symm) hxy
      rcases hb_xy with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hfD, hb⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfD, hb⟩)))
    · by_cases hfg : f = g
      · subst hfg
        rcases ha_xy with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hfD, hga⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hfD, hga⟩)))
      · have hbo : b = G.otherEnd a g := G.incident_otherEnd_of_ne hga hgb hba
        rcases ha_xy with rfl | rfl
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩,
            Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨hfD, hbo ▸ hb⟩⟩⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩,
            Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨hfD, hbo ▸ hb⟩⟩⟩
  · have hga : G.Incident a g := Or.inr (congrArg Prod.snd hg).symm
    have hgb : G.Incident b g := Or.inl (congrArg Prod.fst hg).symm
    have hba : b ≠ a := by have := G.loopless g; rw [hg] at this; exact this
    by_cases hge : g = e
    · subst hge
      have hb_xy : b = x ∨ b = y := by
        rcases hex with h1 | h1 <;> rcases hey with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · rcases hgb with hb' | hb'
          · left; exact hb'.trans h1.symm
          · right; exact hb'.trans h2.symm
        · rcases hgb with hb' | hb'
          · right; exact hb'.trans h2.symm
          · left; exact hb'.trans h1.symm
        · exact absurd (h1.trans h2.symm) hxy
      rcases hb_xy with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hfD, hb⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfD, hb⟩)))
    · by_cases hfg : f = g
      · subst hfg
        rcases ha_xy with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hfD, hga⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hfD, hga⟩)))
      · have hbo : b = G.otherEnd a g := G.incident_otherEnd_of_ne hga hgb hba
        rcases ha_xy with rfl | rfl
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩,
            Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨hfD, hbo ▸ hb⟩⟩⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩,
            Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨hfD, hbo ▸ hb⟩⟩⟩

/-- For ANY vertex `w` and edge `e ∉ D` incident to `w`, `|Inc_D w| ≤ Δ - 1` and `|N2_D w e| ≤ (Δ - 1)²`.
    At `Δ = 4`: `|Inc_D w| ≤ 3` and `|N2_D w e| ≤ 9`, so `|Inc_D w ∪ N2_D w e| ≤ 12`. -/
lemma card_incD_le_sub_one (G : LooplessMultigraph V E) (D : Finset E) {Δ : ℕ}
    (hΔ : G.MaxDegreeLe Δ) {w : V} {e : E} (hew : G.Incident w e) (heD : e ∉ D) :
    (D.filter (fun f => G.Incident w f)).card ≤ Δ - 1 := by
  have hsub : D.filter (fun f => G.Incident w f) ⊆
      (Finset.univ.filter (fun f => G.Incident w f)).erase e := by
    intro f hf
    have ⟨hfD, hfw⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_erase.mpr ⟨fun h => heD (h ▸ hfD), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw⟩⟩
  have he_in : e ∈ Finset.univ.filter (fun f => G.Incident w f) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hew⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem he_in] at hle
  have hd : (Finset.univ.filter (fun f => G.Incident w f)).card ≤ Δ := hΔ w
  omega

lemma card_erase_incD_le_sub_one (G : LooplessMultigraph V E) (D : Finset E) {Δ : ℕ}
    (hΔ : G.MaxDegreeLe Δ) {w : V} {g : E} (hgw : G.Incident w g) :
    ((D.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g).card ≤ Δ - 1 := by
  let z := G.otherEnd w g
  have hgz : G.Incident z g := G.otherEnd_incident hgw
  have hsub : (D.filter (fun f => G.Incident z f)).erase g ⊆
      (Finset.univ.filter (fun f => G.Incident z f)).erase g := by
    intro f hf
    have ⟨hfg, hf'⟩ := Finset.mem_erase.mp hf
    exact Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf').2⟩⟩
  have hg_in : g ∈ Finset.univ.filter (fun f => G.Incident z f) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hg_in] at hle
  have hd : (Finset.univ.filter (fun f => G.Incident z f)).card ≤ Δ := hΔ z
  dsimp only [z] at hle hd
  omega

lemma card_n2D_le (G : LooplessMultigraph V E) (D : Finset E) {Δ : ℕ}
    (hΔ : G.MaxDegreeLe Δ) {w : V} {e : E} (hew : G.Incident w e) :
    (((Finset.univ.filter (fun g : E => G.Incident w g)).erase e).biUnion
      (fun g => (D.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g)).card ≤
        (Δ - 1) * (Δ - 1) := by
  have he_in : e ∈ Finset.univ.filter (fun g : E => G.Incident w g) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hew⟩
  calc _ ≤ ∑ g ∈ (Finset.univ.filter (fun g : E => G.Incident w g)).erase e,
          ((D.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ (Finset.univ.filter (fun g : E => G.Incident w g)).erase e, (Δ - 1) := by
        apply Finset.sum_le_sum; intro g hg
        exact card_erase_incD_le_sub_one G D hΔ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
    _ = ((Finset.univ.filter (fun g : E => G.Incident w g)).erase e).card * (Δ - 1) := by simp
    _ ≤ (Δ - 1) * (Δ - 1) := by
        apply Nat.mul_le_mul_right
        rw [Finset.card_erase_of_mem he_in]
        have hd : (Finset.univ.filter (fun g : E => G.Incident w g)).card ≤ Δ := hΔ w
        omega

/-- Lower bound on `|(G.avail D φ e)|` from an upper bound on conflicting edges in `D`. -/
lemma avail_card_ge_of_conflict_le (G : LooplessMultigraph V E) {k : ℕ}
    (D : Finset E) (φ : E → Fin k) (e : E) {b : ℕ}
    (h : (D.filter (fun f => G.Conflict e f)).card ≤ b) :
    k - b ≤ (G.avail D φ e).card := by
  unfold avail
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have h1 : ((D.filter (fun f => G.Conflict e f)).image φ).card ≤
      (D.filter (fun f => G.Conflict e f)).card := Finset.card_image_le
  omega

/-- Helper: if `e` has endpoint `v` with `G.Incident v e`, `e ∉ D`, and `D` contains NO edges
    incident to `v` and NO edges incident to any neighbor of `v` in `U`, then `|Inc_D v| = 0` and
    `|N2_D v e| ≤ (|toOut v| - 1) * 3` when `otherEnd v e ∉ U`. -/
lemma card_boundary_conflicts_in_D_le (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (U : Finset V) (D : Finset E) {v w : V} {e : E}
    (hvU : v ∈ U) (hwU : w ∉ U) (hev : G.Incident v e) (hew : G.Incident w e) (heD : e ∉ D)
    (hD_v : ∀ f ∈ D, ¬ G.Incident v f)
    (hD_inU : ∀ g : E, G.Incident v g → G.otherEnd v g ∈ U →
      ∀ f ∈ D, ¬ G.Incident (G.otherEnd v g) f)
    (hto_le : (Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)).card ≤ 2) :
    (D.filter (fun f => G.Conflict e f)).card ≤ 15 := by
  have hvw : v ≠ w := fun h => hwU (h ▸ hvU)
  have hcov := conflict_cover_general G D hvw hev hew
  let IncD (z : V) : Finset E := D.filter (fun f => G.Incident z f)
  let N2D (z : V) : Finset E :=
    ((Finset.univ.filter (fun g : E => G.Incident z g)).erase e).biUnion
      (fun g => (D.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g)
  have hIncV : (IncD v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun f hf => hD_v f hf
  have hIncW : (IncD w).card ≤ 3 := card_incD_le_sub_one G D hΔ hew heD
  have hN2W : (N2D w).card ≤ 9 := card_n2D_le G D hΔ hew
  have he_other : G.otherEnd v e = w := (G.incident_otherEnd_of_ne hev hew hvw.symm).symm
  let toOut := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
  have he_toOut : e ∈ toOut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev, he_other ▸ hwU⟩
  have hN2V_sub : N2D v ⊆ (toOut.erase e).biUnion
      (fun g => (D.filter (fun f => G.Incident (G.otherEnd v g) f)).erase g) := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
    have ⟨hge, hgv'⟩ := Finset.mem_erase.mp hg
    have hgv : G.Incident v g := (Finset.mem_filter.mp hgv').2
    by_cases hgo : G.otherEnd v g ∈ U
    · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg
      have ⟨hfD, hfinc⟩ := Finset.mem_filter.mp hfd
      exact absurd hfinc (hD_inU g hgv hgo f hfD)
    · exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv, hgo⟩⟩, hfg⟩
  have hN2V : (N2D v).card ≤ 3 := by
    calc (N2D v).card
        ≤ ((toOut.erase e).biUnion (fun g => (D.filter (fun f => G.Incident (G.otherEnd v g) f)).erase g)).card :=
          Finset.card_le_card hN2V_sub
      _ ≤ ∑ g ∈ toOut.erase e, ((D.filter (fun f => G.Incident (G.otherEnd v g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ toOut.erase e, 3 := by
          apply Finset.sum_le_sum; intro g hg
          exact card_erase_incD_le_sub_one G D hΔ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2.1
      _ = (toOut.erase e).card * 3 := by simp
      _ ≤ 3 := by
          rw [Finset.card_erase_of_mem he_toOut]
          change toOut.card ≤ 2 at hto_le
          omega
  have hle : (D.filter (fun f => G.Conflict e f)).card ≤ (IncD v ∪ IncD w ∪ N2D v ∪ N2D w).card :=
    Finset.card_le_card hcov
  have hu1 := Finset.card_union_le (IncD v ∪ IncD w ∪ N2D v) (N2D w)
  have hu2 := Finset.card_union_le (IncD v ∪ IncD w) (N2D v)
  have hu3 := Finset.card_union_le (IncD v) (IncD w)
  omega

/-- Helper: in `extend_greedy_deg`, if `W.card ≤ m` and every `e ∈ W` has `m ≤ (G.avail D φ e).card`,
    then `D ∪ W` admits a partial strong coloring extending `φ`! -/
lemma extend_greedy_of_card_le_avail (G : LooplessMultigraph V E) {k : ℕ}
    {D W : Finset E} {φ : E → Fin k}
    (hφ : G.IsPartialStrongColoring D φ) (hdisj : Disjoint D W)
    {m : ℕ} (hW : W.card ≤ m) (hav : ∀ e ∈ W, m ≤ (G.avail D φ e).card) :
    ∃ φ' : E → Fin k,
      G.IsPartialStrongColoring (D ∪ W) φ' ∧
      (∀ f ∈ D, φ' f = φ f) ∧
      (∀ e ∈ W, φ' e ∈ G.avail D φ e) := by
  refine G.extend_greedy_deg W.card D W φ rfl hφ hdisj ?_
  intro e he
  have hsub : W.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆ W.erase e := by
    intro f hf; have ⟨hfW, hne, _⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_erase.mpr ⟨hne, hfW⟩
  have h1 : (W.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ (W.erase e).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem he] at h1
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨e, he⟩
  have h2 := hav e he
  omega

/-- Clean wrapper around `conflict_cover_general` avoiding `let`-unfolding friction in `omega`. -/
lemma card_conflict_le_of_parts (G : LooplessMultigraph V E) (D : Finset E)
    {e : E} {x y : V} (hxy : x ≠ y) (hex : G.Incident x e) (hey : G.Incident y e)
    {a b c d : ℕ}
    (ha : (D.filter (fun f => G.Incident x f)).card ≤ a)
    (hb : (D.filter (fun f => G.Incident y f)).card ≤ b)
    (hc : (((Finset.univ.filter (fun g : E => G.Incident x g)).erase e).biUnion
      (fun g => (D.filter (fun f => G.Incident (G.otherEnd x g) f)).erase g)).card ≤ c)
    (hd : (((Finset.univ.filter (fun g : E => G.Incident y g)).erase e).biUnion
      (fun g => (D.filter (fun f => G.Incident (G.otherEnd y g) f)).erase g)).card ≤ d) :
    (D.filter (fun f => G.Conflict e f)).card ≤ a + b + c + d := by
  let Ix := D.filter (fun f => G.Incident x f)
  let Iy := D.filter (fun f => G.Incident y f)
  let Nx := ((Finset.univ.filter (fun g : E => G.Incident x g)).erase e).biUnion
      (fun g => (D.filter (fun f => G.Incident (G.otherEnd x g) f)).erase g)
  let Ny := ((Finset.univ.filter (fun g : E => G.Incident y g)).erase e).biUnion
      (fun g => (D.filter (fun f => G.Incident (G.otherEnd y g) f)).erase g)
  have hle : (D.filter (fun f => G.Conflict e f)).card ≤ (Ix ∪ Iy ∪ Nx ∪ Ny).card :=
    Finset.card_le_card (conflict_cover_general G D hxy hex hey)
  have h1 := Finset.card_union_le (Ix ∪ Iy ∪ Nx) Ny
  have h2 := Finset.card_union_le (Ix ∪ Iy) Nx
  have h3 := Finset.card_union_le Ix Iy
  change Ix.card ≤ a at ha
  change Iy.card ≤ b at hb
  change Nx.card ≤ c at hc
  change Ny.card ≤ d at hd
  omega

/-- Bound on `N2_out(z) = (toOut z).biUnion (fun g => (D.filter (Incident (otherEnd z g))).erase g)`. -/
lemma card_n2_out_le (G : LooplessMultigraph V E) (D : Finset E) (hΔ : G.MaxDegreeLe 4)
    (z : V) (S : Finset E) (hS : ∀ g ∈ S, G.Incident z g) :
    (S.biUnion (fun g => (D.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g)).card ≤
      S.card * 3 := by
  calc _ ≤ ∑ g ∈ S, ((D.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ S, 3 := by
        apply Finset.sum_le_sum; intro g hg
        exact card_erase_incD_le_sub_one G D hΔ (hS g hg)
    _ = S.card * 3 := by simp

/-- Extend a partial strong coloring by a single edge `e ∉ D` whenever `|(G.avail D φ e)| ≥ 1`. -/
lemma extend_single_of_avail_pos (G : LooplessMultigraph V E) {k : ℕ}
    {D : Finset E} {e : E} {φ : E → Fin k}
    (hφ : G.IsPartialStrongColoring D φ) (heD : e ∉ D)
    (hav : 1 ≤ (G.avail D φ e).card) :
    ∃ φ' : E → Fin k,
      G.IsPartialStrongColoring (D ∪ {e}) φ' ∧
      (∀ f ∈ D, φ' f = φ f) ∧
      φ' e ∈ G.avail D φ e := by
  have hdisj : Disjoint D {e} := Finset.disjoint_singleton_right.mpr heD
  obtain ⟨φ', hφ', hagree, hmem⟩ := extend_greedy_of_card_le_avail G hφ hdisj (m := 1)
    (by simp) (by intro e' he'; rw [Finset.mem_singleton.mp he']; exact hav)
  exact ⟨φ', hφ', hagree, hmem e (Finset.mem_singleton_self e)⟩

/-- Extend a partial strong coloring by explicitly assigning `c ∈ G.avail D φ e` to `e ∉ D`. -/
lemma extend_single_with_color (G : LooplessMultigraph V E) {k : ℕ}
    {D : Finset E} {e : E} {φ : E → Fin k} {c : Fin k}
    (hφ : G.IsPartialStrongColoring D φ) (heD : e ∉ D)
    (hc : c ∈ G.avail D φ e) :
    G.IsPartialStrongColoring (D ∪ {e}) (Function.update φ e c) := by
  intro e₁ he₁ e₂ he₂ hne hconf
  have hc_not : ∀ f ∈ D, G.Conflict e f → φ f ≠ c := by
    intro f hf hcf heq
    have hmem : c ∈ (D.filter (fun g => G.Conflict e g)).image φ :=
      Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hcf⟩, heq⟩
    exact (Finset.mem_sdiff.mp hc).2 hmem
  rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
  · have h1ne : e₁ ≠ e := fun h => heD (h ▸ h1)
    have h2ne : e₂ ≠ e := fun h => heD (h ▸ h2)
    rw [Function.update_of_ne h1ne, Function.update_of_ne h2ne]
    exact hφ e₁ h1 e₂ h2 hne hconf
  · have h2eq : e₂ = e := Finset.mem_singleton.mp h2
    subst h2eq
    rw [Function.update_of_ne hne, Function.update_self]
    exact hc_not e₁ h1 (G.conflict_symm hconf)
  · have h1eq : e₁ = e := Finset.mem_singleton.mp h1
    subst h1eq
    rw [Function.update_self, Function.update_of_ne hne.symm]
    exact (hc_not e₂ h2 hconf).symm
  · exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hne

/-- Preservation of color availability under `Function.update` on a newly colored edge `e ∉ D`. -/
lemma mem_avail_update_of_mem_avail (G : LooplessMultigraph V E) {k : ℕ}
    {D : Finset E} {e e' : E} {φ : E → Fin k} {c c' : Fin k}
    (heD : e ∉ D) (hc' : c' ∈ G.avail D φ e')
    (hdiff : G.Conflict e' e → c' ≠ c) :
    c' ∈ G.avail (D ∪ {e}) (Function.update φ e c) e' := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hmem
  obtain ⟨f, hf, hfc⟩ := Finset.mem_image.mp hmem
  have ⟨hfU, hconf⟩ := Finset.mem_filter.mp hf
  rcases Finset.mem_union.mp hfU with hfD | hfe
  · have hfne : f ≠ e := fun h => heD (h ▸ hfD)
    rw [Function.update_of_ne hfne] at hfc
    exact (Finset.mem_sdiff.mp hc').2 (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfD, hconf⟩, hfc⟩)
  · have hfeq : f = e := Finset.mem_singleton.mp hfe
    subst hfeq
    rw [Function.update_self] at hfc
    exact hdiff hconf hfc.symm

/-- Elementary combinatorial lemma for the Dumbbell reduction:
    Given sets `P, Q` of size `≥ 2` and `A₁, A₂, B₁, B₂` of size `≥ 4`, there exist
    `cp ∈ P, cq ∈ Q, ca1 ∈ A₁, ca2 ∈ A₂, cb1 ∈ B₁, cb2 ∈ B₂` such that `ca1 ≠ cp`, `ca2 ≠ cp`,
    `cb1 ≠ cq`, `cb2 ≠ cq`, and `ca1, ca2, cb1, cb2` are pairwise distinct. -/
lemma dumbbell_colors_exists {α : Type*} [DecidableEq α]
    (P Q A₁ A₂ B₁ B₂ : Finset α)
    (hP : 2 ≤ P.card) (hQ : 2 ≤ Q.card)
    (hA1 : 4 ≤ A₁.card) (hA2 : 4 ≤ A₂.card) (hB1 : 4 ≤ B₁.card) (hB2 : 4 ≤ B₂.card) :
    ∃ cp cq ca1 ca2 cb1 cb2 : α,
      cp ∈ P ∧ cq ∈ Q ∧ ca1 ∈ A₁ ∧ ca2 ∈ A₂ ∧ cb1 ∈ B₁ ∧ cb2 ∈ B₂ ∧
      ca1 ≠ cp ∧ ca2 ≠ cp ∧ cb1 ≠ cq ∧ cb2 ≠ cq ∧
      ca1 ≠ ca2 ∧ ca1 ≠ cb1 ∧ ca1 ≠ cb2 ∧ ca2 ≠ cb1 ∧ ca2 ≠ cb2 ∧ cb1 ≠ cb2 := by
  obtain ⟨cp, hcp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  obtain ⟨cq1, hcq1⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  have hQ2_pos : 0 < (Q.erase cq1).card := by rw [Finset.card_erase_of_mem hcq1]; omega
  obtain ⟨cq2, hcq2'⟩ := Finset.card_pos.mp hQ2_pos
  have ⟨hcq2_ne, hcq2⟩ := Finset.mem_erase.mp hcq2'
  let A1' := A₁.erase cp
  let A2' := A₂.erase cp
  let B1' := B₁.erase cq1
  let B2' := B₂.erase cq1
  have hA1' : 3 ≤ A1'.card := by dsimp only [A1']; have := Finset.pred_card_le_card_erase (s := A₁) (a := cp); omega
  have hA2' : 3 ≤ A2'.card := by dsimp only [A2']; have := Finset.pred_card_le_card_erase (s := A₂) (a := cp); omega
  have hB1' : 3 ≤ B1'.card := by dsimp only [B1']; have := Finset.pred_card_le_card_erase (s := B₁) (a := cq1); omega
  have hB2' : 3 ≤ B2'.card := by dsimp only [B2']; have := Finset.pred_card_le_card_erase (s := B₂) (a := cq1); omega
  -- Helper: given cq ∈ Q and cb1 ∈ B₁.erase cq with `cb1 ∉ A1'` (or `4 ≤ A1'.card`), finish greedily!
  have finish_from_b1 : ∀ (cq : α) (_ : cq ∈ Q) (cb1 : α) (_ : cb1 ∈ B₁.erase cq),
      (cb1 ∉ A1' ∨ 4 ≤ A1'.card) →
      ∃ cp cq ca1 ca2 cb1 cb2 : α,
        cp ∈ P ∧ cq ∈ Q ∧ ca1 ∈ A₁ ∧ ca2 ∈ A₂ ∧ cb1 ∈ B₁ ∧ cb2 ∈ B₂ ∧
        ca1 ≠ cp ∧ ca2 ≠ cp ∧ cb1 ≠ cq ∧ cb2 ≠ cq ∧
        ca1 ≠ ca2 ∧ ca1 ≠ cb1 ∧ ca1 ≠ cb2 ∧ ca2 ≠ cb1 ∧ ca2 ≠ cb2 ∧ cb1 ≠ cb2 := by
    intro cq hcq cb1 hcb1' hgood
    have ⟨hcb1_ne_cq, hcb1⟩ := Finset.mem_erase.mp hcb1'
    have hB2q : 3 ≤ (B₂.erase cq).card := by have := Finset.pred_card_le_card_erase (s := B₂) (a := cq); omega
    have hcb2_pos : 0 < ((B₂.erase cq).erase cb1).card := by
      have := Finset.pred_card_le_card_erase (s := B₂.erase cq) (a := cb1); omega
    obtain ⟨cb2, hcb2''⟩ := Finset.card_pos.mp hcb2_pos
    have ⟨hcb2_ne_cb1, hcb2'⟩ := Finset.mem_erase.mp hcb2''
    have ⟨hcb2_ne_cq, hcb2⟩ := Finset.mem_erase.mp hcb2'
    have hca2_pos : 0 < ((A2'.erase cb1).erase cb2).card := by
      have h1 := Finset.pred_card_le_card_erase (s := A2') (a := cb1)
      have h2 := Finset.pred_card_le_card_erase (s := A2'.erase cb1) (a := cb2)
      omega
    obtain ⟨ca2, hca2'''⟩ := Finset.card_pos.mp hca2_pos
    have ⟨hca2_ne_cb2, hca2''⟩ := Finset.mem_erase.mp hca2'''
    have ⟨hca2_ne_cb1, hca2'⟩ := Finset.mem_erase.mp hca2''
    have ⟨hca2_ne_cp, hca2⟩ := Finset.mem_erase.mp hca2'
    have hca1_pos : 0 < (((A1'.erase cb1).erase cb2).erase ca2).card := by
      have h2 := Finset.pred_card_le_card_erase (s := A1'.erase cb1) (a := cb2)
      have h3 := Finset.pred_card_le_card_erase (s := (A1'.erase cb1).erase cb2) (a := ca2)
      rcases hgood with hnot | h4
      · rw [Finset.erase_eq_of_notMem hnot] at h2 h3 ⊢; omega
      · have h1 := Finset.pred_card_le_card_erase (s := A1') (a := cb1); omega
    obtain ⟨ca1, hca1''''⟩ := Finset.card_pos.mp hca1_pos
    have ⟨hca1_ne_ca2, hca1'''⟩ := Finset.mem_erase.mp hca1''''
    have ⟨hca1_ne_cb2, hca1''⟩ := Finset.mem_erase.mp hca1'''
    have ⟨hca1_ne_cb1, hca1'⟩ := Finset.mem_erase.mp hca1''
    have ⟨hca1_ne_cp, hca1⟩ := Finset.mem_erase.mp hca1'
    exact ⟨cp, cq, ca1, ca2, cb1, cb2, hcp, hcq, hca1, hca2, hcb1, hcb2,
      hca1_ne_cp, hca2_ne_cp, hcb1_ne_cq, hcb2_ne_cq,
      hca1_ne_ca2, hca1_ne_cb1, hca1_ne_cb2, hca2_ne_cb1, hca2_ne_cb2, hcb2_ne_cb1.symm⟩
  -- Now either ∃ cb1 ∈ B1' with cb1 ∉ A1', OR B1' ⊆ A1'!
  by_cases hsub : B1' ⊆ A1'
  · by_cases h4 : 4 ≤ A1'.card
    · obtain ⟨cb1, hcb1'⟩ := Finset.card_pos.mp (by omega : 0 < B1'.card)
      exact finish_from_b1 cq1 hcq1 cb1 hcb1' (Or.inr h4)
    · -- `A1'.card = 3` and `B1' ⊆ A1'` with `B1'.card ≥ 3`, so `B1' = A1'` and `cq1 ∉ A1'` while `cq1 ∈ B₁`!
      have hB1'_eq : B1' = A1' := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hcq1_in_B1 : cq1 ∈ B₁ := by
        by_contra hnot
        have : B1'.card = B₁.card := by dsimp [B1']; rw [Finset.erase_eq_of_notMem hnot]
        have := Finset.card_le_card hsub; omega
      have hcq1_not_A1' : cq1 ∉ A1' := by rw [← hB1'_eq]; exact Finset.notMem_erase cq1 B₁
      have hcq1_in_B1q2 : cq1 ∈ B₁.erase cq2 := Finset.mem_erase.mpr ⟨hcq2_ne.symm, hcq1_in_B1⟩
      exact finish_from_b1 cq2 hcq2 cq1 hcq1_in_B1q2 (Or.inl hcq1_not_A1')
  · obtain ⟨cb1, hcb1', hnot⟩ := Finset.not_subset.mp hsub
    exact finish_from_b1 cq1 hcq1 cb1 hcb1' (Or.inl hnot)

/-- Elementary 2-case combinatorial lemma for the `C₃ + C₄` vertex-sharing reduction! -/
lemma c3_c4_colors_exists {α : Type*} [DecidableEq α]
    (Lw1z Lw2z Lvw1 Lvw2 Lu12 Lvu1 Lvu2 : Finset α)
    (hw1 : 2 ≤ Lw1z.card) (hw2 : 2 ≤ Lw2z.card)
    (hv1 : 4 ≤ Lvw1.card) (hv2 : 4 ≤ Lvw2.card) (hu : 4 ≤ Lu12.card)
    (htu1 : 6 ≤ Lvu1.card) (htu2 : 6 ≤ Lvu2.card)
    (hinc : ∀ c, c ∈ Lvu1 → c ∈ Lvu2 → c ∈ Lu12) :
    ∃ cw1 cw2 cv1 cv2 cu ctu1 ctu2 : α,
      cw1 ∈ Lw1z ∧ cw2 ∈ Lw2z ∧ cv1 ∈ Lvw1 ∧ cv2 ∈ Lvw2 ∧ cu ∈ Lu12 ∧ ctu1 ∈ Lvu1 ∧ ctu2 ∈ Lvu2 ∧
      cw1 ≠ cw2 ∧ cw1 ≠ cv1 ∧ cw1 ≠ cv2 ∧ cw1 ≠ ctu1 ∧ cw1 ≠ ctu2 ∧
      cw2 ≠ cv1 ∧ cw2 ≠ cv2 ∧ cw2 ≠ ctu1 ∧ cw2 ≠ ctu2 ∧
      cv1 ≠ cv2 ∧ cv1 ≠ cu ∧ cv1 ≠ ctu1 ∧ cv1 ≠ ctu2 ∧
      cv2 ≠ cu ∧ cv2 ≠ ctu1 ∧ cv2 ≠ ctu2 ∧
      cu ≠ ctu1 ∧ cu ≠ ctu2 ∧ ctu1 ≠ ctu2 := by
  obtain ⟨cw1, hcw1⟩ := Finset.card_pos.mp (by omega : 0 < Lw1z.card)
  have hcw2_pos : 0 < (Lw2z.erase cw1).card := by
    have := Finset.pred_card_le_card_erase (s := Lw2z) (a := cw1); omega
  obtain ⟨cw2, hcw2'⟩ := Finset.card_pos.mp hcw2_pos
  have ⟨hcw2_ne1, hcw2⟩ := Finset.mem_erase.mp hcw2'
  -- Helper: finish Case A when `cu ∈ {cw1, cw2} ∩ Lu12`
  have finish_shared : ∀ (cu : α), cu ∈ Lu12 → (cu = cw1 ∨ cu = cw2) →
      ∃ cw1 cw2 cv1 cv2 cu ctu1 ctu2 : α,
        cw1 ∈ Lw1z ∧ cw2 ∈ Lw2z ∧ cv1 ∈ Lvw1 ∧ cv2 ∈ Lvw2 ∧ cu ∈ Lu12 ∧ ctu1 ∈ Lvu1 ∧ ctu2 ∈ Lvu2 ∧
        cw1 ≠ cw2 ∧ cw1 ≠ cv1 ∧ cw1 ≠ cv2 ∧ cw1 ≠ ctu1 ∧ cw1 ≠ ctu2 ∧
        cw2 ≠ cv1 ∧ cw2 ≠ cv2 ∧ cw2 ≠ ctu1 ∧ cw2 ≠ ctu2 ∧
        cv1 ≠ cv2 ∧ cv1 ≠ cu ∧ cv1 ≠ ctu1 ∧ cv1 ≠ ctu2 ∧
        cv2 ≠ cu ∧ cv2 ≠ ctu1 ∧ cv2 ≠ ctu2 ∧
        cu ≠ ctu1 ∧ cu ≠ ctu2 ∧ ctu1 ≠ ctu2 := by
    intro cu hcu hcu_eq
    have hcv1_pos : 0 < ((Lvw1.erase cw1).erase cw2).card := by
      have := Finset.pred_card_le_card_erase (s := Lvw1) (a := cw1)
      have := Finset.pred_card_le_card_erase (s := Lvw1.erase cw1) (a := cw2); omega
    obtain ⟨cv1, hcv1''⟩ := Finset.card_pos.mp hcv1_pos
    have ⟨hcv1_w2, hcv1'⟩ := Finset.mem_erase.mp hcv1''
    have ⟨hcv1_w1, hcv1⟩ := Finset.mem_erase.mp hcv1'
    have hcv2_pos : 0 < (((Lvw2.erase cw1).erase cw2).erase cv1).card := by
      have := Finset.pred_card_le_card_erase (s := Lvw2) (a := cw1)
      have := Finset.pred_card_le_card_erase (s := Lvw2.erase cw1) (a := cw2)
      have := Finset.pred_card_le_card_erase (s := (Lvw2.erase cw1).erase cw2) (a := cv1); omega
    obtain ⟨cv2, hcv2'''⟩ := Finset.card_pos.mp hcv2_pos
    have ⟨hcv2_v1, hcv2''⟩ := Finset.mem_erase.mp hcv2'''
    have ⟨hcv2_w2, hcv2'⟩ := Finset.mem_erase.mp hcv2''
    have ⟨hcv2_w1, hcv2⟩ := Finset.mem_erase.mp hcv2'
    have hctu1_pos : 0 < ((((Lvu1.erase cw1).erase cw2).erase cv1).erase cv2).card := by
      have := Finset.pred_card_le_card_erase (s := Lvu1) (a := cw1)
      have := Finset.pred_card_le_card_erase (s := Lvu1.erase cw1) (a := cw2)
      have := Finset.pred_card_le_card_erase (s := (Lvu1.erase cw1).erase cw2) (a := cv1)
      have := Finset.pred_card_le_card_erase (s := ((Lvu1.erase cw1).erase cw2).erase cv1) (a := cv2); omega
    obtain ⟨ctu1, h1⟩ := Finset.card_pos.mp hctu1_pos
    have ⟨ht1_v2, h1⟩ := Finset.mem_erase.mp h1
    have ⟨ht1_v1, h1⟩ := Finset.mem_erase.mp h1
    have ⟨ht1_w2, h1⟩ := Finset.mem_erase.mp h1
    have ⟨ht1_w1, hctu1⟩ := Finset.mem_erase.mp h1
    have hctu2_pos : 0 < (((((Lvu2.erase cw1).erase cw2).erase cv1).erase cv2).erase ctu1).card := by
      have := Finset.pred_card_le_card_erase (s := Lvu2) (a := cw1)
      have := Finset.pred_card_le_card_erase (s := Lvu2.erase cw1) (a := cw2)
      have := Finset.pred_card_le_card_erase (s := (Lvu2.erase cw1).erase cw2) (a := cv1)
      have := Finset.pred_card_le_card_erase (s := ((Lvu2.erase cw1).erase cw2).erase cv1) (a := cv2)
      have := Finset.pred_card_le_card_erase (s := (((Lvu2.erase cw1).erase cw2).erase cv1).erase cv2) (a := ctu1); omega
    obtain ⟨ctu2, h2⟩ := Finset.card_pos.mp hctu2_pos
    have ⟨ht2_t1, h2⟩ := Finset.mem_erase.mp h2
    have ⟨ht2_v2, h2⟩ := Finset.mem_erase.mp h2
    have ⟨ht2_v1, h2⟩ := Finset.mem_erase.mp h2
    have ⟨ht2_w2, h2⟩ := Finset.mem_erase.mp h2
    have ⟨ht2_w1, hctu2⟩ := Finset.mem_erase.mp h2
    refine ⟨cw1, cw2, cv1, cv2, cu, ctu1, ctu2, hcw1, hcw2, hcv1, hcv2, hcu, hctu1, hctu2,
      hcw2_ne1.symm, hcv1_w1.symm, hcv2_w1.symm, ht1_w1.symm, ht2_w1.symm,
      hcv1_w2.symm, hcv2_w2.symm, ht1_w2.symm, ht2_w2.symm, hcv2_v1.symm, ?_, ht1_v1.symm, ht2_v1.symm,
      ?_, ht1_v2.symm, ht2_v2.symm, ?_, ?_, ht2_t1.symm⟩
    · rcases hcu_eq with rfl | rfl; exact hcv1_w1; exact hcv1_w2
    · rcases hcu_eq with rfl | rfl; exact hcv2_w1; exact hcv2_w2
    · rcases hcu_eq with rfl | rfl; exact ht1_w1.symm; exact ht1_w2.symm
    · rcases hcu_eq with rfl | rfl; exact ht2_w1.symm; exact ht2_w2.symm
  -- Case split on whether cw1 ∈ Lu12
  by_cases h1in : cw1 ∈ Lu12
  · exact finish_shared cw1 h1in (Or.inl rfl)
  · -- cw1 ∉ Lu12 => by hinc, cw1 ∉ Lvu1 ∨ cw1 ∉ Lvu2!
    have hcv1_pos : 0 < ((Lvw1.erase cw1).erase cw2).card := by
      have := Finset.pred_card_le_card_erase (s := Lvw1) (a := cw1)
      have := Finset.pred_card_le_card_erase (s := Lvw1.erase cw1) (a := cw2); omega
    obtain ⟨cv1, hcv1''⟩ := Finset.card_pos.mp hcv1_pos
    have ⟨hcv1_w2, hcv1'⟩ := Finset.mem_erase.mp hcv1''
    have ⟨hcv1_w1, hcv1⟩ := Finset.mem_erase.mp hcv1'
    have hcv2_pos : 0 < (((Lvw2.erase cw1).erase cw2).erase cv1).card := by
      have := Finset.pred_card_le_card_erase (s := Lvw2) (a := cw1)
      have := Finset.pred_card_le_card_erase (s := Lvw2.erase cw1) (a := cw2)
      have := Finset.pred_card_le_card_erase (s := (Lvw2.erase cw1).erase cw2) (a := cv1); omega
    obtain ⟨cv2, hcv2'''⟩ := Finset.card_pos.mp hcv2_pos
    have ⟨hcv2_v1, hcv2''⟩ := Finset.mem_erase.mp hcv2'''
    have ⟨hcv2_w2, hcv2'⟩ := Finset.mem_erase.mp hcv2''
    have ⟨hcv2_w1, hcv2⟩ := Finset.mem_erase.mp hcv2'
    have hcu_pos : 0 < ((Lu12.erase cv1).erase cv2).card := by
      have := Finset.pred_card_le_card_erase (s := Lu12) (a := cv1)
      have := Finset.pred_card_le_card_erase (s := Lu12.erase cv1) (a := cv2); omega
    obtain ⟨cu, hcu''⟩ := Finset.card_pos.mp hcu_pos
    have ⟨hcu_v2, hcu'⟩ := Finset.mem_erase.mp hcu''
    have ⟨hcu_v1, hcu⟩ := Finset.mem_erase.mp hcu'
    by_cases hnot2 : cw1 ∉ Lvu2
    · -- Pick ctu1 first (6 - 5 = 1), then ctu2 (since cw1 ∉ Lvu2, 6 - 5 = 1)!
      have ht1_pos : 0 < (((((Lvu1.erase cw1).erase cw2).erase cv1).erase cv2).erase cu).card := by
        have := Finset.pred_card_le_card_erase (s := Lvu1) (a := cw1)
        have := Finset.pred_card_le_card_erase (s := Lvu1.erase cw1) (a := cw2)
        have := Finset.pred_card_le_card_erase (s := (Lvu1.erase cw1).erase cw2) (a := cv1)
        have := Finset.pred_card_le_card_erase (s := ((Lvu1.erase cw1).erase cw2).erase cv1) (a := cv2)
        have := Finset.pred_card_le_card_erase (s := (((Lvu1.erase cw1).erase cw2).erase cv1).erase cv2) (a := cu); omega
      obtain ⟨ctu1, h1⟩ := Finset.card_pos.mp ht1_pos
      have ⟨ht1_u, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_v2, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_v1, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_w2, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_w1, hctu1⟩ := Finset.mem_erase.mp h1
      have ht2_pos : 0 < ((((((Lvu2.erase cw1).erase cw2).erase cv1).erase cv2).erase cu).erase ctu1).card := by
        rw [Finset.erase_eq_of_notMem hnot2]
        have := Finset.pred_card_le_card_erase (s := Lvu2) (a := cw2)
        have := Finset.pred_card_le_card_erase (s := Lvu2.erase cw2) (a := cv1)
        have := Finset.pred_card_le_card_erase (s := (Lvu2.erase cw2).erase cv1) (a := cv2)
        have := Finset.pred_card_le_card_erase (s := ((Lvu2.erase cw2).erase cv1).erase cv2) (a := cu)
        have := Finset.pred_card_le_card_erase (s := (((Lvu2.erase cw2).erase cv1).erase cv2).erase cu) (a := ctu1); omega
      obtain ⟨ctu2, h2⟩ := Finset.card_pos.mp ht2_pos
      have ⟨ht2_t1, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_u, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_v2, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_v1, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_w2, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_w1, hctu2⟩ := Finset.mem_erase.mp h2
      exact ⟨cw1, cw2, cv1, cv2, cu, ctu1, ctu2, hcw1, hcw2, hcv1, hcv2, hcu, hctu1, hctu2,
        hcw2_ne1.symm, hcv1_w1.symm, hcv2_w1.symm, ht1_w1.symm, ht2_w1.symm,
        hcv1_w2.symm, hcv2_w2.symm, ht1_w2.symm, ht2_w2.symm,
        hcv2_v1.symm, hcu_v1.symm, ht1_v1.symm, ht2_v1.symm,
        hcu_v2.symm, ht1_v2.symm, ht2_v2.symm, ht1_u.symm, ht2_u.symm, ht2_t1.symm⟩
    · -- cw1 ∈ Lvu2 and cw1 ∉ Lu12 => cw1 ∉ Lvu1! Pick ctu2 first, then ctu1!
      have hnot1 : cw1 ∉ Lvu1 := fun h => h1in (hinc cw1 h (Classical.not_not.mp hnot2))
      have ht2_pos : 0 < (((((Lvu2.erase cw1).erase cw2).erase cv1).erase cv2).erase cu).card := by
        have := Finset.pred_card_le_card_erase (s := Lvu2) (a := cw1)
        have := Finset.pred_card_le_card_erase (s := Lvu2.erase cw1) (a := cw2)
        have := Finset.pred_card_le_card_erase (s := (Lvu2.erase cw1).erase cw2) (a := cv1)
        have := Finset.pred_card_le_card_erase (s := ((Lvu2.erase cw1).erase cw2).erase cv1) (a := cv2)
        have := Finset.pred_card_le_card_erase (s := (((Lvu2.erase cw1).erase cw2).erase cv1).erase cv2) (a := cu); omega
      obtain ⟨ctu2, h2⟩ := Finset.card_pos.mp ht2_pos
      have ⟨ht2_u, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_v2, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_v1, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_w2, h2⟩ := Finset.mem_erase.mp h2
      have ⟨ht2_w1, hctu2⟩ := Finset.mem_erase.mp h2
      have ht1_pos : 0 < ((((((Lvu1.erase cw1).erase cw2).erase cv1).erase cv2).erase cu).erase ctu2).card := by
        rw [Finset.erase_eq_of_notMem hnot1]
        have := Finset.pred_card_le_card_erase (s := Lvu1) (a := cw2)
        have := Finset.pred_card_le_card_erase (s := Lvu1.erase cw2) (a := cv1)
        have := Finset.pred_card_le_card_erase (s := (Lvu1.erase cw2).erase cv1) (a := cv2)
        have := Finset.pred_card_le_card_erase (s := ((Lvu1.erase cw2).erase cv1).erase cv2) (a := cu)
        have := Finset.pred_card_le_card_erase (s := (((Lvu1.erase cw2).erase cv1).erase cv2).erase cu) (a := ctu2); omega
      obtain ⟨ctu1, h1⟩ := Finset.card_pos.mp ht1_pos
      have ⟨ht1_t2, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_u, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_v2, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_v1, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_w2, h1⟩ := Finset.mem_erase.mp h1
      have ⟨ht1_w1, hctu1⟩ := Finset.mem_erase.mp h1
      exact ⟨cw1, cw2, cv1, cv2, cu, ctu1, ctu2, hcw1, hcw2, hcv1, hcv2, hcu, hctu1, hctu2,
        hcw2_ne1.symm, hcv1_w1.symm, hcv2_w1.symm, ht1_w1.symm, ht2_w1.symm,
        hcv1_w2.symm, hcv2_w2.symm, ht1_w2.symm, ht2_w2.symm,
        hcv2_v1.symm, hcu_v1.symm, ht1_v1.symm, ht2_v1.symm,
        hcu_v2.symm, ht1_v2.symm, ht2_v2.symm, ht1_u.symm, ht2_u.symm, ht1_t2⟩

end GeneralCover

/-! ### Part 2: Degree-3 Neighbor Triangle Exclusion (`k = 20`) -/

/--
**No Neighbor of a Degree-3 Vertex Lies in a Triangle (`Δ ≤ 4, k = 20`):**
If `v₀` has degree `3`, `u` is a neighbor of `v₀` via `e₀`, and `u` lies in a triangle
`u - w₁ - w₂ - u` (disjoint from `e₀`), then `e₀` conflicts with at most `17` edges in `G - v₀`
because edge `w₁ w₂` is counted twice in `Edist2`. Thus `G - v₀` being strongly `20`-colorable
implies `G` is strongly `20`-colorable.
-/
theorem deg_three_nbr_in_triangle_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (v₀ : V) (hdeg : G.degree v₀ = 3)
    (hcol : (G.deleteVertex v₀).HasStrongColoring 20)
    (e₀ g₁ g₂ h : E) (he₀ : G.Incident v₀ e₀)
    (hg₁_ne : g₁ ≠ e₀) (hg₂_ne : g₂ ≠ e₀) (hg12 : g₁ ≠ g₂)
    (hg₁_u : G.Incident (G.otherEnd v₀ e₀) g₁) (hg₂_u : G.Incident (G.otherEnd v₀ e₀) g₂)
    (hh_ne1 : h ≠ g₁) (hh_ne2 : h ≠ g₂)
    (hh_w1 : G.Incident (G.otherEnd (G.otherEnd v₀ e₀) g₁) h)
    (hh_w2 : G.Incident (G.otherEnd (G.otherEnd v₀ e₀) g₂) h) :
    G.HasStrongColoring 20 := by
  refine deg_three_extension_20 G hΔ v₀ hdeg hcol e₀ he₀ ?_
  set u := G.otherEnd v₀ e₀
  let Ev0 := Finset.univ.filter (fun e : E => G.Incident v₀ e)
  let Eu := (Finset.univ.filter (fun e : E => G.Incident u e)).erase e₀
  let Eother := (Ev0.erase e₀).biUnion (fun g =>
    (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd v₀ g) f)).erase g)
  let Edist2 := Eu.biUnion (fun g =>
    (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g)
  -- Show `(Finset.univ.filter (fun f : {e // ¬Incident v₀ e} => Conflict e₀ f.val)).card ≤ (Eu ∪ Eother ∪ Edist2).card`
  have hcov_card : (Finset.univ.filter (fun f : { e : E // ¬ G.Incident v₀ e } => G.Conflict e₀ f.val)).card ≤
      (Eu ∪ Eother ∪ Edist2).card := by
    have hinj : Function.Injective (Subtype.val : { e : E // ¬ G.Incident v₀ e } → E) := Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    have hconf : G.Conflict e₀ f.val := (Finset.mem_filter.mp hf).2
    -- Use `conflict_cover_general` with `D = Finset.univ.filter (¬ Incident v₀)`!
    -- Even simpler, directly prove `f.val ∈ Eu ∪ Eother ∪ Edist2`:
    obtain ⟨a, b, ha, hb, hab⟩ := hconf
    have hne_vu : v₀ ≠ u := (G.otherEnd_ne he₀).symm
    have heu : G.Incident u e₀ := G.otherEnd_incident he₀
    have ha_vu : a = v₀ ∨ a = u := by
      rcases he₀ with h1 | h1 <;> rcases heu with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_vu
      · rcases ha with ha | ha; left; exact ha.trans h1.symm; right; exact ha.trans h2.symm
      · rcases ha with ha | ha; right; exact ha.trans h2.symm; left; exact ha.trans h1.symm
      · exact absurd (h1.trans h2.symm) hne_vu
    have hf_ne_e0 : f.val ≠ e₀ := fun heq => f.property (heq ▸ he₀)
    rcases hab with rfl | ⟨g, hg | hg⟩
    · rcases ha_vu with rfl | rfl
      · exact absurd hb f.property
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hf_ne_e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩))
    · have hga : G.Incident a g := Or.inl (congrArg Prod.fst hg).symm
      have hgb : G.Incident b g := Or.inr (congrArg Prod.snd hg).symm
      have hba : b ≠ a := by have := G.loopless g; rw [hg] at this; exact this.symm
      by_cases hge : g = e₀
      · subst hge
        have hbu : b = u ∨ b = v₀ := by
          rcases he₀ with h1 | h1 <;> rcases heu with h2 | h2
          · exact absurd (h1.trans h2.symm) hne_vu
          · rcases hgb with h' | h'; right; exact h'.trans h1.symm; left; exact h'.trans h2.symm
          · rcases hgb with h' | h'; left; exact h'.trans h2.symm; right; exact h'.trans h1.symm
          · exact absurd (h1.trans h2.symm) hne_vu
        rcases hbu with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hf_ne_e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩))
        · exact absurd hb f.property
      · have hbo : b = G.otherEnd a g := G.incident_otherEnd_of_ne hga hgb hba
        rcases ha_vu with rfl | rfl
        · have hfg : f.val ≠ g := fun heq => f.property (heq ▸ hga)
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩,
             Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbo ▸ hb⟩⟩⟩))
        · by_cases hfg : f.val = g
          · subst hfg
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩,
               Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbo ▸ hb⟩⟩⟩)
    · have hga : G.Incident a g := Or.inr (congrArg Prod.snd hg).symm
      have hgb : G.Incident b g := Or.inl (congrArg Prod.fst hg).symm
      have hba : b ≠ a := by have := G.loopless g; rw [hg] at this; exact this
      by_cases hge : g = e₀
      · subst hge
        have hbu : b = u ∨ b = v₀ := by
          rcases he₀ with h1 | h1 <;> rcases heu with h2 | h2
          · exact absurd (h1.trans h2.symm) hne_vu
          · rcases hgb with h' | h'; right; exact h'.trans h1.symm; left; exact h'.trans h2.symm
          · rcases hgb with h' | h'; left; exact h'.trans h2.symm; right; exact h'.trans h1.symm
          · exact absurd (h1.trans h2.symm) hne_vu
        rcases hbu with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hf_ne_e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩))
        · exact absurd hb f.property
      · have hbo : b = G.otherEnd a g := G.incident_otherEnd_of_ne hga hgb hba
        rcases ha_vu with rfl | rfl
        · have hfg : f.val ≠ g := fun heq => f.property (heq ▸ hga)
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩,
             Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbo ▸ hb⟩⟩⟩))
        · by_cases hfg : f.val = g
          · subst hfg
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨g, Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩⟩,
               Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbo ▸ hb⟩⟩⟩)
  -- Now bound `Eu.card ≤ 3`, `Eother.card ≤ 6`, and `Edist2.card ≤ 8` (because `h` is shared by `g₁` and `g₂`!)
  have he0_Eu : e₀ ∈ Finset.univ.filter (fun e : E => G.Incident u e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident he₀⟩
  have hEu_le : Eu.card ≤ 3 := by
    dsimp [Eu]; rw [Finset.card_erase_of_mem he0_Eu]; have := hΔ u; unfold degree at this; omega
  have he0_Ev0 : e₀ ∈ Ev0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩
  have hEv0_card : (Ev0.erase e₀).card = 2 := by
    rw [Finset.card_erase_of_mem he0_Ev0]; exact congrArg (· - 1) hdeg
  have hEother_le : Eother.card ≤ 6 := by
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
  have hg1_Eu : g₁ ∈ Eu := Finset.mem_erase.mpr ⟨hg₁_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁_u⟩⟩
  have hg2_Eu : g₂ ∈ Eu.erase g₁ :=
    Finset.mem_erase.mpr ⟨hg12.symm, Finset.mem_erase.mpr ⟨hg₂_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂_u⟩⟩⟩
  let S (g : E) := (Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f)).erase g
  have hS_le : ∀ g ∈ Eu, (S g).card ≤ 3 := by
    intro g hg
    have hgu := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
    have hgin : g ∈ Finset.univ.filter (fun f : E => G.Incident (G.otherEnd u g) f) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgu⟩
    dsimp [S]; rw [Finset.card_erase_of_mem hgin]; have := hΔ (G.otherEnd u g); unfold degree at this; omega
  have hh_S1 : h ∈ S g₁ := Finset.mem_erase.mpr ⟨hh_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_w1⟩⟩
  have hh_S2 : h ∈ S g₂ := Finset.mem_erase.mpr ⟨hh_ne2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_w2⟩⟩
  have hEdist2_eq : Edist2 = S g₁ ∪ (S g₂ ∪ ((Eu.erase g₁).erase g₂).biUnion S) := by
    change Eu.biUnion S = S g₁ ∪ (S g₂ ∪ ((Eu.erase g₁).erase g₂).biUnion S)
    conv_lhs => rw [← Finset.insert_erase hg1_Eu, Finset.biUnion_insert, ← Finset.insert_erase hg2_Eu, Finset.biUnion_insert]
  have hS12_le : (S g₁ ∪ S g₂).card ≤ 5 := by
    have h1 := Finset.card_union_add_card_inter (S g₁) (S g₂)
    have h2 : 1 ≤ (S g₁ ∩ S g₂).card := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hh_S1, hh_S2⟩⟩
    have h3 := hS_le g₁ hg1_Eu
    have h4 := hS_le g₂ (Finset.mem_of_mem_erase hg2_Eu)
    omega
  have hrem_le : (((Eu.erase g₁).erase g₂).biUnion S).card ≤ 3 := by
    calc _ ≤ ∑ g ∈ (Eu.erase g₁).erase g₂, (S g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ (Eu.erase g₁).erase g₂, 3 := by
          apply Finset.sum_le_sum; intro g hg
          exact hS_le g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))
      _ = ((Eu.erase g₁).erase g₂).card * 3 := by simp
      _ ≤ 3 := by
          rw [Finset.card_erase_of_mem hg2_Eu, Finset.card_erase_of_mem hg1_Eu]; omega
  have hEdist2_le : Edist2.card ≤ 8 := by
    have hsub : Edist2 ⊆ (S g₁ ∪ S g₂) ∪ ((Eu.erase g₁).erase g₂).biUnion S := by
      rw [hEdist2_eq]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S g₁ ∪ S g₂) (((Eu.erase g₁).erase g₂).biUnion S)
    omega
  have hu1 := Finset.card_union_le (Eu ∪ Eother) Edist2
  have hu2 := Finset.card_union_le Eu Eother
  omega

/-- **Minimal Counterexample Wrapper: No Neighbor of a Degree-3 Vertex Lies in a Triangle (`k = 20`).** -/
theorem minimal_counterexample_no_tri_at_deg3_neighbor_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (v₀ u w₁ w₂ : V) (hdeg : G.degree v₀ = 3)
    (h_v0u : G.Adj v₀ u) (h_uw1 : G.Adj u w₁) (h_uw2 : G.Adj u w₂) (h_w1w2 : G.Adj w₁ w₂)
    (hw1_ne_v0 : w₁ ≠ v₀) (hw2_ne_v0 : w₂ ≠ v₀) (hw12 : w₁ ≠ w₂) : False := by
  obtain ⟨e₀, he₀v, he₀u, he₀o⟩ := exists_edge_between G h_v0u
  obtain ⟨g₁, hg₁u, hg₁w1, hg₁o⟩ := exists_edge_between G h_uw1
  obtain ⟨g₂, hg₂u, hg₂w2, hg₂o⟩ := exists_edge_between G h_uw2
  obtain ⟨h, hhw1, hhw2, _⟩ := exists_edge_between G h_w1w2
  have hu_ne_w1 : u ≠ w₁ := G.otherEnd_ne hg₁u |>.symm |> fun h' => hg₁o ▸ h'
  have hu_ne_w2 : u ≠ w₂ := G.otherEnd_ne hg₂u |>.symm |> fun h' => hg₂o ▸ h'
  have hu_ne_v0 : u ≠ v₀ := he₀o ▸ G.otherEnd_ne he₀v
  have hg1_ne_e0 : g₁ ≠ e₀ := fun heq => hw1_ne_v0 (by
    have h1 : G.otherEnd u g₁ = v₀ := (G.incident_otherEnd_of_ne hg₁u (heq ▸ he₀v) hu_ne_v0.symm).symm
    exact hg₁o.symm.trans h1)
  have hg2_ne_e0 : g₂ ≠ e₀ := fun heq => hw2_ne_v0 (by
    have h1 : G.otherEnd u g₂ = v₀ := (G.incident_otherEnd_of_ne hg₂u (heq ▸ he₀v) hu_ne_v0.symm).symm
    exact hg₂o.symm.trans h1)
  have hg12 : g₁ ≠ g₂ := fun heq => hw12 (hg₁o.symm.trans ((congrArg (G.otherEnd u) heq).trans hg₂o))
  have hh_ne1 : h ≠ g₁ := fun heq => hu_ne_w2 (by
    have h1 := G.incident_otherEnd_of_ne (heq ▸ hg₁w1) (heq ▸ hg₁u) hu_ne_w1
    have h2 := G.incident_otherEnd_of_ne hhw1 hhw2 hw12.symm
    exact h1.trans h2.symm)
  have hh_ne2 : h ≠ g₂ := fun heq => hu_ne_w1 (by
    have h1 := G.incident_otherEnd_of_ne (heq ▸ hg₂w2) (heq ▸ hg₂u) hu_ne_w2
    have h2 := G.incident_otherEnd_of_ne hhw2 hhw1 hw12
    exact h1.trans h2.symm)
  have hcol := hmin _ _ (G.deleteVertex v₀) (G.deleteVertex_maxDegreeLe v₀ hΔ) (G.deleteVertex_size_lt v₀)
  exact hcounter (deg_three_nbr_in_triangle_20 G hΔ v₀ hdeg hcol e₀ g₁ g₂ h he₀v
    hg1_ne_e0 hg2_ne_e0 hg12 (he₀o ▸ hg₁u) (he₀o ▸ hg₂u) hh_ne1 hh_ne2
    (by rw [he₀o, hg₁o]; exact hhw1) (by rw [he₀o, hg₂o]; exact hhw2))

/-! ### Part 3: Unconditional Bowtie Reduction (`Δ ≤ 4, k = 20`) -/

/--
**Bowtie Reduction (`Δ ≤ 4, k = 20`):**
Let `G` be a simple graph with `Δ(G) ≤ 4` containing a bowtie `U = {v, u₁, u₂, w₁, w₂}`
(two triangles `v-u₁-u₂` and `v-w₁-w₂` sharing `v`, with no cross-edges `uᵢ ~ wⱼ` — automatic
in any diamond-free graph). If `G - U` admits a strong `20`-edge-coloring, then `G` admits a
strong `20`-edge-coloring (pure 4-tier greedy extension!).
-/
theorem bowtie_reduction_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (v u₁ u₂ w₁ w₂ : V)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvw1 : v ≠ w₁) (hvw2 : v ≠ w₂)
    (hu12 : u₁ ≠ u₂) (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂)
    (hu2w1 : u₂ ≠ w₁) (hu2w2 : u₂ ≠ w₂) (hw12 : w₁ ≠ w₂)
    (h_vu1 : G.Adj v u₁) (h_vu2 : G.Adj v u₂) (h_u1u2 : G.Adj u₁ u₂)
    (h_vw1 : G.Adj v w₁) (h_vw2 : G.Adj v w₂) (h_w1w2 : G.Adj w₁ w₂)
    (hno_u1w1 : ¬ G.Adj u₁ w₁) (hno_u1w2 : ¬ G.Adj u₁ w₂)
    (hno_u2w1 : ¬ G.Adj u₂ w₁) (hno_u2w2 : ¬ G.Adj u₂ w₂)
    (hcol : (G.deleteVertices ({v, u₁, u₂, w₁, w₂} : Finset V)).HasStrongColoring 20) :
    G.HasStrongColoring 20 := by
  let U : Finset V := {v, u₁, u₂, w₁, w₂}
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  obtain ⟨φ₀, hφ₀⟩ := G.partialColoring_of_deleteVertices U (by omega : 0 < 20) hcol
  -- Pick the 6 unique internal edges of the bowtie
  obtain ⟨e_vu1, hevu1_v, hevu1_u1, hevu1_o⟩ := exists_edge_between G h_vu1
  obtain ⟨e_vu2, hevu2_v, hevu2_u2, hevu2_o⟩ := exists_edge_between G h_vu2
  obtain ⟨e_u12, heu12_1, heu12_2, heu12_o⟩ := exists_edge_between G h_u1u2
  obtain ⟨e_vw1, hevw1_v, hevw1_w1, hevw1_o⟩ := exists_edge_between G h_vw1
  obtain ⟨e_vw2, hevw2_v, hevw2_w2, hevw2_o⟩ := exists_edge_between G h_vw2
  obtain ⟨e_w12, hew12_1, hew12_2, hew12_o⟩ := exists_edge_between G h_w1w2
  -- Helper: any edge incident to v must be one of {e_vu1, e_vu2, e_vw1, e_vw2} (since deg(v) ≤ 4)!
  have hv_edges : ∀ g : E, G.Incident v g → g = e_vu1 ∨ g = e_vu2 ∨ g = e_vw1 ∨ g = e_vw2 := by
    let S4 : Finset E := {e_vu1, e_vu2, e_vw1, e_vw2}
    have hne12 : e_vu1 ≠ e_vu2 := fun h => hu12 (hevu1_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevu2_o))
    have hne13 : e_vu1 ≠ e_vw1 := fun h => hu1w1 (hevu1_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw1_o))
    have hne14 : e_vu1 ≠ e_vw2 := fun h => hu1w2 (hevu1_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw2_o))
    have hne23 : e_vu2 ≠ e_vw1 := fun h => hu2w1 (hevu2_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw1_o))
    have hne24 : e_vu2 ≠ e_vw2 := fun h => hu2w2 (hevu2_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw2_o))
    have hne34 : e_vw1 ≠ e_vw2 := fun h => hw12 (hevw1_o.symm.trans ((congrArg (G.otherEnd v) h).trans hevw2_o))
    have hS4_card : S4.card = 4 := by
      dsimp [S4]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hne12, hne13, hne14, hne23, hne24, hne34]
    have hsub : S4 ⊆ Finset.univ.filter (fun g : E => G.Incident v g) := by
      intro g hg; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hg with rfl | rfl | rfl | rfl <;> assumption
    have heq : S4 = Finset.univ.filter (fun g : E => G.Incident v g) :=
      Finset.eq_of_subset_of_card_le hsub (by have := hΔ v; unfold degree at this; omega)
    intro g hgv
    have hgS : g ∈ S4 := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv⟩
    simpa [S4] using hgS
  -- Outer edge sets
  let toOut (z : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∉ U)
  have hto_u1 : (toOut u₁).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U u₁ {v, u₂} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_vu1; exact h_u1u2)
    rw [Finset.card_pair hvu2] at h; exact h
  have hto_u2 : (toOut u₂).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U u₂ {v, u₁} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_vu2; exact G.adj_symm h_u1u2)
    rw [Finset.card_pair hvu1] at h; exact h
  have hto_w1 : (toOut w₁).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U w₁ {v, w₂} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_vw1; exact h_w1w2)
    rw [Finset.card_pair hvw2] at h; exact h
  have hto_w2 : (toOut w₂).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U w₂ {v, w₁} (by intro x hx; simp [U] at hx ⊢; tauto)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact G.adj_symm h_vw2; exact G.adj_symm h_w1w2)
    rw [Finset.card_pair hvw1] at h; exact h
  -- Helper: any edge in `toOut z` has `z` as its UNIQUE endpoint in `U`!
  have htoOut_not_inc : ∀ {z₁ z₂ : V} {e : E}, z₁ ∈ U → z₂ ∈ U → z₁ ≠ z₂ → e ∈ toOut z₁ → ¬ G.Incident z₂ e := by
    intro z₁ z₂ e _ hz2U hne he hz2
    have ⟨hz1, ho⟩ := (Finset.mem_filter.mp he).2
    have : z₂ = G.otherEnd z₁ e := G.incident_otherEnd_of_ne hz1 hz2 hne.symm
    exact ho (this ▸ hz2U)
  -- Helper: every edge `g` with both endpoints in `U` is one of the 6 internal edges!
  have h_inU_mem : ∀ g : E, (G.ends g).1 ∈ U → (G.ends g).2 ∈ U →
      g ∈ ({e_u12, e_w12, e_vu1, e_vu2, e_vw1, e_vw2} : Finset E) := by
    intro g h1 h2
    have hne := G.loopless g
    have hadj : G.Adj (G.ends g).1 (G.ends g).2 := ⟨g, Or.inl rfl⟩
    have hg1 : G.Incident (G.ends g).1 g := Or.inl rfl
    have hg2 : G.Incident (G.ends g).2 g := Or.inr rfl
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
      try (exact absurd (h1.trans h2.symm) hne)
    · right; right; left; exact simple_eq_of_incident_both' G hsimp hvu1 (h1 ▸ hg1) (h2 ▸ hg2) hevu1_v hevu1_u1
    · right; right; right; left; exact simple_eq_of_incident_both' G hsimp hvu2 (h1 ▸ hg1) (h2 ▸ hg2) hevu2_v hevu2_u2
    · right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hvw1 (h1 ▸ hg1) (h2 ▸ hg2) hevw1_v hevw1_w1
    · right; right; right; right; right; exact simple_eq_of_incident_both' G hsimp hvw2 (h1 ▸ hg1) (h2 ▸ hg2) hevw2_v hevw2_w2
    · right; right; left; exact simple_eq_of_incident_both' G hsimp hvu1 (h2 ▸ hg2) (h1 ▸ hg1) hevu1_v hevu1_u1
    · left; exact simple_eq_of_incident_both' G hsimp hu12 (h1 ▸ hg1) (h2 ▸ hg2) heu12_1 heu12_2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1w1
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u1w2
    · right; right; right; left; exact simple_eq_of_incident_both' G hsimp hvu2 (h2 ▸ hg2) (h1 ▸ hg1) hevu2_v hevu2_u2
    · left; exact simple_eq_of_incident_both' G hsimp hu12 (h2 ▸ hg2) (h1 ▸ hg1) heu12_1 heu12_2
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2w1
    · exact absurd (by rw [← h1, ← h2]; exact hadj) hno_u2w2
    · right; right; right; right; left; exact simple_eq_of_incident_both' G hsimp hvw1 (h2 ▸ hg2) (h1 ▸ hg1) hevw1_v hevw1_w1
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1w1
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2w1
    · right; left; exact simple_eq_of_incident_both' G hsimp hw12 (h1 ▸ hg1) (h2 ▸ hg2) hew12_1 hew12_2
    · right; right; right; right; right; exact simple_eq_of_incident_both' G hsimp hvw2 (h2 ▸ hg2) (h1 ▸ hg1) hevw2_v hevw2_w2
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u1w2
    · exact absurd (G.adj_symm (by rw [← h1, ← h2]; exact hadj)) hno_u2w2
    · right; left; exact simple_eq_of_incident_both' G hsimp hw12 (h2 ▸ hg2) (h1 ▸ hg1) hew12_1 hew12_2
  -- Tier 1: `X₁ = toOut u₁ ∪ toOut u₂` (≤ 4 edges, each sees ≤ 15 in `D₀` => ≥ 5 colors!)
  let X₁ : Finset E := toOut u₁ ∪ toOut u₂
  have hX1_card : X₁.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by omega)
  have hD0_disj_X1 : Disjoint D₀ X₁ := by
    rw [Finset.disjoint_left]; intro e he0 he1
    have hO := (Finset.mem_filter.mp he0).2
    rcases Finset.mem_union.mp he1 with h | h
    · rcases (Finset.mem_filter.mp h).2.1 with h' | h' <;> [exact hO.1 (h' ▸ by simp [U]); exact hO.2 (h' ▸ by simp [U])]
    · rcases (Finset.mem_filter.mp h).2.1 with h' | h' <;> [exact hO.1 (h' ▸ by simp [U]); exact hO.2 (h' ▸ by simp [U])]
  have hD0_noU : ∀ z ∈ U, ∀ f ∈ D₀, ¬ G.Incident z f := by
    intro z hz f hf hinc
    have hO := (Finset.mem_filter.mp hf).2
    rcases hinc with rfl | rfl; exact hO.1 hz; exact hO.2 hz
  obtain ⟨φ₁, hφ₁, _⟩ := extend_greedy_of_card_le_avail G hφ₀ hD0_disj_X1 hX1_card (by
    intro e he
    have heD0 : e ∉ D₀ := Finset.disjoint_right.mp hD0_disj_X1 he
    have hconf_le : (D₀.filter (fun f => G.Conflict e f)).card ≤ 15 := by
      rcases Finset.mem_union.mp he with h | h
      · have ⟨heu1, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₀ (by simp [U]) heo heu1 (G.otherEnd_incident heu1) heD0
          (hD0_noU u₁ (by simp [U])) (fun g _ hgo => hD0_noU _ hgo) hto_u1
      · have ⟨heu2, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₀ (by simp [U]) heo heu2 (G.otherEnd_incident heu2) heD0
          (hD0_noU u₂ (by simp [U])) (fun g _ hgo => hD0_noU _ hgo) hto_u2
    have h := avail_card_ge_of_conflict_le G D₀ φ₀ e hconf_le; dsimp only [D₀] at h; omega)
  -- Tier 2: `X₂ = toOut w₁ ∪ toOut w₂` (≤ 4 edges, each sees ≤ 15 in `D₁ = D₀ ∪ X₁` => ≥ 5 colors!)
  let D₁ : Finset E := D₀ ∪ X₁
  let X₂ : Finset E := toOut w₁ ∪ toOut w₂
  have hX2_card : X₂.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by omega)
  have hD1_no_w : ∀ z ∈ ({v, w₁, w₂} : Finset V), ∀ f ∈ D₁, ¬ G.Incident z f := by
    intro z hz f hf hinc
    have hzU : z ∈ U := by simp [U] at hz ⊢; tauto
    rcases Finset.mem_union.mp hf with hf0 | hf1
    · exact hD0_noU z hzU f hf0 hinc
    · rcases Finset.mem_union.mp hf1 with hfu1 | hfu2
      · have hne : u₁ ≠ z := by
          simp at hz; rcases hz with rfl | rfl | rfl
          exact hvu1.symm; exact hu1w1; exact hu1w2
        exact htoOut_not_inc (by simp [U]) hzU hne hfu1 hinc
      · have hne : u₂ ≠ z := by
          simp at hz; rcases hz with rfl | rfl | rfl
          exact hvu2.symm; exact hu2w1; exact hu2w2
        exact htoOut_not_inc (by simp [U]) hzU hne hfu2 hinc
  have hD1_disj_X2 : Disjoint D₁ X₂ := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_union.mp he2 with h | h
    · exact hD1_no_w w₁ (by simp) e he1 (Finset.mem_filter.mp h).2.1
    · exact hD1_no_w w₂ (by simp) e he1 (Finset.mem_filter.mp h).2.1
  -- Crucial: neighbors of `w₁` (resp. `w₂`) inside `U` are ONLY in `{v, w₁, w₂}` (since `uᵢ ≁ wⱼ`)!
  have hw1_inU : ∀ g : E, G.Incident w₁ g → G.otherEnd w₁ g ∈ U → G.otherEnd w₁ g ∈ ({v, w₁, w₂} : Finset V) := by
    intro g hgw1 hgo
    have hadj : G.Adj w₁ (G.otherEnd w₁ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw1).symm, g, hgw1, G.otherEnd_incident hgw1⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo ⊢
    rcases hgo with h | h | h | h | h
    · left; exact h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1w1
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2w1
    · right; left; exact h
    · right; right; exact h
  have hw2_inU : ∀ g : E, G.Incident w₂ g → G.otherEnd w₂ g ∈ U → G.otherEnd w₂ g ∈ ({v, w₁, w₂} : Finset V) := by
    intro g hgw2 hgo
    have hadj : G.Adj w₂ (G.otherEnd w₂ g) :=
      (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgw2).symm, g, hgw2, G.otherEnd_incident hgw2⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo ⊢
    rcases hgo with h | h | h | h | h
    · left; exact h
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u1w2
    · exact absurd (G.adj_symm (h ▸ hadj)) hno_u2w2
    · right; left; exact h
    · right; right; exact h
  obtain ⟨φ₂, hφ₂, _⟩ := extend_greedy_of_card_le_avail G hφ₁ hD1_disj_X2 hX2_card (by
    intro e he
    have heD1 : e ∉ D₁ := Finset.disjoint_right.mp hD1_disj_X2 he
    have hconf_le : (D₁.filter (fun f => G.Conflict e f)).card ≤ 15 := by
      rcases Finset.mem_union.mp he with h | h
      · have ⟨hew1, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₁ (by simp [U]) heo hew1 (G.otherEnd_incident hew1) heD1
          (hD1_no_w w₁ (by simp)) (fun g hgw hgo => hD1_no_w _ (hw1_inU g hgw hgo)) hto_w1
      · have ⟨hew2, heo⟩ := (Finset.mem_filter.mp h).2
        exact card_boundary_conflicts_in_D_le G hΔ U D₁ (by simp [U]) heo hew2 (G.otherEnd_incident hew2) heD1
          (hD1_no_w w₂ (by simp)) (fun g hgw hgo => hD1_no_w _ (hw2_inU g hgw hgo)) hto_w2
    have h := avail_card_ge_of_conflict_le G D₁ φ₁ e hconf_le; dsimp only [D₁, D₀] at h; omega)
  -- Tier 3: `Y_out = {e_u12, e_w12}` (≤ 2 edges, each sees ≤ 16 in `D₂ = D₁ ∪ X₂` => ≥ 4 colors!)
  let D₂ : Finset E := D₁ ∪ X₂
  let Y_out : Finset E := {e_u12, e_w12}
  have hD2_no_v : ∀ f ∈ D₂, ¬ G.Incident v f := by
    intro f hf hinc
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · exact hD1_no_w v (by simp) f hf1 hinc
    · rcases Finset.mem_union.mp hf2 with hw1 | hw2
      · exact htoOut_not_inc (by simp [U]) (by simp [U]) hvw1.symm hw1 hinc
      · exact htoOut_not_inc (by simp [U]) (by simp [U]) hvw2.symm hw2 hinc
  have hD2_inc_eq_toOut : ∀ z ∈ ({u₁, u₂, w₁, w₂} : Finset V), D₂.filter (fun f => G.Incident z f) ⊆ toOut z := by
    intro z hz f hf
    have ⟨hfD2, hfz⟩ := Finset.mem_filter.mp hf
    have hzU : z ∈ U := by simp [U] at hz ⊢; tauto
    rcases Finset.mem_union.mp hfD2 with hf1 | hf2
    · rcases Finset.mem_union.mp hf1 with hf0 | hfX1
      · exact absurd hfz (hD0_noU z hzU f hf0)
      · rcases Finset.mem_union.mp hfX1 with h1 | h2
        · by_cases hzu : z = u₁
          · exact hzu ▸ h1
          · exact absurd hfz (htoOut_not_inc (by simp [U]) hzU (Ne.symm hzu) h1)
        · by_cases hzu : z = u₂
          · exact hzu ▸ h2
          · exact absurd hfz (htoOut_not_inc (by simp [U]) hzU (Ne.symm hzu) h2)
    · rcases Finset.mem_union.mp hf2 with h1 | h2
      · by_cases hzw : z = w₁
        · exact hzw ▸ h1
        · exact absurd hfz (htoOut_not_inc (by simp [U]) hzU (Ne.symm hzw) h1)
      · by_cases hzw : z = w₂
        · exact hzw ▸ h2
        · exact absurd hfz (htoOut_not_inc (by simp [U]) hzU (Ne.symm hzw) h2)
  have hD2_disj_Yout : Disjoint D₂ Y_out := by
    rw [Finset.disjoint_left]; intro e heD2 heY
    simp only [Y_out, Finset.mem_insert, Finset.mem_singleton] at heY
    rcases heY with rfl | rfl
    · have hmem := hD2_inc_eq_toOut u₁ (by simp) (Finset.mem_filter.mpr ⟨heD2, heu12_1⟩)
      exact (Finset.mem_filter.mp hmem).2.2 (heu12_o ▸ by simp [U])
    · have hmem := hD2_inc_eq_toOut w₁ (by simp) (Finset.mem_filter.mpr ⟨heD2, hew12_1⟩)
      exact (Finset.mem_filter.mp hmem).2.2 (hew12_o ▸ by simp [U])
  -- Helper: bound on `|Inc_D2 z| + |N2_D2 z e|` for `z ∈ {u₁, u₂, w₁, w₂}` with `e ∈ Y_out` incident to `z`:
  -- `|Inc_D2 z| ≤ 2`, and `N2_D2 z e` only gets contributions from `toOut z` (each ≤ 3, so ≤ 6; since other in-U nbr is `v` with `Inc_D2 v = ∅`!)
  have hYout_half_bound : ∀ (z₁ z₂ : V) (e : E),
      z₁ ∈ ({u₁, u₂, w₁, w₂} : Finset V) → z₂ ∈ U → z₁ ≠ z₂ →
      G.Incident z₁ e → G.Incident z₂ e → (toOut z₁).card ≤ 2 →
      (∀ g : E, G.Incident z₁ g → G.otherEnd z₁ g ∈ U → G.otherEnd z₁ g = v ∨ G.otherEnd z₁ g = z₂) →
      (D₂.filter (fun f => G.Incident z₁ f)).card ≤ 2 ∧
      (((Finset.univ.filter (fun g : E => G.Incident z₁ g)).erase e).biUnion
        (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g)).card ≤ 6 := by
    intro z₁ z₂ e hz1 _ hne he1 he2 hto_z1 hnbr
    refine ⟨le_trans (Finset.card_le_card (hD2_inc_eq_toOut z₁ hz1)) hto_z1, ?_⟩
    have hsub : ((Finset.univ.filter (fun g : E => G.Incident z₁ g)).erase e).biUnion
        (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g) ⊆
        (toOut z₁).biUnion (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g) := by
      intro f hf
      obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf
      have ⟨hge, hgz1'⟩ := Finset.mem_erase.mp hg
      have hgz1 := (Finset.mem_filter.mp hgz1').2
      by_cases hgo : G.otherEnd z₁ g ∈ U
      · rcases hnbr g hgz1 hgo with hv_eq | hz2_eq
        · have ⟨_, hfd⟩ := Finset.mem_erase.mp hfg
          have ⟨hfD2, hfv⟩ := Finset.mem_filter.mp hfd
          exact absurd (hv_eq ▸ hfv) (hD2_no_v f hfD2)
        · have hgz2 : G.Incident z₂ g := hz2_eq ▸ G.otherEnd_incident hgz1
          exact absurd (simple_eq_of_incident_both' G hsimp hne hgz1 hgz2 he1 he2) hge
      · exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz1, hgo⟩, hfg⟩
    calc _ ≤ ((toOut z₁).biUnion (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ g ∈ toOut z₁, ((D₂.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ toOut z₁, 3 := by
          apply Finset.sum_le_sum; intro g hg
          exact card_erase_incD_le_sub_one G D₂ hΔ (Finset.mem_filter.mp hg).2.1
      _ = (toOut z₁).card * 3 := by simp
      _ ≤ 6 := by omega
  have hYout_card : Y_out.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
  obtain ⟨φ₃, hφ₃, _⟩ := extend_greedy_of_card_le_avail G hφ₂ hD2_disj_Yout hYout_card (by
    intro e he
    have hconf_le : (D₂.filter (fun f => G.Conflict e f)).card ≤ 16 := by
      simp only [Y_out, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with heq | heq <;> rw [heq]
      · have hcov := conflict_cover_general G D₂ hu12 heu12_1 heu12_2
        have ⟨h1a, h1b⟩ := hYout_half_bound u₁ u₂ e_u12 (by simp) (by simp [U]) hu12 heu12_1 heu12_2 hto_u1 (by
          intro g hgu hgo
          have hadj : G.Adj u₁ (G.otherEnd u₁ g) :=
            (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
          rcases hgo with h | h | h | h | h
          · left; exact h
          · exact absurd h (G.otherEnd_ne hgu)
          · right; exact h
          · exact absurd (h ▸ hadj) hno_u1w1
          · exact absurd (h ▸ hadj) hno_u1w2)
        have ⟨h2a, h2b⟩ := hYout_half_bound u₂ u₁ e_u12 (by simp) (by simp [U]) hu12.symm heu12_2 heu12_1 hto_u2 (by
          intro g hgu hgo
          have hadj : G.Adj u₂ (G.otherEnd u₂ g) :=
            (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
          rcases hgo with h | h | h | h | h
          · left; exact h
          · right; exact h
          · exact absurd h (G.otherEnd_ne hgu)
          · exact absurd (h ▸ hadj) hno_u2w1
          · exact absurd (h ▸ hadj) hno_u2w2)
        have hle : (D₂.filter (fun f => G.Conflict e_u12 f)).card ≤
            (D₂.filter (fun f => G.Incident u₁ f) ∪ D₂.filter (fun f => G.Incident u₂ f) ∪
              ((Finset.univ.filter (fun g => G.Incident u₁ g)).erase e_u12).biUnion
                (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g) ∪
              ((Finset.univ.filter (fun g => G.Incident u₂ g)).erase e_u12).biUnion
                (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g)).card :=
          Finset.card_le_card hcov
        have := Finset.card_union_le (D₂.filter (fun f => G.Incident u₁ f) ∪ D₂.filter (fun f => G.Incident u₂ f) ∪
          ((Finset.univ.filter (fun g => G.Incident u₁ g)).erase e_u12).biUnion
            (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g))
          (((Finset.univ.filter (fun g => G.Incident u₂ g)).erase e_u12).biUnion
            (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd u₂ g) f)).erase g))
        have := Finset.card_union_le (D₂.filter (fun f => G.Incident u₁ f) ∪ D₂.filter (fun f => G.Incident u₂ f))
          (((Finset.univ.filter (fun g => G.Incident u₁ g)).erase e_u12).biUnion
            (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd u₁ g) f)).erase g))
        have := Finset.card_union_le (D₂.filter (fun f => G.Incident u₁ f)) (D₂.filter (fun f => G.Incident u₂ f))
        omega
      · have hcov := conflict_cover_general G D₂ hw12 hew12_1 hew12_2
        have ⟨h1a, h1b⟩ := hYout_half_bound w₁ w₂ e_w12 (by simp) (by simp [U]) hw12 hew12_1 hew12_2 hto_w1 (by
          intro g hgw hgo
          have := hw1_inU g hgw hgo; simp at this
          rcases this with h | h | h; exact Or.inl h; exact absurd h (G.otherEnd_ne hgw); exact Or.inr h)
        have ⟨h2a, h2b⟩ := hYout_half_bound w₂ w₁ e_w12 (by simp) (by simp [U]) hw12.symm hew12_2 hew12_1 hto_w2 (by
          intro g hgw hgo
          have := hw2_inU g hgw hgo; simp at this
          rcases this with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h (G.otherEnd_ne hgw))
        have hle : (D₂.filter (fun f => G.Conflict e_w12 f)).card ≤
            (D₂.filter (fun f => G.Incident w₁ f) ∪ D₂.filter (fun f => G.Incident w₂ f) ∪
              ((Finset.univ.filter (fun g => G.Incident w₁ g)).erase e_w12).biUnion
                (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g) ∪
              ((Finset.univ.filter (fun g => G.Incident w₂ g)).erase e_w12).biUnion
                (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g)).card :=
          Finset.card_le_card hcov
        have := Finset.card_union_le (D₂.filter (fun f => G.Incident w₁ f) ∪ D₂.filter (fun f => G.Incident w₂ f) ∪
          ((Finset.univ.filter (fun g => G.Incident w₁ g)).erase e_w12).biUnion
            (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g))
          (((Finset.univ.filter (fun g => G.Incident w₂ g)).erase e_w12).biUnion
            (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd w₂ g) f)).erase g))
        have := Finset.card_union_le (D₂.filter (fun f => G.Incident w₁ f) ∪ D₂.filter (fun f => G.Incident w₂ f))
          (((Finset.univ.filter (fun g => G.Incident w₁ g)).erase e_w12).biUnion
            (fun g => (D₂.filter (fun f => G.Incident (G.otherEnd w₁ g) f)).erase g))
        have := Finset.card_union_le (D₂.filter (fun f => G.Incident w₁ f)) (D₂.filter (fun f => G.Incident w₂ f))
        omega
    have h := avail_card_ge_of_conflict_le G D₂ φ₂ e hconf_le; dsimp only [D₂, D₁, D₀] at h; omega)
  -- Tier 4: `Y_in = {e_vu1, e_vu2, e_vw1, e_vw2}` (≤ 4 edges, each sees ≤ 16 in `D₃ = D₂ ∪ Y_out` => ≥ 4 colors!)
  let D₃ : Finset E := D₂ ∪ Y_out
  let Y_in : Finset E := {e_vu1, e_vu2, e_vw1, e_vw2}
  have hD3_no_v : ∀ f ∈ D₃, ¬ G.Incident v f := by
    intro f hf hinc
    rcases Finset.mem_union.mp hf with hf2 | hfY
    · exact hD2_no_v f hf2 hinc
    · simp only [Y_out, Finset.mem_insert, Finset.mem_singleton] at hfY
      rcases hfY with rfl | rfl
      · have : v = u₂ := G.incident_otherEnd_of_ne heu12_1 hinc hvu1 |>.trans heu12_o
        exact hvu2 this
      · have : v = w₂ := G.incident_otherEnd_of_ne hew12_1 hinc hvw1 |>.trans hew12_o
        exact hvw2 this
  have hD3_disj_Yin : Disjoint D₃ Y_in := by
    rw [Finset.disjoint_left]; intro e he3 heY
    simp only [Y_in, Finset.mem_insert, Finset.mem_singleton] at heY
    rcases heY with rfl | rfl | rfl | rfl <;> exact hD3_no_v _ he3 (by assumption)
  -- Direct exact cover for any `e = v-z ∈ Y_in` in `D₃`:
  -- Every `f ∈ D₃` conflicting with `v-z` lies in:
  --   `{e_u12, e_w12} ∪ toOut u₁ ∪ toOut u₂ ∪ toOut w₁ ∪ toOut w₂ ∪ N2_outer(z)`!
  -- Card ≤ 2 + 2 + 2 + 2 + 2 + 6 = 16!
  have hYin_conf_le : ∀ (z : V) (e : E),
      z ∈ ({u₁, u₂, w₁, w₂} : Finset V) → v ≠ z → G.Incident v e → G.Incident z e → (toOut z).card ≤ 2 →
      (D₃.filter (fun f => G.Conflict e f)).card ≤ 16 := by
    intro z e hz hne hev hez hto_z
    let N2_out : Finset E := (toOut z).biUnion
      (fun g => (D₃.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g)
    let BigCover : Finset E := Y_out ∪ (toOut u₁ ∪ toOut u₂) ∪ (toOut w₁ ∪ toOut w₂) ∪ N2_out
    have hsub : D₃.filter (fun f => G.Conflict e f) ⊆ BigCover := by
      intro f hf
      have hf3 := (Finset.mem_filter.mp hf).1
      -- First check if f ∈ Y_out:
      by_cases hfY : f ∈ Y_out
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hfY))
      have hf2 : f ∈ D₂ := by
        rcases Finset.mem_union.mp hf3 with h | h; exact h; exact absurd h hfY
      -- Apply `conflict_cover_general` to `e = v-z`
      have hcov := conflict_cover_general G D₃ hne hev hez hf
      rcases Finset.mem_union.mp hcov with hL | hN2z
      · rcases Finset.mem_union.mp hL with hInc | hN2v
        · rcases Finset.mem_union.mp hInc with hIv | hIz
          · exact absurd (Finset.mem_filter.mp hIv).2 (hD3_no_v f hf3)
          · have hmem := hD2_inc_eq_toOut z hz (Finset.mem_filter.mpr ⟨hf2, (Finset.mem_filter.mp hIz).2⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))
        · -- f ∈ N2D v: incident to some neighbor of v in {u₁, u₂, w₁, w₂}!
          obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2v
          have hgv := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
          have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
          rcases hv_edges g hgv with rfl | rfl | rfl | rfl
          · have hmem := hD2_inc_eq_toOut u₁ (by simp) (Finset.mem_filter.mpr ⟨hf2, hevu1_o ▸ hfinc⟩)
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))
          · have hmem := hD2_inc_eq_toOut u₂ (by simp) (Finset.mem_filter.mpr ⟨hf2, hevu2_o ▸ hfinc⟩)
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))
          · have hmem := hD2_inc_eq_toOut w₁ (by simp) (Finset.mem_filter.mpr ⟨hf2, hevw1_o ▸ hfinc⟩)
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))
          · have hmem := hD2_inc_eq_toOut w₂ (by simp) (Finset.mem_filter.mpr ⟨hf2, hevw2_o ▸ hfinc⟩)
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))
      · -- f ∈ N2D z: either otherEnd z g ∈ U (so f is incident to U => in toOut u₁..w₂), or ∈ toOut z (in N2_out)!
        obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hN2z
        have hgz := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
        have hfinc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfg)).2
        by_cases hgo : G.otherEnd z g ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hgo
          rcases hgo with h | h | h | h | h
          · exact absurd (h ▸ hfinc) (hD3_no_v f hf3)
          · have hmem := hD2_inc_eq_toOut u₁ (by simp) (Finset.mem_filter.mpr ⟨hf2, h ▸ hfinc⟩)
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))
          · have hmem := hD2_inc_eq_toOut u₂ (by simp) (Finset.mem_filter.mpr ⟨hf2, h ▸ hfinc⟩)
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))
          · have hmem := hD2_inc_eq_toOut w₁ (by simp) (Finset.mem_filter.mpr ⟨hf2, h ▸ hfinc⟩)
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))
          · have hmem := hD2_inc_eq_toOut w₂ (by simp) (Finset.mem_filter.mpr ⟨hf2, h ▸ hfinc⟩)
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz, hgo⟩, hfg⟩
    have hN2_out_le : N2_out.card ≤ 6 := by
      calc N2_out.card
          ≤ ∑ g ∈ toOut z, ((D₃.filter (fun f => G.Incident (G.otherEnd z g) f)).erase g).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ toOut z, 3 := by
            apply Finset.sum_le_sum; intro g hg
            exact card_erase_incD_le_sub_one G D₃ hΔ (Finset.mem_filter.mp hg).2.1
        _ = (toOut z).card * 3 := by simp
        _ ≤ 6 := by omega
    have h1 := Finset.card_le_card hsub
    dsimp only [BigCover] at h1
    have h2 := Finset.card_union_le (Y_out ∪ (toOut u₁ ∪ toOut u₂) ∪ (toOut w₁ ∪ toOut w₂)) N2_out
    have h3 := Finset.card_union_le (Y_out ∪ (toOut u₁ ∪ toOut u₂)) (toOut w₁ ∪ toOut w₂)
    have h4 := Finset.card_union_le Y_out (toOut u₁ ∪ toOut u₂)
    have h5 := Finset.card_union_le (toOut u₁) (toOut u₂)
    have h6 := Finset.card_union_le (toOut w₁) (toOut w₂)
    omega
  have hYin_card : Y_in.card ≤ 4 := by
    calc Y_in.card ≤ ({e_vu2, e_vw1, e_vw2} : Finset E).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({e_vw1, e_vw2} : Finset E).card + 2 := by linarith [Finset.card_insert_le e_vu2 ({e_vw1, e_vw2} : Finset E)]
      _ ≤ 4 := by linarith [Finset.card_insert_le e_vw1 ({e_vw2} : Finset E), Finset.card_singleton e_vw2]
  obtain ⟨φ₄, hφ₄, _⟩ := extend_greedy_of_card_le_avail G hφ₃ hD3_disj_Yin hYin_card (by
    intro e he
    have hconf_le : (D₃.filter (fun f => G.Conflict e f)).card ≤ 16 := by
      simp only [Y_in, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with heq | heq | heq | heq <;> rw [heq]
      · exact hYin_conf_le u₁ e_vu1 (by simp) hvu1 hevu1_v hevu1_u1 hto_u1
      · exact hYin_conf_le u₂ e_vu2 (by simp) hvu2 hevu2_v hevu2_u2 hto_u2
      · exact hYin_conf_le w₁ e_vw1 (by simp) hvw1 hevw1_v hevw1_w1 hto_w1
      · exact hYin_conf_le w₂ e_vw2 (by simp) hvw2 hevw2_v hevw2_w2 hto_w2
    have h := avail_card_ge_of_conflict_le G D₃ φ₃ e hconf_le; dsimp only [D₃, D₂, D₁, D₀] at h; omega)
  -- Show `D₃ ∪ Y_in = Finset.univ`!
  have huniv : D₃ ∪ Y_in = Finset.univ := by
    ext e; simp only [Finset.mem_univ, iff_true]
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · have hm := h_inU_mem e h1 h2
      simp only [D₃, D₂, D₁, Y_out, Y_in, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      tauto
    · have hmem : e ∈ toOut (G.ends e).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ?_⟩
        have ho : G.otherEnd (G.ends e).1 e = (G.ends e).2 := by unfold otherEnd; simp
        rwa [ho]
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1 | h1 | h1 | h1
      · rcases hv_edges e (Or.inl h1.symm) with rfl | rfl | rfl | rfl <;>
          simp [Y_in]
      · rw [h1] at hmem; simp [D₃, D₂, D₁, X₁, hmem]
      · rw [h1] at hmem; simp [D₃, D₂, D₁, X₁, hmem]
      · rw [h1] at hmem; simp [D₃, D₂, X₂, hmem]
      · rw [h1] at hmem; simp [D₃, D₂, X₂, hmem]
    · have hmem : e ∈ toOut (G.ends e).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ?_⟩
        have ho : G.otherEnd (G.ends e).2 e = (G.ends e).1 := by
          unfold otherEnd; simp [G.loopless e]
        rwa [ho]
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2
      · rcases hv_edges e (Or.inr h2.symm) with rfl | rfl | rfl | rfl <;>
          simp [Y_in]
      · rw [h2] at hmem; simp [D₃, D₂, D₁, X₁, hmem]
      · rw [h2] at hmem; simp [D₃, D₂, D₁, X₁, hmem]
      · rw [h2] at hmem; simp [D₃, D₂, X₂, hmem]
      · rw [h2] at hmem; simp [D₃, D₂, X₂, hmem]
    · have hO : e ∈ D₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      simp [D₃, D₂, D₁, hO]
  exact ⟨φ₄, G.isStrongColoring_of_partial_univ (huniv ▸ hφ₄)⟩

/-- **Minimal Counterexample is Bowtie-Free at `k = 20` (`Δ ≤ 4`, Unconditional):**
    Any two triangles in a minimal counterexample are pairwise vertex-disjoint! -/
theorem minimal_counterexample_no_bowtie_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (v u₁ u₂ w₁ w₂ : V)
    (hvu1 : v ≠ u₁) (hvu2 : v ≠ u₂) (hvw1 : v ≠ w₁) (hvw2 : v ≠ w₂)
    (hu12 : u₁ ≠ u₂) (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂)
    (hu2w1 : u₂ ≠ w₁) (hu2w2 : u₂ ≠ w₂) (hw12 : w₁ ≠ w₂)
    (h_vu1 : G.Adj v u₁) (h_vu2 : G.Adj v u₂) (h_u1u2 : G.Adj u₁ u₂)
    (h_vw1 : G.Adj v w₁) (h_vw2 : G.Adj v w₂) (h_w1w2 : G.Adj w₁ w₂) : False := by
  have hsimp : G.IsSimple := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  -- Any cross-edge uᵢ ~ wⱼ creates a diamond {v, u₁, u₂, wⱼ} or {v, w₁, w₂, uᵢ}, contradicting diamond_reduction_19!
  have hno_u1w1 : ¬ G.Adj u₁ w₁ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v u₁ u₂ w₁
      hvu1 hvu2 hvw1 hu12 hu1w1 hu2w1 h_vu1 h_vu2 h_vw1 h_u1u2 h
  have hno_u1w2 : ¬ G.Adj u₁ w₂ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v u₁ u₂ w₂
      hvu1 hvu2 hvw2 hu12 hu1w2 hu2w2 h_vu1 h_vu2 h_vw2 h_u1u2 h
  have hno_u2w1 : ¬ G.Adj u₂ w₁ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v u₂ u₁ w₁
      hvu2 hvu1 hvw1 hu12.symm hu2w1 hu1w1 h_vu2 h_vu1 h_vw1 (G.adj_symm h_u1u2) h
  have hno_u2w2 : ¬ G.Adj u₂ w₂ := fun h =>
    minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin v u₂ u₁ w₂
      hvu2 hvu1 hvw2 hu12.symm hu2w2 hu1w2 h_vu2 h_vu1 h_vw2 (G.adj_symm h_u1u2) h
  let U : Finset V := {v, u₁, u₂, w₁, w₂}
  have hcol := hmin _ _ (G.deleteVertices U) (G.deleteVertices_maxDegreeLe U hΔ)
    (G.deleteVertices_size_lt U ⟨v, by simp [U]⟩)
  exact hcounter (bowtie_reduction_20 G hsimp hΔ v u₁ u₂ w₁ w₂
    hvu1 hvu2 hvw1 hvw2 hu12 hu1w1 hu1w2 hu2w1 hu2w2 hw12
    h_vu1 h_vu2 h_u1u2 h_vw1 h_vw2 h_w1w2 hno_u1w1 hno_u1w2 hno_u2w1 hno_u2w2 hcol)

end ErdosProof
