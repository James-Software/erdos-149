/-
  Formal verification of Unconditional Induced `K_{2,4}` and `K_{2,3}` Reductions for Strong
  Edge-Colorings at `Δ(G) ≤ 4, k = 20`, plus Minimal-Counterexample Wrapper Corollaries
  for all dense-subgraph reductions (`K_4^-`, `K_4`, `K_{3,3}`, `K_{2,4}`, `K_{2,3}`).
-/

import ErdosProof.DenseSubgraphs

open Finset BigOperators

namespace ErdosProof

open LooplessMultigraph

/-! ### Part 1: Shared Helper Lemmas for Induced `K_{2,m}` Reductions -/

/-- In a simple graph, two edges incident to the same two distinct vertices are equal. -/
private lemma simple_eq_of_incident_both {V E : Type*} (G : LooplessMultigraph V E)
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


/-- Exact conflict-vs-external-conflict accounting for a boundary edge `e = (u i, w) ∈ X`
    of an induced bipartite neighborhood with independent side `u : Fin m → V` (`|toOut (u i)| ≤ 2`):
    `5 + extConf + 2 * (dU w - 1) ≤ (G.avail D₀ φ₀ e).card` at `k = 20`. -/
private lemma k2m_boundary_avail_and_ext_conf
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    {m : ℕ} (U : Finset V) (u : Fin m → V)
    (huU : ∀ i, u i ∈ U) (hu_inj : Function.Injective u)
    (hno_u : ∀ i j, ¬ G.Adj (u i) (u j))
    (hto_le2 : ∀ i, (Finset.univ.filter (fun g : E => G.Incident (u i) g ∧ G.otherEnd (u i) g ∉ U)).card ≤ 2)
    (φ₀ : E → Fin 20)
    (i : Fin m) (e : E)
    (heu : G.Incident (u i) e) (heo : G.otherEnd (u i) e ∉ U) :
    let D₀ := Finset.univ.filter (fun f : E => G.OutsideSet U f)
    let toOut (v : V) := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
    let X := (Finset.univ.image u).biUnion toOut
    let dU (v : V) := (Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∈ U)).card
    let extConf := (X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f)).card
    5 + extConf + 2 * (dU (G.otherEnd (u i) e) - 1) ≤ (G.avail D₀ φ₀ e).card := by
  intro D₀ toOut X dU extConf
  let w := G.otherEnd (u i) e
  have hw_notU : w ∉ U := heo
  have hw_inc : G.Incident w e := G.otherEnd_incident heu
  have hw_ne_u : w ≠ u i := G.otherEnd_ne heu
  have he_toOut : e ∈ toOut (u i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heu, heo⟩
  let toInU (z : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∈ U)
  let toIn_u (z : V) : Finset E :=
    Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∈ Finset.univ.image u)
  have htoIn_u_sub : ∀ z, toIn_u z ⊆ toInU z := by
    intro z g hg
    have ⟨hgz, hgo⟩ := (Finset.mem_filter.mp hg).2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hgo
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz, hj ▸ huU j⟩
  have he_dU : e ∈ toInU w := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_inc, ?_⟩
    rw [← G.incident_otherEnd_of_ne hw_inc heu hw_ne_u.symm]; exact huU i
  have he_du : e ∈ toIn_u w := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_inc, ?_⟩
    rw [← G.incident_otherEnd_of_ne hw_inc heu hw_ne_u.symm]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hdUw_pos : 1 ≤ dU w := Finset.card_pos.mpr ⟨e, he_dU⟩
  let N1 (z : V) : Finset E := D₀.filter (fun f => G.Incident z f)
  let N2 (z : V) : Finset E :=
    (Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∉ U)).biUnion
      (fun g => D₀.filter (fun f => G.Incident (G.otherEnd z g) f))
  have hN1_add_dU : ∀ z : V, z ∉ U → (N1 z).card + dU z ≤ 4 := by
    intro z _
    let E_all := Finset.univ.filter (fun g : E => G.Incident z g)
    have hdisj : Disjoint (N1 z) (toInU z) := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp hg1).1).2
      have ⟨hgz, hgo⟩ := (Finset.mem_filter.mp hg2).2
      rcases G.otherEnd_incident hgz with h | h
      · exact hgO.1 (h ▸ hgo)
      · exact hgO.2 (h ▸ hgo)
    have hsub : N1 z ∪ toInU z ⊆ E_all := by
      intro g hg
      rcases Finset.mem_union.mp hg with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
    have h1 : (N1 z).card + (toInU z).card ≤ E_all.card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
    exact le_trans h1 (hΔ z)
  have hN12w : (N1 w ∪ N2 w).card + ∑ g ∈ N1 w, dU (G.otherEnd w g) + 4 * dU w ≤ 16 := by
    have h1 : N1 w ∪ N2 w ⊆ N1 w ∪ (N1 w).biUnion (fun g => (N1 (G.otherEnd w g)).erase g) := by
      intro f hf
      rcases Finset.mem_union.mp hf with hf1 | hf2
      · exact Finset.mem_union_left _ hf1
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf2
        have ⟨hgw, hgo⟩ := (Finset.mem_filter.mp hg).2
        have hgO : G.OutsideSet U g := by
          have hgi := G.otherEnd_incident hgw
          have hne := G.otherEnd_ne hgw
          rcases hgw with h | h
          · refine ⟨h ▸ heo, ?_⟩
            rcases hgi with h2 | h2
            · exact absurd (h2.trans h.symm) hne
            · exact h2 ▸ hgo
          · refine ⟨?_, h ▸ heo⟩
            rcases hgi with h2 | h2
            · exact h2 ▸ hgo
            · exact absurd (h2.trans h.symm) hne
        have hgN1 : g ∈ N1 w := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgw⟩
        by_cases hfg_eq : f = g
        · subst hfg_eq; exact Finset.mem_union_left _ hgN1
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hgN1, Finset.mem_erase.mpr ⟨hfg_eq, hfg⟩⟩)
    have hbi : ((N1 w).biUnion (fun g => (N1 (G.otherEnd w g)).erase g)).card +
        ∑ g ∈ N1 w, dU (G.otherEnd w g) ≤ 3 * (N1 w).card := by
      calc ((N1 w).biUnion (fun g => (N1 (G.otherEnd w g)).erase g)).card +
              ∑ g ∈ N1 w, dU (G.otherEnd w g)
          ≤ (∑ g ∈ N1 w, ((N1 (G.otherEnd w g)).erase g).card) + ∑ g ∈ N1 w, dU (G.otherEnd w g) :=
              Nat.add_le_add Finset.card_biUnion_le (le_refl _)
        _ = ∑ g ∈ N1 w, (((N1 (G.otherEnd w g)).erase g).card + dU (G.otherEnd w g)) :=
              (Finset.sum_add_distrib).symm
        _ ≤ ∑ _g ∈ N1 w, 3 := by
              apply Finset.sum_le_sum; intro g hg
              have hgw := (Finset.mem_filter.mp hg).2
              have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
              have hgo_inc := G.otherEnd_incident hgw
              have hgo_notU : G.otherEnd w g ∉ U := by
                rcases hgo_inc with h | h; exact h ▸ hgO.1; exact h ▸ hgO.2
              have hg_in : g ∈ N1 (G.otherEnd w g) :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgo_inc⟩
              have hcard := hN1_add_dU (G.otherEnd w g) hgo_notU
              rw [Finset.card_erase_of_mem hg_in]
              have hpos : 1 ≤ (N1 (G.otherEnd w g)).card := Finset.card_pos.mpr ⟨g, hg_in⟩
              omega
        _ = 3 * (N1 w).card := by simp [mul_comm]
    have hcard_u := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
    have hw_bound := hN1_add_dU w heo
    dsimp only [dU, toInU] at *
    omega
  let sibE := (toOut (u i)).erase e
  have hsib_card : sibE.card ≤ 1 := by
    have h1 : (toOut (u i)).card ≤ 2 := hto_le2 i
    have h2 : sibE.card = (toOut (u i)).card - 1 := Finset.card_erase_of_mem he_toOut
    omega
  have hD0_sub : D₀.filter (fun f => G.Conflict e f) ⊆
      (N1 w ∪ N2 w) ∪ sibE.biUnion (fun g => N1 (G.otherEnd (u i) g)) := by
    intro f hf
    have ⟨hfD0, hconf⟩ := Finset.mem_filter.mp hf
    have hcov := G.conflict_outside_cover U (e := e) f hfD0 hconf
    have hN1u : N1 (u i) = ∅ := G.N1_eq_empty_of_mem U (huU i)
    have hends : ((G.ends e).1 = u i ∧ (G.ends e).2 = w) ∨ ((G.ends e).1 = w ∧ (G.ends e).2 = u i) := by
      rcases heu with h1 | h1 <;> rcases hw_inc with h2 | h2
      · exact absurd (h1.trans h2.symm) hw_ne_u.symm
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
      · exact absurd (h1.trans h2.symm) hw_ne_u.symm
    have hmem_raw : f ∈ N1 w ∪ N2 w ∪ N2 (u i) := by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change f ∈ N1 (G.ends e).1 ∪ N1 (G.ends e).2 ∪ N2 (G.ends e).1 ∪ N2 (G.ends e).2 at hcov
        rw [h1, h2, hN1u, Finset.empty_union] at hcov
        rcases Finset.mem_union.mp hcov with hL | hR
        · rcases Finset.mem_union.mp hL with hLL | hLR
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hLL)
          · exact Finset.mem_union_right _ hLR
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
      · change f ∈ N1 (G.ends e).1 ∪ N1 (G.ends e).2 ∪ N2 (G.ends e).1 ∪ N2 (G.ends e).2 at hcov
        rw [h1, h2, hN1u, Finset.union_empty] at hcov
        exact hcov
    rcases Finset.mem_union.mp hmem_raw with hL | hR
    · exact Finset.mem_union_left _ hL
    · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hR
      by_cases hge : g = e
      · subst hge; exact Finset.mem_union_left _ (Finset.mem_union_left _ hfg)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge, hg⟩, hfg⟩)
  let B1 := ((toIn_u w).erase e).biUnion (fun h => toOut (G.otherEnd w h))
  let B2 := (N1 w).biUnion (fun g => toInU (G.otherEnd w g))
  let B3 := sibE.biUnion (fun g => (toInU (G.otherEnd (u i) g)).erase g)
  have hext_sub : X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f) ⊆ B1 ∪ B2 ∪ B3 := by
    intro f hf
    have ⟨hfX, hnoti, hconf⟩ := Finset.mem_filter.mp hf
    obtain ⟨uj, huj_img, hfto⟩ := Finset.mem_biUnion.mp hfX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huj_img
    have ⟨hfuj, hfo⟩ := (Finset.mem_filter.mp hfto).2
    let w' := G.otherEnd (u j) f
    have hw'_inc : G.Incident w' f := G.otherEnd_incident hfuj
    have hji : j ≠ i := fun h => hnoti (h ▸ hfuj)
    have huji : u j ≠ u i := fun h => hji (hu_inj h)
    obtain ⟨a, b, ha, hb, hab⟩ := hconf
    have ha_cases : a = u i ∨ a = w := by
      by_cases h : a = u i; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne heu ha h)
    have hb_cases : b = u j ∨ b = w' := by
      by_cases h : b = u j; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne hfuj hb h)
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · rcases hab with h | h
      · exact absurd h.symm huji
      · exact absurd h (hno_u i j)
    · rcases hab with h | h
      · have hw'_notU : w' ∉ U := hfo; exact absurd (h ▸ huU i) hw'_notU
      · obtain ⟨g, hgu, hgw', hgo⟩ := exists_edge_between G h
        have hg_toOut : g ∈ toOut (u i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo ▸ hfo⟩
        by_cases hge : g = e
        · have hww' : w = w' := by dsimp only [w]; rw [← hge, hgo]
          have hother : G.otherEnd w f = u j :=
            (G.incident_otherEnd_of_ne (hww' ▸ hw'_inc) hfuj (show u j ≠ w from fun he => hw_notU (he ▸ huU j))).symm
          have hf_toIn : f ∈ (toIn_u w).erase e :=
            Finset.mem_erase.mpr ⟨fun heq => hnoti (heq ▸ heu),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hww' ▸ hw'_inc,
                hother ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨f, hf_toIn, hother ▸ hfto⟩))
        · have hg_sib : g ∈ sibE := Finset.mem_erase.mpr ⟨hge, hg_toOut⟩
          have hfg : f ≠ g := fun heq => hnoti (heq ▸ hgu)
          have hf_in : f ∈ (toInU (G.otherEnd (u i) g)).erase g := by
            refine Finset.mem_erase.mpr ⟨hfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgo ▸ hw'_inc, ?_⟩⟩
            have hne : u j ≠ G.otherEnd (u i) g := fun he => hfo (by dsimp only [w'] at *; rw [← hgo]; exact he ▸ huU j)
            rw [← G.incident_otherEnd_of_ne (hgo ▸ hw'_inc) hfuj hne]; exact huU j
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg_sib, hf_in⟩)
    · rcases hab with h | h
      · exact absurd (h ▸ huU j) hw_notU
      · obtain ⟨h_e, hhw, hhuj, hho⟩ := exists_edge_between G h
        have hhe_ne : h_e ≠ e := fun heq => huji (by
          have h1 : G.Incident (u j) e := heq ▸ hhuj
          exact G.incident_otherEnd_of_ne hw_inc h1 (fun he => hw_notU (he ▸ huU j)) |>.trans
            (G.incident_otherEnd_of_ne hw_inc heu (fun he => hw_notU (he ▸ huU i))).symm)
        have hh_in : h_e ∈ (toIn_u w).erase e :=
          Finset.mem_erase.mpr ⟨hhe_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhw,
            hho ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨h_e, hh_in, hho ▸ hfto⟩))
    · rcases hab with h | h
      · have hother : G.otherEnd w f = u j :=
          (G.incident_otherEnd_of_ne (h ▸ hw'_inc) hfuj (show u j ≠ w from fun he => hw_notU (he ▸ huU j))).symm
        have hf_toIn : f ∈ (toIn_u w).erase e :=
          Finset.mem_erase.mpr ⟨fun heq => hnoti (heq ▸ heu),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw'_inc,
              hother ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨f, hf_toIn, hother ▸ hfto⟩))
      · obtain ⟨g, hgw, hgw', hgo⟩ := exists_edge_between G h
        have hgO : G.OutsideSet U g := by
          have hne := G.otherEnd_ne hgw
          rcases hgw with h1 | h1
          · refine ⟨h1 ▸ heo, ?_⟩
            rcases hgw' with h2 | h2
            · exact absurd (h2.trans h1.symm) (hgo ▸ hne)
            · exact h2 ▸ hfo
          · refine ⟨?_, h1 ▸ heo⟩
            rcases hgw' with h2 | h2
            · exact h2 ▸ hfo
            · exact absurd (h2.trans h1.symm) (hgo ▸ hne)
        have hgN1 : g ∈ N1 w := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgw⟩
        have hf_in : f ∈ toInU (G.otherEnd w g) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgo ▸ hw'_inc, ?_⟩
          have hne : u j ≠ G.otherEnd w g := fun he => hfo (by dsimp only [w'] at *; rw [← hgo]; exact he ▸ huU j)
          rw [← G.incident_otherEnd_of_ne (hgo ▸ hw'_inc) hfuj hne]; exact huU j
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨g, hgN1, hf_in⟩))
  have hB1_le : B1.card ≤ 2 * (dU w - 1) := by
    have hsub_er : (toIn_u w).erase e ⊆ (toInU w).erase e := Finset.erase_subset_erase e (htoIn_u_sub w)
    calc B1.card ≤ ∑ h ∈ (toIn_u w).erase e, (toOut (G.otherEnd w h)).card := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ (toIn_u w).erase e, 2 := by
            apply Finset.sum_le_sum; intro h hh
            have hgo := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh)).2.2
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hgo
            rw [← hj]; exact hto_le2 j
      _ = 2 * ((toIn_u w).erase e).card := by simp [mul_comm]
      _ ≤ 2 * ((toInU w).erase e).card := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub_er)
      _ = 2 * (dU w - 1) := by rw [Finset.card_erase_of_mem he_dU]
  have hB2_le : B2.card ≤ ∑ g ∈ N1 w, dU (G.otherEnd w g) := Finset.card_biUnion_le
  have hsib_sum : (sibE.biUnion (fun g => N1 (G.otherEnd (u i) g))).card + B3.card ≤ 3 * sibE.card := by
    calc (sibE.biUnion (fun g => N1 (G.otherEnd (u i) g))).card + B3.card
        ≤ (∑ g ∈ sibE, (N1 (G.otherEnd (u i) g)).card) +
          ∑ g ∈ sibE, ((toInU (G.otherEnd (u i) g)).erase g).card :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ = ∑ g ∈ sibE, ((N1 (G.otherEnd (u i) g)).card + ((toInU (G.otherEnd (u i) g)).erase g).card) :=
            (Finset.sum_add_distrib).symm
      _ ≤ ∑ _g ∈ sibE, 3 := by
            apply Finset.sum_le_sum; intro g hg
            have ⟨hgu, hgo⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
            have hg_in : g ∈ toInU (G.otherEnd (u i) g) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hgu, ?_⟩
              rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hgu) hgu (G.otherEnd_ne hgu).symm]
              exact huU i
            have hcard := hN1_add_dU (G.otherEnd (u i) g) hgo
            rw [Finset.card_erase_of_mem hg_in]
            have hpos : 1 ≤ dU (G.otherEnd (u i) g) := Finset.card_pos.mpr ⟨g, hg_in⟩
            dsimp only [dU, toInU] at *; omega
      _ = 3 * sibE.card := by simp [mul_comm]
  have hD0_le : (D₀.filter (fun f => G.Conflict e f)).card ≤
      (N1 w ∪ N2 w).card + (sibE.biUnion (fun g => N1 (G.otherEnd (u i) g))).card :=
    le_trans (Finset.card_le_card hD0_sub) (Finset.card_union_le _ _)
  have hext_le : extConf ≤ B1.card + B2.card + B3.card := by
    have h1 := Finset.card_le_card hext_sub
    have h2 := Finset.card_union_le (B1 ∪ B2) B3
    have h3 := Finset.card_union_le B1 B2
    omega
  have hsum : (D₀.filter (fun f => G.Conflict e f)).card + extConf + 2 * (dU w - 1) ≤ 15 := by omega
  have hav := card_avail_ge_of_conflicts_le G D₀ φ₀ e (le_refl _)
  change 5 + extConf + 2 * (dU w - 1) ≤ (G.avail D₀ φ₀ e).card; omega

/-- `I`-aware forbidden-color upper bound for a boundary edge `e = (u i, w) ∈ X` when
    `C j = (toOut (u j)).biUnion (fun g => colAt (otherEnd (u j) g))` has `|C j| ≤ 6`
    and `I = { c | ∀ j, c ∈ C j }` satisfies `3 ≤ |I| ≤ 6`. -/
private lemma k2m_forbidden_colors_le_of_I
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    {m : ℕ} (U : Finset V) (u : Fin m → V)
    (huU : ∀ j, u j ∈ U)
    (hto_le2 : ∀ j, (Finset.univ.filter (fun g : E => G.Incident (u j) g ∧ G.otherEnd (u j) g ∉ U)).card ≤ 2)
    (φ₀ : E → Fin 20)
    (i : Fin m) (e : E) (heu : G.Incident (u i) e) (heo : G.otherEnd (u i) e ∉ U) :
    let D₀ := Finset.univ.filter (fun f : E => G.OutsideSet U f)
    let toOut (v : V) := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
    let X := (Finset.univ.image u).biUnion toOut
    let colAt (z : V) := (D₀.filter (fun f => G.Incident z f)).image φ₀
    let C (j : Fin m) := (toOut (u j)).biUnion (fun g => colAt (G.otherEnd (u j) g))
    let I := Finset.univ.filter (fun c : Fin 20 => ∀ j, c ∈ C j)
    let dU (v : V) := (Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∈ U)).card
    let N1w := D₀.filter (fun f => G.Incident (G.otherEnd (u i) e) f)
    let N1hit := N1w.filter (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u i) e) g) f)
    3 ≤ I.card →
    ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card + N1hit.card * (I.card - 3) ≤
      (C i).card + (4 - dU (G.otherEnd (u i) e)) * 3 := by
  intro D₀ toOut X colAt C I dU N1w N1hit hI3
  let w := G.otherEnd (u i) e
  have hw_notU : w ∉ U := heo
  have hw_inc : G.Incident w e := G.otherEnd_incident heu
  have hw_ne_u : w ≠ u i := G.otherEnd_ne heu
  let N1 (z : V) : Finset E := D₀.filter (fun f => G.Incident z f)
  let N2 (z : V) : Finset E :=
    (Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∉ U)).biUnion
      (fun g => D₀.filter (fun f => G.Incident (G.otherEnd z g) f))
  have hC_le6 : ∀ j, (C j).card ≤ 6 := by
    intro j
    calc (C j).card ≤ ∑ g ∈ toOut (u j), (colAt (G.otherEnd (u j) g)).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ toOut (u j), 3 := by
            apply Finset.sum_le_sum; intro g hg
            have ⟨hgu, _⟩ := (Finset.mem_filter.mp hg).2
            have hgnotO : ¬ G.OutsideSet U g := fun hO => by
              rcases hgu with h | h; exact hO.1 (h ▸ huU j); exact hO.2 (h ▸ huU j)
            exact le_trans Finset.card_image_le (G.card_N1_le U hΔ (G.otherEnd_incident hgu) hgnotO)
      _ = (toOut (u j)).card * 3 := by simp
      _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (hto_le2 j)
  have hI_sub_C : ∀ j, I ⊆ C j := fun j c hc => (Finset.mem_filter.mp hc).2 j
  have hI_le6 : I.card ≤ 6 := by
    have hle := Finset.card_le_card (hI_sub_C i)
    have h6 := hC_le6 i; omega
  let N1miss := N1w.filter (fun g => ¬ ∃ f ∈ X, G.Incident (G.otherEnd w g) f)
  have hpart : N1hit.card + N1miss.card = N1w.card :=
    Finset.card_filter_add_card_filter_not (s := _) (p := _)
  have hN1w_le : N1w.card + dU w ≤ 4 := by
    let toInU := Finset.univ.filter (fun g : E => G.Incident w g ∧ G.otherEnd w g ∈ U)
    have hdisj : Disjoint N1w toInU := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp hg1).1).2
      have ⟨hgw, hgo⟩ := (Finset.mem_filter.mp hg2).2
      rcases G.otherEnd_incident hgw with h | h; exact hgO.1 (h ▸ hgo); exact hgO.2 (h ▸ hgo)
    have hsub : N1w ∪ toInU ⊆ Finset.univ.filter (fun g : E => G.Incident w g) := by
      intro g hg
      rcases Finset.mem_union.mp hg with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
    rw [← Finset.card_union_of_disjoint hdisj]
    exact le_trans (Finset.card_le_card hsub) (hΔ w)
  -- Cover ((D₀.filter (Conflict e)).image φ₀) by C i ∪ (N1hit colors outside I) ∪ (N1miss colors)
  let Hcols := N1hit.biUnion (fun g => colAt (G.otherEnd w g) \ I)
  let Mcols := N1miss.biUnion (fun g => ((N1 (G.otherEnd w g)).erase g).image φ₀)
  have hcov_cols : (D₀.filter (fun f => G.Conflict e f)).image φ₀ ⊆ C i ∪ Hcols ∪ Mcols := by
    intro c hc
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
    have ⟨hfD0, hconf⟩ := Finset.mem_filter.mp hf
    have hcov := G.conflict_outside_cover U (e := e) f hfD0 hconf
    have hN1u : N1 (u i) = ∅ := G.N1_eq_empty_of_mem U (huU i)
    have hends : ((G.ends e).1 = u i ∧ (G.ends e).2 = w) ∨ ((G.ends e).1 = w ∧ (G.ends e).2 = u i) := by
      rcases heu with h1 | h1 <;> rcases hw_inc with h2 | h2
      · exact absurd (h1.trans h2.symm) hw_ne_u.symm
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
      · exact absurd (h1.trans h2.symm) hw_ne_u.symm
    have hmem_raw : f ∈ N1 w ∪ N2 w ∪ N2 (u i) := by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change f ∈ N1 (G.ends e).1 ∪ N1 (G.ends e).2 ∪ N2 (G.ends e).1 ∪ N2 (G.ends e).2 at hcov
        rw [h1, h2, hN1u, Finset.empty_union] at hcov
        rcases Finset.mem_union.mp hcov with hL | hR
        · rcases Finset.mem_union.mp hL with hLL | hLR
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hLL)
          · exact Finset.mem_union_right _ hLR
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
      · change f ∈ N1 (G.ends e).1 ∪ N1 (G.ends e).2 ∪ N2 (G.ends e).1 ∪ N2 (G.ends e).2 at hcov
        rw [h1, h2, hN1u, Finset.union_empty] at hcov
        exact hcov
    have he_toOut : e ∈ toOut (u i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heu, heo⟩
    rcases Finset.mem_union.mp hmem_raw with hL | hR
    · rcases Finset.mem_union.mp hL with hfN1w | hfN2w
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨e, he_toOut, Finset.mem_image_of_mem φ₀ hfN1w⟩))
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hfN2w
        have ⟨hgw, hgo⟩ := (Finset.mem_filter.mp hg).2
        have hgO : G.OutsideSet U g := by
          have hgi := G.otherEnd_incident hgw
          have hne := G.otherEnd_ne hgw
          rcases hgw with h | h
          · refine ⟨h ▸ heo, ?_⟩
            rcases hgi with h2 | h2; exact absurd (h2.trans h.symm) hne; exact h2 ▸ hgo
          · refine ⟨?_, h ▸ heo⟩
            rcases hgi with h2 | h2; exact h2 ▸ hgo; exact absurd (h2.trans h.symm) hne
        have hgN1w : g ∈ N1w := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgw⟩
        by_cases hfg_eq : f = g
        · subst hfg_eq
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨e, he_toOut, Finset.mem_image_of_mem φ₀ hgN1w⟩))
        · by_cases hhit : ∃ f' ∈ X, G.Incident (G.otherEnd w g) f'
          · by_cases hcI : φ₀ f ∈ I
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hI_sub_C i hcI))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hgN1w, hhit⟩,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem φ₀ hfg, hcI⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,
              Finset.mem_filter.mpr ⟨hgN1w, hhit⟩,
              Finset.mem_image_of_mem φ₀ (Finset.mem_erase.mpr ⟨hfg_eq, hfg⟩)⟩)
    · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hR
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem φ₀ hfg⟩))
  have hH_le : Hcols.card ≤ N1hit.card * (6 - I.card) := by
    calc Hcols.card ≤ ∑ g ∈ N1hit, (colAt (G.otherEnd w g) \ I).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ N1hit, (6 - I.card) := by
            apply Finset.sum_le_sum; intro g hg
            obtain ⟨f', hf'X, hf'z⟩ := (Finset.mem_filter.mp hg).2
            obtain ⟨uj, huj_img, hf'to⟩ := Finset.mem_biUnion.mp hf'X
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huj_img
            have ⟨hf'uj, hf'o⟩ := (Finset.mem_filter.mp hf'to).2
            have hgw := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
            have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).2
            have hgo_notU : G.otherEnd w g ∉ U := by
              rcases G.otherEnd_incident hgw with h | h; exact h ▸ hgO.1; exact h ▸ hgO.2
            have hzeq : G.otherEnd w g = G.otherEnd (u j) f' :=
              G.incident_otherEnd_of_ne hf'uj hf'z (fun he => hgo_notU (he ▸ huU j))
            have hcol_sub : colAt (G.otherEnd w g) ⊆ C j := by
              rw [hzeq]; exact Finset.subset_biUnion_of_mem (fun g' => colAt (G.otherEnd (u j) g')) hf'to
            have hsd_sub : colAt (G.otherEnd w g) \ I ⊆ C j \ I := Finset.sdiff_subset_sdiff hcol_sub (le_refl _)
            have hcard_sd : (C j \ I).card = (C j).card - I.card := Finset.card_sdiff_of_subset (hI_sub_C j)
            have hle1 := Finset.card_le_card hsd_sub
            have h6 := hC_le6 j
            omega
      _ = N1hit.card * (6 - I.card) := by simp
  have hM_le : Mcols.card ≤ N1miss.card * 3 := by
    calc Mcols.card ≤ ∑ g ∈ N1miss, (((N1 (G.otherEnd w g)).erase g).image φ₀).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ N1miss, 3 := by
            apply Finset.sum_le_sum; intro g hg
            have hgN1w := (Finset.mem_filter.mp hg).1
            have hgw := (Finset.mem_filter.mp hgN1w).2
            have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp hgN1w).1).2
            have hg_in : g ∈ N1 (G.otherEnd w g) :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, G.otherEnd_incident hgw⟩
            have h1 : (((N1 (G.otherEnd w g)).erase g).image φ₀).card ≤ ((N1 (G.otherEnd w g)).erase g).card :=
              Finset.card_image_le
            rw [Finset.card_erase_of_mem hg_in] at h1
            have hle_deg : (N1 (G.otherEnd w g)).card ≤ G.degree (G.otherEnd w g) :=
              Finset.card_le_card (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
            have h4 := hΔ (G.otherEnd w g)
            omega
      _ = N1miss.card * 3 := by simp
  have hcov_card : ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card ≤ (C i).card + Hcols.card + Mcols.card := by
    have h1 := Finset.card_le_card hcov_cols
    have h2 := Finset.card_union_le (C i ∪ Hcols) Mcols
    have h3 := Finset.card_union_le (C i) Hcols
    omega
  have halg : N1hit.card * (6 - I.card) + N1hit.card * (I.card - 3) = N1hit.card * 3 := by
    rw [← Nat.mul_add]; congr 1; omega
  have hmul_le : (N1hit.card + N1miss.card) * 3 ≤ (4 - dU w) * 3 :=
    Nat.mul_le_mul_right 3 (by omega)
  rw [Nat.add_mul] at hmul_le
  change ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card + N1hit.card * (I.card - 3) ≤ (C i).card + (4 - dU w) * 3; omega

/-- Reusable greedy-completion lemma for `X` after pre-coloring 0, 1, or 2 shared pairs:
    since every `e ∈ X` has `conf_in_X(e) + 4 ≤ |avail D₀ φ₀ e|`, if `P ⊆ X` is already colored
    using at most `2` distinct colors (so `((P.image φ₁)).card ≤ 2`), the remaining edges `X \ P`
    extend greedily to `D₀ ∪ X` with `(X.image φ₂).card ≤ (P.image φ₁).card + (X \ P).card`. -/
private lemma k2m_extend_X_after_precolor
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {D₀ X P : Finset E} {φ₀ φ₁ : E → Fin 20}
    (hφ₁ : G.IsPartialStrongColoring (D₀ ∪ P) φ₁)
    (hagree : ∀ f ∈ D₀, φ₁ f = φ₀ f)
    (hdisj_D0_X : Disjoint D₀ X) (hP_sub : P ⊆ X)
    (hP_cols : (P.image φ₁).card ≤ 2)
    (hX_gap : ∀ e ∈ X, (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card + 4 ≤ (G.avail D₀ φ₀ e).card) :
    ∃ φ₂ : E → Fin 20,
      G.IsPartialStrongColoring (D₀ ∪ X) φ₂ ∧
      (∀ f ∈ D₀, φ₂ f = φ₀ f) ∧
      (∀ f ∈ P, φ₂ f = φ₁ f) ∧
      (X.image φ₂).card ≤ (P.image φ₁).card + (X \ P).card := by
  let X' := X \ P
  have hdisj : Disjoint (D₀ ∪ P) X' := by
    rw [Finset.disjoint_left]; intro f hf1 hf2
    have ⟨hfX, hfP⟩ := Finset.mem_sdiff.mp hf2
    rcases Finset.mem_union.mp hf1 with hD | hP
    · exact Finset.disjoint_left.mp hdisj_D0_X hD hfX
    · exact hfP hP
  obtain ⟨φ₂, hφ₂, hagree2, _⟩ := G.extend_greedy_deg X'.card (D₀ ∪ P) X' φ₁ rfl hφ₁ hdisj (by
    intro e he
    have heX : e ∈ X := (Finset.mem_sdiff.mp he).1
    have hdeg_le : (X'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤
        (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card :=
      Finset.card_le_card (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1,
        (Finset.mem_filter.mp hf).2⟩)
    have hav_sub : G.avail D₀ φ₀ e \ P.image φ₁ ⊆ G.avail (D₀ ∪ P) φ₁ e := by
      intro c hc
      have ⟨hcav, hcnotP⟩ := Finset.mem_sdiff.mp hc
      rw [G.mem_avail_iff]
      intro f hf hcf
      rcases Finset.mem_union.mp hf with hfD0 | hfP
      · rw [hagree f hfD0]; exact (G.mem_avail_iff D₀ φ₀ e c).mp hcav f hfD0 hcf
      · exact fun heq => hcnotP (heq ▸ Finset.mem_image_of_mem φ₁ hfP)
    have h1 := Finset.card_le_card hav_sub
    have h2 : (G.avail D₀ φ₀ e).card - (P.image φ₁).card ≤ (G.avail D₀ φ₀ e \ P.image φ₁).card := by
      have := Finset.card_sdiff_add_card_inter (G.avail D₀ φ₀ e) (P.image φ₁)
      have := Finset.card_le_card (Finset.inter_subset_right : G.avail D₀ φ₀ e ∩ P.image φ₁ ⊆ P.image φ₁)
      omega
    have hgap := hX_gap e heX
    omega)
  have hunion : (D₀ ∪ P) ∪ X' = D₀ ∪ X := by
    ext f; simp only [X', Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨h, _⟩); exact Or.inl h; exact Or.inr (hP_sub h); exact Or.inr h
    · rintro (h | h); exact Or.inl (Or.inl h); by_cases hp : f ∈ P; exact Or.inl (Or.inr hp); exact Or.inr ⟨h, hp⟩
  refine ⟨φ₂, hunion ▸ hφ₂, fun f hf => (hagree2 f (Finset.mem_union_left _ hf)).trans (hagree f hf),
    fun f hf => hagree2 f (Finset.mem_union_right _ hf), ?_⟩
  have himg_sub : X.image φ₂ ⊆ P.image φ₁ ∪ X'.image φ₂ := by
    intro c hc
    obtain ⟨f, hfX, rfl⟩ := Finset.mem_image.mp hc
    by_cases hfP : f ∈ P
    · rw [hagree2 f (Finset.mem_union_right _ hfP)]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ₁ hfP)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂ (Finset.mem_sdiff.mpr ⟨hfX, hfP⟩))
  calc (X.image φ₂).card ≤ (P.image φ₁ ∪ X'.image φ₂).card := Finset.card_le_card himg_sub
    _ ≤ (P.image φ₁).card + (X'.image φ₂).card := Finset.card_union_le _ _
    _ ≤ (P.image φ₁).card + X'.card := Nat.add_le_add (le_refl _) Finset.card_image_le

/-- Helper: in any `X` with `dU(outer) = 1` for all `e ∈ X` (`∀ f ∈ X, dU (outer f) = 1`),
    every external conflict of `e = (u i, w) ∈ X` corresponds injectively to an edge in `N1hit`! -/
private lemma ext_conf_le_N1hit_of_all_dU_one
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (_hsimp : G.IsSimple)
    {m : ℕ} (U : Finset V) (u : Fin m → V)
    (huU : ∀ j, u j ∈ U) (hu_inj : Function.Injective u)
    (hno_u : ∀ i j, ¬ G.Adj (u i) (u j))
    (hdU1 : ∀ j, ∀ f ∈ Finset.univ.filter (fun g : E => G.Incident (u j) g ∧ G.otherEnd (u j) g ∉ U),
      (Finset.univ.filter (fun g : E => G.Incident (G.otherEnd (u j) f) g ∧ G.otherEnd (G.otherEnd (u j) f) g ∈ U)).card = 1)
    (i : Fin m) (e : E) (heu : G.Incident (u i) e) (heo : G.otherEnd (u i) e ∉ U) :
    let D₀ := Finset.univ.filter (fun f : E => G.OutsideSet U f)
    let toOut (v : V) := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
    let X := (Finset.univ.image u).biUnion toOut
    let w := G.otherEnd (u i) e
    let N1hit := (D₀.filter (fun g => G.Incident w g)).filter
      (fun g => ∃ f ∈ X, G.Incident (G.otherEnd w g) f)
    (X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f)).card ≤ N1hit.card := by
  intro D₀ toOut X w N1hit
  have hw_notU : w ∉ U := heo
  let S := X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f)
  -- Helper: if two edges in X share the same outer vertex z ∉ U, they are equal (from dU z = 1)!
  have hunique_at_outer : ∀ (j₁ j₂ : Fin m) (f₁ f₂ : E),
      f₁ ∈ toOut (u j₁) → f₂ ∈ toOut (u j₂) →
      G.otherEnd (u j₁) f₁ = G.otherEnd (u j₂) f₂ → f₁ = f₂ := by
    intro j₁ j₂ f₁ f₂ hf1 hf2 heq_o
    have ⟨h1u, _⟩ := (Finset.mem_filter.mp hf1).2
    have ⟨h2u, _⟩ := (Finset.mem_filter.mp hf2).2
    let z := G.otherEnd (u j₁) f₁
    have h1_in : f₁ ∈ Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∈ U) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident h1u, ?_⟩
      rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident h1u) h1u (G.otherEnd_ne h1u).symm]; exact huU j₁
    have h2_in : f₂ ∈ Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∈ U) := by
      have h2z : G.Incident z f₂ := by dsimp only [z]; rw [heq_o]; exact G.otherEnd_incident h2u
      have h2ne : u j₂ ≠ z := by dsimp only [z]; rw [heq_o]; exact (G.otherEnd_ne h2u).symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2z, ?_⟩
      rw [← G.incident_otherEnd_of_ne h2z h2u h2ne]
      exact huU j₂
    have hcard1 : (Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∈ U)).card = 1 := hdU1 j₁ f₁ hf1
    exact Finset.card_le_one.mp hcard1.le f₁ h1_in f₂ h2_in
  -- Map each g ∈ N1hit to the unique f ∈ X incident to otherEnd w g (so S ⊆ N1hit.biUnion ...)
  have hsub : S ⊆ N1hit.biUnion (fun g => X.filter (fun f => G.Incident (G.otherEnd w g) f)) := by
    intro f hf
    have ⟨hfX, hnoti, hconf⟩ := Finset.mem_filter.mp hf
    obtain ⟨uj, huj_img, hfto⟩ := Finset.mem_biUnion.mp hfX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huj_img
    have ⟨hfuj, hfo⟩ := (Finset.mem_filter.mp hfto).2
    let w' := G.otherEnd (u j) f
    have hw_inc : G.Incident w e := G.otherEnd_incident heu
    have hw'_inc : G.Incident w' f := G.otherEnd_incident hfuj
    have hji : j ≠ i := fun h => hnoti (h ▸ hfuj)
    have huji : u j ≠ u i := fun h => hji (hu_inj h)
    have he_toOut : e ∈ toOut (u i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heu, heo⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hconf
    have ha_cases : a = u i ∨ a = w := by
      by_cases h : a = u i; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne heu ha h)
    have hb_cases : b = u j ∨ b = w' := by
      by_cases h : b = u j; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne hfuj hb h)
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · rcases hab with h | h; exact absurd h.symm huji; exact absurd h (hno_u i j)
    · rcases hab with h | h
      · have hw'_notU : w' ∉ U := hfo; exact absurd (h ▸ huU i) hw'_notU
      · obtain ⟨g, hgu, _, hgo⟩ := exists_edge_between G h
        have hg_to : g ∈ toOut (u i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo ▸ hfo⟩
        have hgf : g = f := hunique_at_outer i j g f hg_to hfto hgo
        exact absurd (hgf ▸ hgu) hnoti
    · rcases hab with h | h
      · exact absurd (h ▸ huU j) hw_notU
      · obtain ⟨g, hgw, hguj, hgo⟩ := exists_edge_between G h
        have hgo' : G.otherEnd (u j) g = w :=
          (G.incident_otherEnd_of_ne hguj hgw (fun he => hw_notU (he ▸ huU j))).symm
        have hg_to : g ∈ toOut (u j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hguj, hgo' ▸ heo⟩
        have hge : g = e := hunique_at_outer j i g e hg_to he_toOut hgo'
        exact absurd (hge ▸ hguj) (fun h1 => huji (G.incident_otherEnd_of_ne hw_inc h1 (fun he => hw_notU (he ▸ huU j)) |>.trans
          (G.incident_otherEnd_of_ne hw_inc heu (fun he => hw_notU (he ▸ huU i))).symm))
    · rcases hab with h | h
      · have hef : e = f := hunique_at_outer i j e f he_toOut hfto h
        exact absurd (hef ▸ heu) hnoti
      · obtain ⟨g, hgw, hgw', hgo⟩ := exists_edge_between G h
        have hgO : G.OutsideSet U g := by
          have hne := G.otherEnd_ne hgw
          rcases hgw with h1 | h1
          · refine ⟨h1 ▸ heo, ?_⟩
            rcases hgw' with h2 | h2; exact absurd (h2.trans h1.symm) (hgo ▸ hne); exact h2 ▸ hfo
          · refine ⟨?_, h1 ▸ heo⟩
            rcases hgw' with h2 | h2; exact h2 ▸ hfo; exact absurd (h2.trans h1.symm) (hgo ▸ hne)
        have hg_hit : g ∈ N1hit := Finset.mem_filter.mpr ⟨
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgw⟩,
          ⟨f, hfX, hgo ▸ hw'_inc⟩⟩
        exact Finset.mem_biUnion.mpr ⟨g, hg_hit, Finset.mem_filter.mpr ⟨hfX, hgo ▸ hw'_inc⟩⟩
  calc S.card ≤ (N1hit.biUnion (fun g => X.filter (fun f => G.Incident (G.otherEnd w g) f))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ g ∈ N1hit, (X.filter (fun f => G.Incident (G.otherEnd w g) f)).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ N1hit, 1 := by
          apply Finset.sum_le_sum; intro g hg
          refine Finset.card_le_one.mpr ?_
          intro f₁ hf1 f₂ hf2
          have ⟨hf1X, hf1z⟩ := Finset.mem_filter.mp hf1
          have ⟨hf2X, hf2z⟩ := Finset.mem_filter.mp hf2
          obtain ⟨u1, hu1_img, hf1to⟩ := Finset.mem_biUnion.mp hf1X
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hu1_img
          obtain ⟨u2, hu2_img, hf2to⟩ := Finset.mem_biUnion.mp hf2X
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hu2_img
          have hgw := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
          have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).2
          have hz_notU : G.otherEnd w g ∉ U := by
            rcases G.otherEnd_incident hgw with h | h; exact h ▸ hgO.1; exact h ▸ hgO.2
          have ho1 : G.otherEnd (u j₁) f₁ = G.otherEnd w g :=
            (G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf1to).2.1 hf1z (fun h => hz_notU (h ▸ huU j₁))).symm
          have ho2 : G.otherEnd (u j₂) f₂ = G.otherEnd w g :=
            (G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf2to).2.1 hf2z (fun h => hz_notU (h ▸ huU j₂))).symm
          exact hunique_at_outer j₁ j₂ f₁ f₂ hf1to hf2to (ho1.trans ho2.symm)
    _ = N1hit.card := by simp

/-! ### Part 2: Unconditional Induced `K_{2,4}` Reduction at `k = 20` -/

set_option maxHeartbeats 800000 in
/--
**Induced `K_{2,4}` Reduction Theorem at `k = 20` (`Δ ≤ 4`, Unconditional):**
Let `G` be a finite simple graph with `Δ(G) ≤ 4` containing an induced `K_{2,4}` with bipartition
`{a₁, a₂}` and `{u 0, u 1, u 2, u 3}` (without assuming 4-regularity or triangle-freeness).
If `G - U` admits a strong 20-edge-coloring, then `G` admits a strong 20-edge-coloring.
-/
theorem k24_reduction_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (a₁ a₂ : V) (u : Fin 4 → V)
    (ha12 : a₁ ≠ a₂) (hu_inj : Function.Injective u)
    (hau : ∀ i, a₁ ≠ u i ∧ a₂ ≠ u i)
    (h_a1u : ∀ i, G.Adj a₁ (u i)) (h_a2u : ∀ i, G.Adj a₂ (u i))
    (hno_a : ¬ G.Adj a₁ a₂) (hno_u : ∀ i j, ¬ G.Adj (u i) (u j))
    (hcol : (G.deleteVertices ({a₁, a₂} ∪ Finset.univ.image u)).HasStrongColoring 20) :
    G.HasStrongColoring 20 := by
  let U : Finset V := {a₁, a₂} ∪ Finset.univ.image u
  have ha1U : a₁ ∈ U := Finset.mem_union_left _ (by simp)
  have ha2U : a₂ ∈ U := Finset.mem_union_left _ (by simp)
  have huU : ∀ i, u i ∈ U := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  obtain ⟨φ₀, hφ₀⟩ := G.partialColoring_of_deleteVertices U (by omega : 0 < 20) hcol
  let toOut (v : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
  have hto_a1 : toOut a₁ = ∅ := by
    have hcard := card_edges_to_outside_le G hΔ U a₁ (Finset.univ.image u)
      (fun w hw => Finset.mem_union_right _ hw)
      (fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact h_a1u i)
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcard
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  have hto_a2 : toOut a₂ = ∅ := by
    have hcard := card_edges_to_outside_le G hΔ U a₂ (Finset.univ.image u)
      (fun w hw => Finset.mem_union_right _ hw)
      (fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact h_a2u i)
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcard
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  have hto_u_le2 : ∀ i, (toOut (u i)).card ≤ 2 := by
    intro i
    have hcard := card_edges_to_outside_le G hΔ U (u i) {a₁, a₂}
      (fun w hw => Finset.mem_union_left _ hw)
      (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | h2
        · exact G.adj_symm (h_a1u i)
        · rw [Finset.mem_singleton.mp h2]; exact G.adj_symm (h_a2u i))
    rw [Finset.card_pair ha12] at hcard; omega
  let X : Finset E := (Finset.univ.image u).biUnion toOut
  let Y : Finset E := Finset.univ.filter (fun e => (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U)
  have hX_le8 : X.card ≤ 8 := by
    calc X.card ≤ ∑ v ∈ Finset.univ.image u, (toOut v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Finset.univ.image u, 2 := by
            apply Finset.sum_le_sum; intro v hv
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hto_u_le2 i
      _ = 2 * (Finset.univ.image u).card := by simp [mul_comm]
      _ = 8 := by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  -- Every edge in Y joins some a_r to some u i (hence Y.card = 8 and at most 2 edges per u i!)
  have hY_mem_form : ∀ e ∈ Y, ∃ i : Fin 4, G.Incident (u i) e ∧ (G.Incident a₁ e ∨ G.Incident a₂ e) := by
    intro e he
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
    have hne := G.loopless e
    have hadj : G.Adj (G.ends e).1 (G.ends e).2 := ⟨e, Or.inl rfl⟩
    rcases Finset.mem_union.mp h1 with h1a | h1u <;> rcases Finset.mem_union.mp h2 with h2a | h2u
    · rcases Finset.mem_insert.mp h1a with h1' | h1' <;> rcases Finset.mem_insert.mp h2a with h2' | h2'
      · exact absurd (h1'.trans h2'.symm) hne
      · rw [Finset.mem_singleton] at h2'; rw [h1', h2'] at hadj; exact absurd hadj hno_a
      · rw [Finset.mem_singleton] at h1'; rw [h1', h2'] at hadj; exact absurd (G.adj_symm hadj) hno_a
      · rw [Finset.mem_singleton] at h1' h2'; rw [h1', h2'] at hne; exact absurd rfl hne
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2u
      refine ⟨i, Or.inr hi, ?_⟩
      rcases Finset.mem_insert.mp h1a with h1' | h1'
      · exact Or.inl (Or.inl h1'.symm)
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1').symm)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1u
      refine ⟨i, Or.inl hi, ?_⟩
      rcases Finset.mem_insert.mp h2a with h2' | h2'
      · exact Or.inl (Or.inr h2'.symm)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp h2').symm)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1u
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2u
      rw [← hi, ← hj] at hadj; exact absurd hadj (hno_u i j)
  have hY_per_u_le2 : ∀ i : Fin 4, (Y.filter (fun e => G.Incident (u i) e)).card ≤ 2 := by
    intro i
    have hsub : (Y.filter (fun e => G.Incident (u i) e)).image (fun e => G.otherEnd (u i) e) ⊆ {a₁, a₂} := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      have ⟨heY, heui⟩ := Finset.mem_filter.mp he
      obtain ⟨j, heuj, har⟩ := hY_mem_form e heY
      rcases har with ha1 | ha2
      · have hne : a₁ ≠ u i := (hau i).1
        rw [← G.incident_otherEnd_of_ne heui ha1 hne]; simp
      · have hne : a₂ ≠ u i := (hau i).2
        rw [← G.incident_otherEnd_of_ne heui ha2 hne]; simp
    have hinj : Set.InjOn (fun e => G.otherEnd (u i) e) (Y.filter (fun e => G.Incident (u i) e)) := by
      intro e₁ he1 e₂ he2 hEq
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      have ho1 := G.otherEnd_incident h1
      dsimp only at hEq
      have ho2 : G.Incident (G.otherEnd (u i) e₁) e₂ := by rw [hEq]; exact G.otherEnd_incident h2
      exact simple_eq_of_incident_both G hsimp (G.otherEnd_ne h1).symm h1 ho1 h2 ho2
    rw [← Finset.card_image_of_injOn hinj]
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair ha12])
  -- Disjointness & partition: D₀ ∪ X ∪ Y = Finset.univ
  have hdisj_D0_X : Disjoint D₀ X := by
    rw [Finset.disjoint_left]; intro e hD hX
    have hO := (Finset.mem_filter.mp hD).2
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rcases (Finset.mem_filter.mp hto).2.1 with h | h
    · exact hO.1 (h ▸ huU i)
    · exact hO.2 (h ▸ huU i)
  have hdisj_D0_Y : Disjoint D₀ Y := by
    rw [Finset.disjoint_left]; intro e hD hY
    exact (Finset.mem_filter.mp hD).2.1 (Finset.mem_filter.mp hY).2.1
  have hdisj_X_Y : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro e hX hY
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have ⟨heu, heo⟩ := (Finset.mem_filter.mp hto).2
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hY).2
    rcases G.otherEnd_incident heu with h | h
    · exact heo (h ▸ h1)
    · exact heo (h ▸ h2)
  have hpart_univ : D₀ ∪ X ∪ Y = Finset.univ := by
    ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
    · left; right
      have hne := G.loopless e
      have hto : e ∈ toOut (G.ends e).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ?_⟩
        rw [← G.incident_otherEnd_of_ne (Or.inl rfl) (Or.inr rfl) hne.symm]; exact h2
      rcases Finset.mem_union.mp h1 with ha | hu_m
      · rcases Finset.mem_insert.mp ha with h1' | h1'
        · rw [h1', hto_a1] at hto; exact absurd hto (Finset.notMem_empty _)
        · rw [Finset.mem_singleton.mp h1', hto_a2] at hto; exact absurd hto (Finset.notMem_empty _)
      · exact Finset.mem_biUnion.mpr ⟨(G.ends e).1, hu_m, hto⟩
    · left; right
      have hne := G.loopless e
      have hto : e ∈ toOut (G.ends e).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ?_⟩
        rw [← G.incident_otherEnd_of_ne (Or.inr rfl) (Or.inl rfl) hne]; exact h1
      rcases Finset.mem_union.mp h2 with ha | hu_m
      · rcases Finset.mem_insert.mp ha with h2' | h2'
        · rw [h2', hto_a1] at hto; exact absurd hto (Finset.notMem_empty _)
        · rw [Finset.mem_singleton.mp h2', hto_a2] at hto; exact absurd hto (Finset.notMem_empty _)
      · exact Finset.mem_biUnion.mpr ⟨(G.ends e).2, hu_m, hto⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
  -- Define C i, I, colAt, dU
  let colAt (z : V) : Finset (Fin 20) := (D₀.filter (fun f => G.Incident z f)).image φ₀
  let C (i : Fin 4) : Finset (Fin 20) := (toOut (u i)).biUnion (fun g => colAt (G.otherEnd (u i) g))
  let I : Finset (Fin 20) := Finset.univ.filter (fun c : Fin 20 => ∀ i, c ∈ C i)
  let dU (v : V) : ℕ := (Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∈ U)).card
  have hC_le6 : ∀ i, (C i).card ≤ 6 := by
    intro i
    calc (C i).card ≤ ∑ g ∈ toOut (u i), (colAt (G.otherEnd (u i) g)).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ toOut (u i), 3 := by
            apply Finset.sum_le_sum; intro g hg
            have ⟨hgu, _⟩ := (Finset.mem_filter.mp hg).2
            have hgnotO : ¬ G.OutsideSet U g := fun hO => by
              rcases hgu with h | h; exact hO.1 (h ▸ huU i); exact hO.2 (h ▸ huU i)
            exact le_trans Finset.card_image_le (G.card_N1_le U hΔ (G.otherEnd_incident hgu) hgnotO)
      _ = (toOut (u i)).card * 3 := by simp
      _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (hto_u_le2 i)
  have hI_sub_C : ∀ i, I ⊆ C i := fun i c hc => (Finset.mem_filter.mp hc).2 i
  have hI_le6 : I.card ≤ 6 := le_trans (Finset.card_le_card (hI_sub_C 0)) (hC_le6 0)
  -- Master Y-completion lemma: ANY coloring φ₁ on D₀ ∪ X agreeing with φ₀ on D₀ with
  -- I.card + (X.image φ₁).card ≤ 12 (and (X.image φ₁).card ≤ 8) extends to ALL of G via Hall SDR on Y!
  have hfinish_Y : ∀ φ₁ : E → Fin 20,
      G.IsPartialStrongColoring (D₀ ∪ X) φ₁ →
      (∀ f ∈ D₀, φ₁ f = φ₀ f) →
      (X.image φ₁).card ≤ 8 →
      I.card + (X.image φ₁).card ≤ 12 →
      G.HasStrongColoring 20 := by
    intro φ₁ hφ₁ hagree1 hX_c8 hI_sum12
    have hdisj_DX_Y : Disjoint (D₀ ∪ X) Y := Finset.disjoint_union_left.mpr ⟨hdisj_D0_Y, hdisj_X_Y⟩
    -- For every e ∈ Y incident to u i: Finset.univ \ (C i ∪ X.image φ₁) ⊆ G.avail (D₀ ∪ X) φ₁ e
    have hY_avail_sup : ∀ e ∈ Y, ∀ i : Fin 4, G.Incident (u i) e →
        Finset.univ \ (C i ∪ X.image φ₁) ⊆ G.avail (D₀ ∪ X) φ₁ e := by
      intro e heY i heui c hc
      have hcnot : c ∉ C i ∪ X.image φ₁ := (Finset.mem_sdiff.mp hc).2
      rw [G.mem_avail_iff]
      intro f hf hconf
      rcases Finset.mem_union.mp hf with hfD0 | hfX
      · rw [hagree1 f hfD0]
        intro hceq
        have hcov := G.conflict_outside_cover U (e := e) f hfD0 hconf
        obtain ⟨j, heuj, har⟩ := hY_mem_form e heY
        have hjeq : j = i := by
          by_contra hne
          have h1 : G.Incident (u i) e := heui
          have h2 : G.Incident (u j) e := heuj
          have h3 : (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U := (Finset.mem_filter.mp heY).2
          have huji : u j ≠ u i := fun h => hne (hu_inj h)
          have hother : G.otherEnd (u i) e = u j := (G.incident_otherEnd_of_ne h1 h2 huji).symm
          rcases har with ha | ha
          · exact (hau j).1 (by
              have h4 : G.otherEnd (u i) e = a₁ := (G.incident_otherEnd_of_ne h1 ha (hau i).1).symm
              exact h4.symm.trans hother)
          · exact (hau j).2 (by
              have h4 : G.otherEnd (u i) e = a₂ := (G.incident_otherEnd_of_ne h1 ha (hau i).2).symm
              exact h4.symm.trans hother)
        let a_v := G.otherEnd (u i) e
        have ha_toOut : toOut a_v = ∅ := by
          rcases har with ha | ha
          · have : a_v = a₁ := (G.incident_otherEnd_of_ne heui ha (hau i).1).symm; rw [this]; exact hto_a1
          · have : a_v = a₂ := (G.incident_otherEnd_of_ne heui ha (hau i).2).symm; rw [this]; exact hto_a2
        have ha_U : a_v ∈ U := by
          rcases har with ha | ha
          · have : a_v = a₁ := (G.incident_otherEnd_of_ne heui ha (hau i).1).symm; rw [this]; exact ha1U
          · have : a_v = a₂ := (G.incident_otherEnd_of_ne heui ha (hau i).2).symm; rw [this]; exact ha2U
        have hends : ((G.ends e).1 = u i ∧ (G.ends e).2 = a_v) ∨ ((G.ends e).1 = a_v ∧ (G.ends e).2 = u i) := by
          have ha_inc := G.otherEnd_incident heui
          have hne := G.otherEnd_ne heui
          rcases heui with h1 | h1 <;> rcases ha_inc with h2 | h2
          · exact absurd (h1.trans h2.symm) hne.symm
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
          · exact absurd (h1.trans h2.symm) hne.symm
        have hmem_N2u : f ∈ (toOut (u i)).biUnion (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd (u i) g) f')) := by
          have hN1u := G.N1_eq_empty_of_mem U (huU i)
          have hN1a := G.N1_eq_empty_of_mem U ha_U
          rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [h1, h2] at hcov
            rw [hN1u, hN1a, Finset.empty_union, Finset.empty_union] at hcov
            rcases Finset.mem_union.mp hcov with hL | hR
            · exact hL
            · obtain ⟨g, hg, _⟩ := Finset.mem_biUnion.mp hR
              change g ∈ toOut a_v at hg; rw [ha_toOut] at hg; exact absurd hg (Finset.notMem_empty _)
          · simp only [h1, h2] at hcov
            rw [hN1u, hN1a, Finset.empty_union, Finset.empty_union] at hcov
            rcases Finset.mem_union.mp hcov with hL | hR
            · obtain ⟨g, hg, _⟩ := Finset.mem_biUnion.mp hL
              change g ∈ toOut a_v at hg; rw [ha_toOut] at hg; exact absurd hg (Finset.notMem_empty _)
            · exact hR
        obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hmem_N2u
        exact hcnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg, hceq ▸ Finset.mem_image_of_mem φ₀ hfg⟩))
      · exact fun hceq => hcnot (Finset.mem_union_right _ (hceq ▸ Finset.mem_image_of_mem φ₁ hfX))
    obtain ⟨φ₂, hφ₂, _⟩ := G.extend_by_sdr hφ₁ hdisj_DX_Y (by
      intro T hT
      by_cases hTe : T = ∅
      · subst hTe; simp
      · obtain ⟨e₀, he₀T⟩ := Finset.ne_empty_iff_nonempty.mp hTe
        obtain ⟨i₀, hi₀, _⟩ := hY_mem_form e₀ (hT he₀T)
        by_cases hT6 : T.card ≤ 6
        · have hsub := hY_avail_sup e₀ (hT he₀T) i₀ hi₀
          have hle1 : (Finset.univ \ (C i₀ ∪ X.image φ₁)).card ≤ (T.biUnion (G.avail (D₀ ∪ X) φ₁)).card :=
            Finset.card_le_card (le_trans hsub (Finset.subset_biUnion_of_mem _ he₀T))
          have hsd : (Finset.univ \ (C i₀ ∪ X.image φ₁)).card = 20 - (C i₀ ∪ X.image φ₁).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hu := Finset.card_union_le (C i₀) (X.image φ₁)
          have h6 := hC_le6 i₀
          omega
        · -- T.card ≥ 7: since each u i has ≤ 2 edges in Y, T MUST hit ALL 4 groups u 0, u 1, u 2, u 3!
          have hhit_all : ∀ i : Fin 4, ∃ e ∈ T, G.Incident (u i) e := by
            intro i
            by_contra hno; push Not at hno
            have hT_sub : T ⊆ (Finset.univ.erase i).biUnion (fun j => Y.filter (fun e => G.Incident (u j) e)) := by
              intro e heT
              obtain ⟨j, hj, _⟩ := hY_mem_form e (hT heT)
              have hji : j ≠ i := fun heq => hno e heT (heq ▸ hj)
              exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
                Finset.mem_filter.mpr ⟨hT heT, hj⟩⟩
            have hle : T.card ≤ 6 := by
              calc T.card ≤ ((Finset.univ.erase i).biUnion (fun j => Y.filter (fun e => G.Incident (u j) e))).card :=
                    Finset.card_le_card hT_sub
                _ ≤ ∑ j ∈ Finset.univ.erase i, (Y.filter (fun e => G.Incident (u j) e)).card := Finset.card_biUnion_le
                _ ≤ ∑ _j ∈ Finset.univ.erase i, 2 := Finset.sum_le_sum (fun j _ => hY_per_u_le2 j)
                _ = 2 * (Finset.univ.erase i).card := by simp [mul_comm]
                _ = 6 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          -- Therefore Finset.univ \ (I ∪ X.image φ₁) ⊆ T.biUnion avail!
          have hsub_all : Finset.univ \ (I ∪ X.image φ₁) ⊆ T.biUnion (G.avail (D₀ ∪ X) φ₁) := by
            intro c hc
            have hcnot := (Finset.mem_sdiff.mp hc).2
            have hcnotI : c ∉ I := fun h => hcnot (Finset.mem_union_left _ h)
            have hcnotX : c ∉ X.image φ₁ := fun h => hcnot (Finset.mem_union_right _ h)
            have hex_i : ∃ i : Fin 4, c ∉ C i := by
              by_contra hall; push Not at hall
              exact hcnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
            obtain ⟨i, hci⟩ := hex_i
            obtain ⟨e, heT, heui⟩ := hhit_all i
            exact Finset.mem_biUnion.mpr ⟨e, heT, hY_avail_sup e (hT heT) i heui
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2; exact hci h1; exact hcnotX h2⟩)⟩
          have hle1 := Finset.card_le_card hsub_all
          have hsd : (Finset.univ \ (I ∪ X.image φ₁)).card = 20 - (I ∪ X.image φ₁).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hu := Finset.card_union_le I (X.image φ₁)
          have hY_le8 : Y.card ≤ 8 := by
            have hsubY : Y ⊆ Finset.univ.biUnion (fun i : Fin 4 => Y.filter (fun e => G.Incident (u i) e)) := by
              intro e he; obtain ⟨i, hi, _⟩ := hY_mem_form e he
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hi⟩⟩
            calc Y.card ≤ _ := Finset.card_le_card hsubY
              _ ≤ ∑ i : Fin 4, (Y.filter (fun e => G.Incident (u i) e)).card := Finset.card_biUnion_le
              _ ≤ ∑ _i : Fin 4, 2 := Finset.sum_le_sum (fun i _ => hY_per_u_le2 i)
              _ = 8 := by simp
          have hT_le8 : T.card ≤ 8 := le_trans (Finset.card_le_card hT) hY_le8
          omega)
    exact ⟨φ₂, G.isStrongColoring_of_partial_univ (hpart_univ ▸ hφ₂)⟩
  -- Universal gap bound for every e ∈ X: conf_in_X(e) + 4 ≤ |avail D₀ φ₀ e|
  have hX_ext_bound : ∀ (i : Fin 4) (e : E), e ∈ toOut (u i) →
      5 + (X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f)).card +
        2 * (dU (G.otherEnd (u i) e) - 1) ≤ (G.avail D₀ φ₀ e).card := by
    intro i e he
    have ⟨heu, heo⟩ := (Finset.mem_filter.mp he).2
    exact k2m_boundary_avail_and_ext_conf G hΔ U u huU hu_inj hno_u hto_u_le2 φ₀ i e heu heo
  have hX_gap : ∀ e ∈ X, (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card + 4 ≤ (G.avail D₀ φ₀ e).card := by
    intro e heX
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp heX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hX_ext_bound i e hto
    have hsub : X.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆
        (toOut (u i)).erase e ∪ X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f) := by
      intro f hf
      have ⟨hfX, hfne, hcf⟩ := Finset.mem_filter.mp hf
      by_cases hfi : G.Incident (u i) f
      · obtain ⟨v', hv', hf'to⟩ := Finset.mem_biUnion.mp hfX
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
        have ⟨hfuj, hfo⟩ := (Finset.mem_filter.mp hf'to).2
        have hji : j = i := by
          by_contra hne
          have hother : G.otherEnd (u j) f = u i :=
            (G.incident_otherEnd_of_ne hfuj hfi (fun h => hne (hu_inj h.symm))).symm
          exact hfo (hother ▸ huU i)
        subst hji
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfne, hf'to⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfX, hfi, hcf⟩)
    have hle1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have her : ((toOut (u i)).erase e).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hto]; have := hto_u_le2 i; omega
    omega
  -- Every e ∈ X has avail D₀ φ₀ e ⊆ Finset.univ \ I!
  have hX_avail_sub_compl_I : ∀ e ∈ X, G.avail D₀ φ₀ e ⊆ Finset.univ \ I := by
    intro e heX c hc
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp heX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcI => ?_⟩
    have hcCi : c ∈ C i := hI_sub_C i hcI
    obtain ⟨g, hg_to, hcg⟩ := Finset.mem_biUnion.mp hcCi
    obtain ⟨f, hf_flt, rfl⟩ := Finset.mem_image.mp hcg
    have ⟨hfD0, hfgw⟩ := Finset.mem_filter.mp hf_flt
    have hconf : G.Conflict e f := by
      have ⟨heu, _⟩ := (Finset.mem_filter.mp hto).2
      have ⟨hgu, _⟩ := (Finset.mem_filter.mp hg_to).2
      refine ⟨u i, G.otherEnd (u i) g, heu, hfgw, Or.inr ?_⟩
      exact (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
    exact (G.mem_avail_iff D₀ φ₀ e (φ₀ f)).mp hc f hfD0 hconf rfl
  -- Now split on I.card + X.card ≤ 12 (covers |I| ≤ 4, AND |I| = 5 with |X| ≤ 7, AND |I| = 6 with |X| ≤ 6)!
  by_cases hEasy : I.card + X.card ≤ 12
  · obtain ⟨φ₁, hφ₁, hagree1, _, hcols1⟩ := k2m_extend_X_after_precolor G (P := ∅)
      (by simpa using hφ₀) (fun _ _ => rfl) hdisj_D0_X (Finset.empty_subset _) (by simp) hX_gap
    simp only [Finset.image_empty, Finset.card_empty, Finset.sdiff_empty, zero_add] at hcols1
    exact hfinish_Y φ₁ hφ₁ hagree1 (by omega) (by omega)
  -- Otherwise I.card ∈ {5, 6} and X.card = 8 (wait: if I.card = 6, we immediately prove X.card = 8 too!)
  -- First, in both I.card = 5 (with X.card = 8) and I.card = 6: every toOut (u i) has card = 2 and X.card = 8!
  have hI_ge5 : 5 ≤ I.card := by omega
  have hto_eq2 : ∀ i : Fin 4, (toOut (u i)).card = 2 := by
    intro i
    have hle := hto_u_le2 i
    by_contra hne
    have hle1 : (toOut (u i)).card ≤ 1 := by omega
    have hCi_le3 : (C i).card ≤ 3 := by
      calc (C i).card ≤ ∑ g ∈ toOut (u i), (colAt (G.otherEnd (u i) g)).card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ toOut (u i), 3 := by
              apply Finset.sum_le_sum; intro g hg
              have ⟨hgu, _⟩ := (Finset.mem_filter.mp hg).2
              have hgnotO : ¬ G.OutsideSet U g := fun hO => by
                rcases hgu with h | h; exact hO.1 (h ▸ huU i); exact hO.2 (h ▸ huU i)
              exact le_trans Finset.card_image_le (G.card_N1_le U hΔ (G.otherEnd_incident hgu) hgnotO)
        _ = (toOut (u i)).card * 3 := by simp
        _ ≤ 3 := by omega
    have := Finset.card_le_card (hI_sub_C i); omega
  have hdisj_toOut : ∀ i j : Fin 4, i ≠ j → Disjoint (toOut (u i)) (toOut (u j)) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro e he1 he2
    have ⟨h1u, h1o⟩ := (Finset.mem_filter.mp he1).2
    have ⟨h2u, _⟩ := (Finset.mem_filter.mp he2).2
    have hother : G.otherEnd (u i) e = u j :=
      (G.incident_otherEnd_of_ne h1u h2u (fun h => hij (hu_inj h.symm))).symm
    exact h1o (hother ▸ huU j)
  have hX_eq8 : X.card = 8 := by
    have hpw : (Finset.univ.image u : Set V).PairwiseDisjoint toOut := by
      intro v₁ hv1 v₂ hv2 hne
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv2
      exact hdisj_toOut i₁ i₂ (fun h => hne (congrArg u h))
    dsimp only [X]
    rw [Finset.card_biUnion hpw]
    calc ∑ v ∈ Finset.univ.image u, (toOut v).card
        = ∑ _v ∈ Finset.univ.image u, 2 := Finset.sum_congr rfl (fun v hv => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hto_eq2 i)
      _ = 8 := by simp [Finset.card_image_of_injective _ hu_inj]
  -- Helper: from any non-conflicting pair e₁, e₂ ∈ X sharing c₁ ∈ avail(e₁) ∩ avail(e₂),
  -- we get a coloring of D₀ ∪ X with at most 7 colors (which finishes |I| = 5!).
  have hfinish_one_pair : (I.card = 5) →
      (∃ e₁ ∈ X, ∃ e₂ ∈ X, e₁ ≠ e₂ ∧ ¬ G.Conflict e₁ e₂ ∧
        ∃ c : Fin 20, c ∈ G.avail D₀ φ₀ e₁ ∧ c ∈ G.avail D₀ φ₀ e₂) →
      G.HasStrongColoring 20 := by
    rintro hI5 ⟨e₁, he1X, e₂, he2X, hne12, hnconf12, c, hc1, hc2⟩
    have he1D0 : e₁ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_X he1X
    have he2D0 : e₂ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_X he2X
    have hpair := G.extend_pair_same_color hφ₀ he1D0 he2D0 hne12 hnconf12 hc1 hc2
    let φ₁ := Function.update (Function.update φ₀ e₁ c) e₂ c
    let P : Finset E := {e₁, e₂}
    have hD1_eq : insert e₂ (insert e₁ D₀) = D₀ ∪ P := by ext f; simp only [P, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | hD; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl hD, fun h => by rcases h with hD | rfl | rfl; exact Or.inr (Or.inr hD); exact Or.inr (Or.inl rfl); exact Or.inl rfl⟩
    have hP_sub : P ⊆ X := by intro f hf; rcases Finset.mem_insert.mp hf with rfl | h2; exact he1X; rw [Finset.mem_singleton.mp h2]; exact he2X
    have hP_img : (P.image φ₁).card ≤ 1 := by
      have hsub : P.image φ₁ ⊆ {c} := by
        intro c' hc'
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc'
        rcases Finset.mem_insert.mp hf with rfl | h2
        · exact Finset.mem_singleton.mpr hpair.2.2.1
        · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_singleton.mpr hpair.2.2.2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    obtain ⟨φ₂, hφ₂, hagree2, _, hcols2⟩ := k2m_extend_X_after_precolor G (P := P) (φ₁ := φ₁)
      (hD1_eq ▸ hpair.1) hpair.2.1 hdisj_D0_X hP_sub (le_trans hP_img (by omega)) hX_gap
    have hsd : (X \ P).card = 6 := by
      rw [Finset.card_sdiff_of_subset hP_sub, Finset.card_pair hne12, hX_eq8]
    exact hfinish_Y φ₂ hφ₂ hagree2 (by omega) (by omega)
  -- Helper: bound colAt w ≤ 4 - dU w for any w ∉ U
  have hcolAt_le_4_sub_dU : ∀ w : V, w ∉ U → (colAt w).card + dU w ≤ 4 := by
    intro w _
    let N1w := D₀.filter (fun f => G.Incident w f)
    let toInU := Finset.univ.filter (fun g : E => G.Incident w g ∧ G.otherEnd w g ∈ U)
    have hdisj : Disjoint N1w toInU := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp hg1).1).2
      have ⟨hgw, hgo⟩ := (Finset.mem_filter.mp hg2).2
      rcases G.otherEnd_incident hgw with h | h; exact hgO.1 (h ▸ hgo); exact hgO.2 (h ▸ hgo)
    have hsub : N1w ∪ toInU ⊆ Finset.univ.filter (fun g : E => G.Incident w g) := by
      intro g hg
      rcases Finset.mem_union.mp hg with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
    have h1 : N1w.card + dU w ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact le_trans (Finset.card_le_card hsub) (hΔ w)
    have h2 : (colAt w).card ≤ N1w.card := Finset.card_image_le
    omega
  -- Helper: covering inequality for any maximal independent set J ⊆ W ⊆ X
  have hcov_indep : ∀ (W J : Finset E), W ⊆ X → J ⊆ W →
      (∀ e ∈ W, e ∉ J → ∃ e' ∈ J, G.Conflict e e') →
      W.card ≤ ∑ e ∈ J, (1 + (W.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) := by
    intro W J _ hJW hmax
    have hW_sub : W ⊆ J.biUnion (fun e => insert e (W.filter (fun f => f ≠ e ∧ G.Conflict e f))) := by
      intro f hfW
      by_cases hfJ : f ∈ J
      · exact Finset.mem_biUnion.mpr ⟨f, hfJ, Finset.mem_insert_self _ _⟩
      · obtain ⟨e', he'J, hcf⟩ := hmax f hfW hfJ
        have hne : f ≠ e' := fun h => hfJ (h ▸ he'J)
        exact Finset.mem_biUnion.mpr ⟨e', he'J, Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hfW, hne, G.conflict_symm hcf⟩)⟩
    calc W.card ≤ (J.biUnion (fun e => insert e (W.filter (fun f => f ≠ e ∧ G.Conflict e f)))).card :=
          Finset.card_le_card hW_sub
      _ ≤ ∑ e ∈ J, (insert e (W.filter (fun f => f ≠ e ∧ G.Conflict e f))).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ J, (1 + (W.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) := by
          apply Finset.sum_le_sum; intro e _
          have := Finset.card_insert_le e (W.filter (fun f => f ≠ e ∧ G.Conflict e f)); omega
  -- Split into I.card = 5 vs I.card = 6!
  by_cases hI5 : I.card = 5
  · -- ========================================================================
    -- SUBCASE 2: |I| = 5, |X| = 8, |univ \ I| = 15. Find ONE shared pair in X!
    -- ========================================================================
    have hcomp15 : (Finset.univ \ I : Finset (Fin 20)).card = 15 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    -- Split on whether ∃ i₀, ∃ e₀ ∈ toOut (u i₀) with dU (otherEnd (u i₀) e₀) ≥ 2
    by_cases hex_dU2 : ∃ i₀ : Fin 4, ∃ e₀ ∈ toOut (u i₀), 2 ≤ dU (G.otherEnd (u i₀) e₀)
    · -- Subcase 2B: some outer vertex w₀ has dU w₀ ≥ 2 (forces dU w₀ = 2, |C i₀| = 5, dU w_sib = 1)!
      obtain ⟨i₀, e₀, he0_to, hdU_w0_ge2⟩ := hex_dU2
      let w₀ := G.otherEnd (u i₀) e₀
      have ⟨he0u, he0o⟩ := (Finset.mem_filter.mp he0_to).2
      have hw0_notU : w₀ ∉ U := he0o
      have he0X : e₀ ∈ X := Finset.mem_biUnion.mpr ⟨u i₀, Finset.mem_image_of_mem u (Finset.mem_univ _), he0_to⟩
      -- Extract the sibling e_sib of e₀ at u i₀
      have hsib_pos : 0 < ((toOut (u i₀)).erase e₀).card := by
        rw [Finset.card_erase_of_mem he0_to, hto_eq2 i₀]; omega
      obtain ⟨e_sib, hesib_mem⟩ := Finset.card_pos.mp hsib_pos
      have hesib_ne : e_sib ≠ e₀ := (Finset.mem_erase.mp hesib_mem).1
      have hesib_to : e_sib ∈ toOut (u i₀) := Finset.mem_of_mem_erase hesib_mem
      have ⟨hesib_u, hesib_o⟩ := (Finset.mem_filter.mp hesib_to).2
      let w_sib := G.otherEnd (u i₀) e_sib
      have hwsib_notU : w_sib ∉ U := hesib_o
      have hto_pair : toOut (u i₀) = {e₀, e_sib} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro f hf; rcases Finset.mem_insert.mp hf with rfl | h2
          exact he0_to; rw [Finset.mem_singleton.mp h2]; exact hesib_to
        · rw [Finset.card_pair hesib_ne.symm, hto_eq2 i₀]
      -- For ANY j and e ∈ toOut (u j): dU(otherEnd (u j) e) ≤ 2!
      have hdU_le2_all : ∀ (j : Fin 4) (e : E), e ∈ toOut (u j) → dU (G.otherEnd (u j) e) ≤ 2 := by
        intro j e he
        have ⟨heu, heo⟩ := (Finset.mem_filter.mp he).2
        have hpos : 0 < ((toOut (u j)).erase e).card := by
          rw [Finset.card_erase_of_mem he, hto_eq2 j]; omega
        obtain ⟨es, hes⟩ := Finset.card_pos.mp hpos
        have hes_to := Finset.mem_of_mem_erase hes
        have hpair : toOut (u j) = {e, es} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro f hf; rcases Finset.mem_insert.mp hf with rfl | h2
            exact he; rw [Finset.mem_singleton.mp h2]; exact hes_to
          · rw [Finset.card_pair (Finset.mem_erase.mp hes).1.symm, hto_eq2 j]
        have hC_eq : C j = colAt (G.otherEnd (u j) e) ∪ colAt (G.otherEnd (u j) es) := by
          dsimp only [C]; rw [hpair, Finset.biUnion_insert, Finset.singleton_biUnion]
        have h5 : 5 ≤ (C j).card := by have := Finset.card_le_card (hI_sub_C j); omega
        have h1 := hcolAt_le_4_sub_dU (G.otherEnd (u j) e) heo
        have h2 := hcolAt_le_4_sub_dU (G.otherEnd (u j) es) (Finset.mem_filter.mp hes_to).2.2
        have h3 : 1 ≤ dU (G.otherEnd (u j) es) := by
          refine Finset.card_pos.mpr ⟨es, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident (Finset.mem_filter.mp hes_to).2.1, ?_⟩⟩
          rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident (Finset.mem_filter.mp hes_to).2.1)
            (Finset.mem_filter.mp hes_to).2.1 (G.otherEnd_ne (Finset.mem_filter.mp hes_to).2.1).symm]
          exact huU j
        have hu := Finset.card_union_le (colAt (G.otherEnd (u j) e)) (colAt (G.otherEnd (u j) es))
        rw [← hC_eq] at hu; omega
      have hdU_w0_eq2 : dU w₀ = 2 := le_antisymm (hdU_le2_all i₀ e₀ he0_to) hdU_w0_ge2
      -- Moreover |C i₀| = 5, C i₀ = I, dU w_sib = 1!
      have hCi0_eq5 : (C i₀).card = 5 ∧ dU w_sib = 1 ∧ C i₀ = I := by
        have hC_eq : C i₀ = colAt w₀ ∪ colAt w_sib := by
          dsimp only [C]; rw [hto_pair, Finset.biUnion_insert, Finset.singleton_biUnion]
        have h1 := hcolAt_le_4_sub_dU w₀ he0o
        have h2 := hcolAt_le_4_sub_dU w_sib hesib_o
        have h3 : 1 ≤ dU w_sib := by
          refine Finset.card_pos.mpr ⟨e_sib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hesib_u, ?_⟩⟩
          rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hesib_u) hesib_u (G.otherEnd_ne hesib_u).symm]; exact huU i₀
        have h5 : 5 ≤ (C i₀).card := by have := Finset.card_le_card (hI_sub_C i₀); omega
        have hu := Finset.card_union_le (colAt w₀) (colAt w_sib); rw [← hC_eq] at hu
        have hcard5 : (C i₀).card = 5 := by omega
        exact ⟨hcard5, by omega, (Finset.eq_of_subset_of_card_le (hI_sub_C i₀) (by omega)).symm⟩
      -- Apply I-aware bound to e₀: |avail(e₀)| ≥ 9 + 2 * N1hit(e₀).card!
      let N1w0 := D₀.filter (fun f => G.Incident w₀ f)
      let N1hit0 := N1w0.filter (fun g => ∃ f ∈ X, G.Incident (G.otherEnd w₀ g) f)
      have he0_avail_ge : 9 + 2 * N1hit0.card ≤ (G.avail D₀ φ₀ e₀).card := by
        have hforb := k2m_forbidden_colors_le_of_I G hΔ U u huU hto_u_le2 φ₀ i₀ e₀ he0u he0o (by change 3 ≤ I.card; omega)
        change ((D₀.filter (fun f => G.Conflict e₀ f)).image φ₀).card + N1hit0.card * (I.card - 3) ≤
          (C i₀).card + (4 - dU w₀) * 3 at hforb
        have hav : (G.avail D₀ φ₀ e₀).card = 20 - ((D₀.filter (fun f => G.Conflict e₀ f)).image φ₀).card := by
          unfold avail; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hC5 : (C i₀).card = 5 := hCi0_eq5.1
        rw [hI5, hdU_w0_eq2] at hforb
        omega
      -- Since dU w₀ = 2 and toOut a₁ = toOut a₂ = ∅, there is a unique other edge f₀ from w₀ to some u j₀ (j₀ ≠ i₀)!
      let toInU_w0 := Finset.univ.filter (fun g : E => G.Incident w₀ g ∧ G.otherEnd w₀ g ∈ U)
      have he0_in_toIn : e₀ ∈ toInU_w0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident he0u, ?_⟩
        rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) he0u (G.otherEnd_ne he0u).symm]; exact huU i₀
      have hother_pos : 0 < (toInU_w0.erase e₀).card := by
        rw [Finset.card_erase_of_mem he0_in_toIn]; change 0 < dU w₀ - 1; omega
      obtain ⟨f₀, hf0_er⟩ := Finset.card_pos.mp hother_pos
      have hf0_ne : f₀ ≠ e₀ := (Finset.mem_erase.mp hf0_er).1
      have ⟨hf0w, hf0_oU⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hf0_er)).2
      have hf0_toIn_eq : toInU_w0 = {e₀, f₀} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro g hg; rcases Finset.mem_insert.mp hg with rfl | h2
          exact he0_in_toIn; rw [Finset.mem_singleton.mp h2]; exact Finset.mem_of_mem_erase hf0_er
        · rw [Finset.card_pair hf0_ne.symm]; exact hdU_w0_eq2.le
      -- The endpoint otherEnd w₀ f₀ must be u j₀ for some j₀ ≠ i₀!
      have hex_j0 : ∃ j₀ : Fin 4, j₀ ≠ i₀ ∧ G.otherEnd w₀ f₀ = u j₀ := by
        rcases Finset.mem_union.mp hf0_oU with ha | hu_m
        · have hf0_to : f₀ ∈ toOut (G.otherEnd w₀ f₀) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hf0w, ?_⟩
            rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hf0w) hf0w (G.otherEnd_ne hf0w).symm]; exact he0o
          rcases Finset.mem_insert.mp ha with h1 | h1
          · rw [h1, hto_a1] at hf0_to; exact absurd hf0_to (Finset.notMem_empty _)
          · rw [Finset.mem_singleton.mp h1, hto_a2] at hf0_to; exact absurd hf0_to (Finset.notMem_empty _)
        · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hu_m
          refine ⟨j₀, ?_, hj₀.symm⟩
          intro hji
          -- Then both e₀ and f₀ join u i₀ and w₀, contradicting G.IsSimple!
          have hf0u : G.Incident (u i₀) f₀ := (hji ▸ hj₀) ▸ G.otherEnd_incident hf0w
          exact hf0_ne (simple_eq_of_incident_both G hsimp (G.otherEnd_ne he0u).symm hf0u hf0w he0u (G.otherEnd_incident he0u))
      obtain ⟨j₀, hj0_ne_i0, hf0_uj0⟩ := hex_j0
      have hf0_to : f₀ ∈ toOut (u j₀) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_uj0 ▸ G.otherEnd_incident hf0w, ?_⟩
        rw [← G.incident_otherEnd_of_ne (hf0_uj0 ▸ G.otherEnd_incident hf0w) hf0w (hf0_uj0 ▸ (G.otherEnd_ne hf0w).symm)]
        exact he0o
      -- Build a maximal independent set J containing e₀!
      let nonConf0 := X.filter (fun f => ¬ G.Conflict e₀ f)
      obtain ⟨J', hJ'_sub, hJ'_ind, hJ'_max⟩ := G.exists_maximal_indep_set nonConf0
      let J := insert e₀ J'
      have he0_notJ' : e₀ ∉ J' := fun h => (Finset.mem_filter.mp (hJ'_sub h)).2 ⟨u i₀, u i₀, he0u, he0u, Or.inl rfl⟩
      have hJ_sub : J ⊆ X := Finset.insert_subset he0X (fun f hf => (Finset.mem_filter.mp (hJ'_sub hf)).1)
      have hJ_ind : ∀ f₁ ∈ J, ∀ f₂ ∈ J, f₁ ≠ f₂ → ¬ G.Conflict f₁ f₂ := by
        intro f₁ h1 f₂ h2 hne
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact (Finset.mem_filter.mp (hJ'_sub h2')).2
        · exact fun hc => (Finset.mem_filter.mp (hJ'_sub h1')).2 (G.conflict_symm hc)
        · exact hJ'_ind f₁ h1' f₂ h2' hne
      -- Check |J| ≥ 3, |J| = 2, or |J| = 1!
      by_cases hJ3 : 3 ≤ J.card
      · -- |J| ≥ 3: sum of |avail| over J ≥ 9 + 5 + 5 = 19 > 15!
        have hsum_gt : 15 < ∑ e ∈ J, (G.avail D₀ φ₀ e).card := by
          rw [Finset.sum_insert he0_notJ']
          have hJ'_ge : 2 ≤ J'.card := by rw [Finset.card_insert_of_notMem he0_notJ'] at hJ3; omega
          have hsum' : 5 * J'.card ≤ ∑ e ∈ J', (G.avail D₀ φ₀ e).card := by
            calc 5 * J'.card = ∑ _e ∈ J', 5 := by simp [mul_comm]
              _ ≤ ∑ e ∈ J', (G.avail D₀ φ₀ e).card := by
                    apply Finset.sum_le_sum; intro e he
                    have heX := (Finset.mem_filter.mp (hJ'_sub he)).1
                    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp heX
                    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
                    have := hX_ext_bound j e hto; omega
          omega
        obtain ⟨e₁, he1J, e₂, he2J, hne12, c, hc1, hc2⟩ :=
          exists_shared_color_of_sum_gt (fun e he => hX_avail_sub_compl_I e (hJ_sub he))
            (hcomp15 ▸ hsum_gt)
        exact hfinish_one_pair hI5 ⟨e₁, hJ_sub he1J, e₂, hJ_sub he2J, hne12, hJ_ind e₁ he1J e₂ he2J hne12, c, hc1, hc2⟩
      · by_cases hJ2 : J.card = 2
        · -- |J| = 2: J = {e₀, e₂}!
          have hJ'1 : J'.card = 1 := by rw [Finset.card_insert_of_notMem he0_notJ'] at hJ2; omega
          obtain ⟨e₂, hJ'_eq⟩ := Finset.card_eq_one.mp hJ'1
          have he2J' : e₂ ∈ J' := hJ'_eq ▸ Finset.mem_singleton_self e₂
          have he2X : e₂ ∈ X := (Finset.mem_filter.mp (hJ'_sub he2J')).1
          have hne02 : e₀ ≠ e₂ := fun h => he0_notJ' (h ▸ he2J')
          have hnconf02 : ¬ G.Conflict e₀ e₂ := (Finset.mem_filter.mp (hJ'_sub he2J')).2
          obtain ⟨v₂, hv₂, he2_to⟩ := Finset.mem_biUnion.mp he2X
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hv₂
          -- If N1hit0.card ≥ 1: |avail(e₀)| ≥ 11 and |avail(e₂)| ≥ 5 => 11 + 5 = 16 > 15!
          by_cases hhit1 : 1 ≤ N1hit0.card
          · have ha2 : 5 ≤ (G.avail D₀ φ₀ e₂).card := by have := hX_ext_bound j₂ e₂ he2_to; omega
            have hsum_gt : 15 < ∑ e ∈ J, (G.avail D₀ φ₀ e).card := by
              rw [Finset.sum_insert he0_notJ', hJ'_eq, Finset.sum_singleton]; omega
            obtain ⟨a, haJ, b, hbJ, hnab, c, hca, hcb⟩ :=
              exists_shared_color_of_sum_gt (fun e he => hX_avail_sub_compl_I e (hJ_sub he))
                (hcomp15 ▸ hsum_gt)
            exact hfinish_one_pair hI5 ⟨a, hJ_sub haJ, b, hJ_sub hbJ, hnab, hJ_ind a haJ b hbJ hnab, c, hca, hcb⟩
          · -- N1hit0 = ∅! Then e₀ conflicts with ZERO edges in the other two groups (j ∉ {i₀, j₀})!
            have hN1hit0_emp : N1hit0 = ∅ := Finset.card_eq_zero.mp (by omega)
            have hno_conf_other : ∀ j : Fin 4, j ≠ i₀ → j ≠ j₀ → ∀ f ∈ toOut (u j), ¬ G.Conflict e₀ f := by
              intro j hji hjj f hf hcf
              have ⟨hfuj, hfo⟩ := (Finset.mem_filter.mp hf).2
              let wf := G.otherEnd (u j) f
              have hwf_inc : G.Incident wf f := G.otherEnd_incident hfuj
              have hfX : f ∈ X := Finset.mem_biUnion.mpr ⟨u j, Finset.mem_image_of_mem u (Finset.mem_univ _), hf⟩
              obtain ⟨a, b, ha, hb, hab⟩ := hcf
              have ha_c : a = u i₀ ∨ a = w₀ := by
                by_cases h : a = u i₀; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne he0u ha h)
              have hb_c : b = u j ∨ b = wf := by
                by_cases h : b = u j; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne hfuj hb h)
              rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl
              · rcases hab with h | h; exact hji (hu_inj h.symm); exact hno_u i₀ j h
              · rcases hab with h | h
                · have hwf_notU : wf ∉ U := hfo; exact hwf_notU (h ▸ huU i₀)
                · obtain ⟨g, hgu, hgw, hgo⟩ := exists_edge_between G h
                  have hg_to : g ∈ toOut (u i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo ▸ hfo⟩
                  rw [hto_pair] at hg_to
                  rcases Finset.mem_insert.mp hg_to with rfl | h2
                  · -- wf = w₀! So f ∈ toInU_w0 = {e₀, f₀}, contradicting j ∉ {i₀, j₀}!
                    have hwf_eq : wf = w₀ := by dsimp only [w₀]; exact hgo.symm
                    have hf_in : f ∈ toInU_w0 := by
                      have hw0_f : G.Incident w₀ f := hwf_eq ▸ hwf_inc
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_f, ?_⟩
                      rw [← G.incident_otherEnd_of_ne hw0_f hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))]; exact huU j
                    rw [hf0_toIn_eq] at hf_in
                    rcases Finset.mem_insert.mp hf_in with hf_eq | hf2
                    · rw [hf_eq] at hfuj
                      exact hji (hu_inj ((G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))).trans
                        (G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) he0u (show u i₀ ≠ w₀ from fun he => hw0_notU (he ▸ huU i₀))).symm))
                    · rw [Finset.mem_singleton] at hf2; rw [hf2] at hfuj
                      have : G.otherEnd w₀ f₀ = u j := (G.incident_otherEnd_of_ne hf0w hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))).symm
                      exact hjj (hu_inj (this.symm.trans hf0_uj0))
                  · -- g = e_sib, so wf = w_sib, contradicting dU w_sib = 1!
                    rw [Finset.mem_singleton] at h2; rw [h2] at hgo
                    have hf_ne_sib : f ≠ e_sib := fun heq => hji (hu_inj (by
                      have h1 : G.Incident (u j) e_sib := heq ▸ hfuj
                      exact (G.incident_otherEnd_of_ne (G.otherEnd_incident hesib_u) h1 (show u j ≠ w_sib from fun he => hwsib_notU (he ▸ huU j))).trans
                        (G.incident_otherEnd_of_ne (G.otherEnd_incident hesib_u) hesib_u (show u i₀ ≠ w_sib from fun he => hwsib_notU (he ▸ huU i₀))).symm))
                    have h1 : e_sib ∈ Finset.univ.filter (fun g' : E => G.Incident w_sib g' ∧ G.otherEnd w_sib g' ∈ U) := by
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hesib_u, ?_⟩
                      rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hesib_u) hesib_u (G.otherEnd_ne hesib_u).symm]; exact huU i₀
                    have h2' : f ∈ Finset.univ.filter (fun g' : E => G.Incident w_sib g' ∧ G.otherEnd w_sib g' ∈ U) := by
                      have hw_sib_inc : G.Incident w_sib f := by dsimp only [w_sib]; rw [hgo]; exact hwf_inc
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_sib_inc, ?_⟩
                      rw [← G.incident_otherEnd_of_ne hw_sib_inc hfuj (show u j ≠ w_sib from fun he => hwsib_notU (he ▸ huU j))]; exact huU j
                    have := Finset.card_le_one.mp (show (Finset.univ.filter (fun g' : E => G.Incident w_sib g' ∧ G.otherEnd w_sib g' ∈ U)).card ≤ 1 by change dU w_sib ≤ 1; omega) f h2' e_sib h1
                    exact hf_ne_sib this
              · rcases hab with h | h
                · exact hw0_notU (h ▸ huU j)
                · obtain ⟨g, hgw, hguj, hgo⟩ := exists_edge_between G h
                  have hg_in : g ∈ toInU_w0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo ▸ huU j⟩
                  rw [hf0_toIn_eq] at hg_in
                  rcases Finset.mem_insert.mp hg_in with rfl | hg2
                  · exact hji (hu_inj ((G.incident_otherEnd_of_ne hgw he0u (show u i₀ ≠ w₀ from fun he => hw0_notU (he ▸ huU i₀))).trans hgo).symm)
                  · rw [Finset.mem_singleton] at hg2; rw [hg2] at hgo
                    exact hjj (hu_inj (hgo.symm.trans hf0_uj0))
              · rcases hab with h | h
                · have hf_in : f ∈ toInU_w0 := by
                    have hw0_f : G.Incident w₀ f := h ▸ hwf_inc
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_f, ?_⟩
                    rw [← G.incident_otherEnd_of_ne hw0_f hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))]; exact huU j
                  rw [hf0_toIn_eq] at hf_in
                  rcases Finset.mem_insert.mp hf_in with hf_eq | hf2
                  · rw [hf_eq] at hfuj
                    exact hji (hu_inj ((G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))).trans
                      (G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) he0u (show u i₀ ≠ w₀ from fun he => hw0_notU (he ▸ huU i₀))).symm))
                  · rw [Finset.mem_singleton] at hf2; rw [hf2] at hfuj
                    have : G.otherEnd w₀ f₀ = u j := (G.incident_otherEnd_of_ne hf0w hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))).symm
                    exact hjj (hu_inj (this.symm.trans hf0_uj0))
                · obtain ⟨g, hgw, hgw', hgo⟩ := exists_edge_between G h
                  have hgO : G.OutsideSet U g := by
                    have hne := G.otherEnd_ne hgw
                    rcases hgw with h1 | h1
                    · refine ⟨h1 ▸ he0o, ?_⟩
                      rcases hgw' with h2 | h2; exact absurd (h2.trans h1.symm) (hgo ▸ hne); exact h2 ▸ hfo
                    · refine ⟨?_, h1 ▸ he0o⟩
                      rcases hgw' with h2 | h2; exact h2 ▸ hfo; exact absurd (h2.trans h1.symm) (hgo ▸ hne)
                  have hg_hit : g ∈ N1hit0 := Finset.mem_filter.mpr ⟨
                    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgw⟩,
                    ⟨f, hfX, hgo ▸ hwf_inc⟩⟩
                  rw [hN1hit0_emp] at hg_hit; exact absurd hg_hit (Finset.notMem_empty _)
            -- Pick a group j_other ∉ {i₀, j₀, j₂}! Since |Fin 4| = 4 and |{i₀, j₀, j₂}| ≤ 3, one exists!
            have hex_other : ∃ j₃ : Fin 4, j₃ ≠ i₀ ∧ j₃ ≠ j₀ ∧ j₃ ≠ j₂ := by
              have hcard : ({i₀, j₀, j₂} : Finset (Fin 4)).card ≤ 3 := by
                calc ({i₀, j₀, j₂} : Finset (Fin 4)).card ≤ 1 + ({j₀, j₂} : Finset (Fin 4)).card := by
                      have := Finset.card_insert_le i₀ {j₀, j₂}; omega
                  _ ≤ 1 + 2 := by have := Finset.card_le_two (a := j₀) (b := j₂); omega
              have hne : (Finset.univ \ ({i₀, j₀, j₂} : Finset (Fin 4))).Nonempty := by
                rw [← Finset.ne_empty_iff_nonempty]; intro he
                have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {i₀, j₀, j₂} := Finset.sdiff_eq_empty_iff_subset.mp he
                have := Finset.card_le_card hsub; simp at this; omega
              obtain ⟨j₃, hj₃⟩ := hne
              have hnot := (Finset.mem_sdiff.mp hj₃).2
              exact ⟨j₃, fun h => hnot (by simp [h]), fun h => hnot (by simp [h]), fun h => hnot (by simp [h])⟩
            obtain ⟨j₃, hj3_i0, hj3_j0, hj3_j2⟩ := hex_other
            -- Every f ∈ toOut (u j₃) is in nonConf0 and NOT equal to e₂ (since j₃ ≠ j₂), so conflicts with e₂!
            have hsub_ext2 : toOut (u j₃) ⊆ X.filter (fun f => ¬ G.Incident (u j₂) f ∧ G.Conflict e₂ f) := by
              intro f hf
              have hfX : f ∈ X := Finset.mem_biUnion.mpr ⟨u j₃, Finset.mem_image_of_mem u (Finset.mem_univ _), hf⟩
              have hnot0 : ¬ G.Conflict e₀ f := hno_conf_other j₃ hj3_i0 hj3_j0 f hf
              have hf_nc : f ∈ nonConf0 := Finset.mem_filter.mpr ⟨hfX, hnot0⟩
              have hf_not_j2 : ¬ G.Incident (u j₂) f := by
                intro hinc
                have ⟨hfuj3, hfo⟩ := (Finset.mem_filter.mp hf).2
                have hother : G.otherEnd (u j₃) f = u j₂ :=
                  (G.incident_otherEnd_of_ne hfuj3 hinc (fun h => hj3_j2 (hu_inj h.symm))).symm
                exact hfo (hother ▸ huU j₂)
              have hf_notJ' : f ∉ J' := by
                rw [hJ'_eq, Finset.mem_singleton]; intro hfe2
                exact hf_not_j2 (hfe2 ▸ (Finset.mem_filter.mp he2_to).2.1)
              obtain ⟨e', he'J', hcf⟩ := hJ'_max f hf_nc hf_notJ'
              rw [hJ'_eq, Finset.mem_singleton] at he'J'; subst he'J'
              exact Finset.mem_filter.mpr ⟨hfX, hf_not_j2, G.conflict_symm hcf⟩
            have hext2_ge2 : 2 ≤ (X.filter (fun f => ¬ G.Incident (u j₂) f ∧ G.Conflict e₂ f)).card := by
              have := Finset.card_le_card hsub_ext2; rw [hto_eq2 j₃] at this; exact this
            have ha2_ge7 : 7 ≤ (G.avail D₀ φ₀ e₂).card := by
              have := hX_ext_bound j₂ e₂ he2_to; omega
            have hsum_gt : 15 < ∑ e ∈ J, (G.avail D₀ φ₀ e).card := by
              rw [Finset.sum_insert he0_notJ', hJ'_eq, Finset.sum_singleton]; omega
            obtain ⟨a, haJ, b, hbJ, hnab, c, hca, hcb⟩ :=
              exists_shared_color_of_sum_gt (fun e he => hX_avail_sub_compl_I e (hJ_sub he))
                (hcomp15 ▸ hsum_gt)
            exact hfinish_one_pair hI5 ⟨a, hJ_sub haJ, b, hJ_sub hbJ, hnab, hJ_ind a haJ b hbJ hnab, c, hca, hcb⟩
        · -- |J| = 1: nonConf0 = ∅, i.e., e₀ conflicts with ALL 7 other edges of X!
          have hJ'0 : J' = ∅ := by
            rw [Finset.card_insert_of_notMem he0_notJ'] at hJ3 hJ2
            exact Finset.card_eq_zero.mp (by omega)
          have hnc_emp : nonConf0 = ∅ := by
            by_contra hne
            obtain ⟨f, hf⟩ := Finset.ne_empty_iff_nonempty.mp hne
            obtain ⟨e', he', _⟩ := hJ'_max f hf (hJ'0 ▸ Finset.notMem_empty f)
            exact absurd (hJ'0 ▸ he') (Finset.notMem_empty e')
          have hall_conf0 : ∀ f ∈ X, G.Conflict e₀ f := by
            intro f hf; by_contra hnc
            have : f ∈ nonConf0 := Finset.mem_filter.mpr ⟨hf, hnc⟩
            rw [hnc_emp] at this; exact absurd this (Finset.notMem_empty _)
          -- Pick the sibling f_sib of f₀ at u j₀
          have hfsib_pos : 0 < ((toOut (u j₀)).erase f₀).card := by
            rw [Finset.card_erase_of_mem hf0_to, hto_eq2 j₀]; omega
          obtain ⟨f_sib, hfsib_er⟩ := Finset.card_pos.mp hfsib_pos
          have hfsib_ne : f_sib ≠ f₀ := (Finset.mem_erase.mp hfsib_er).1
          have hfsib_to : f_sib ∈ toOut (u j₀) := Finset.mem_of_mem_erase hfsib_er
          have ⟨hfsib_u, hfsib_o⟩ := (Finset.mem_filter.mp hfsib_to).2
          let wf_sib := G.otherEnd (u j₀) f_sib
          -- Since f₀ has outer vertex w₀ (dU = 2), dU wf_sib = 1!
          have hdU_wfsib : dU wf_sib = 1 := by
            have hf0_pair : toOut (u j₀) = {f₀, f_sib} := by
              symm; apply Finset.eq_of_subset_of_card_le
              · intro g hg; rcases Finset.mem_insert.mp hg with rfl | h2
                exact hf0_to; rw [Finset.mem_singleton.mp h2]; exact hfsib_to
              · rw [Finset.card_pair hfsib_ne.symm, hto_eq2 j₀]
            have hf0_o : G.otherEnd (u j₀) f₀ = w₀ :=
              (G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf0_to).2.1 hf0w (show w₀ ≠ u j₀ from fun h => hw0_notU (h ▸ huU j₀))).symm
            have hC_eq : C j₀ = colAt w₀ ∪ colAt wf_sib := by
              dsimp only [C]; rw [hf0_pair, Finset.biUnion_insert, Finset.singleton_biUnion, hf0_o]
            have h1 := hcolAt_le_4_sub_dU w₀ he0o
            have h2 := hcolAt_le_4_sub_dU wf_sib hfsib_o
            have h3 : 1 ≤ dU wf_sib := by
              refine Finset.card_pos.mpr ⟨f_sib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hfsib_u, ?_⟩⟩
              rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hfsib_u) hfsib_u (G.otherEnd_ne hfsib_u).symm]; exact huU j₀
            have h5 : 5 ≤ (C j₀).card := by have := Finset.card_le_card (hI_sub_C j₀); omega
            have hu := Finset.card_union_le (colAt w₀) (colAt wf_sib); rw [← hC_eq] at hu; omega
          -- Since both w_sib and wf_sib have dU = 1 and belong to distinct groups i₀ ≠ j₀, w_sib ≠ wf_sib!
          have hwsib_ne_wfsib : w_sib ≠ wf_sib := by
            intro heq
            have h1 : e_sib ∈ Finset.univ.filter (fun g : E => G.Incident w_sib g ∧ G.otherEnd w_sib g ∈ U) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hesib_u, ?_⟩
              rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hesib_u) hesib_u (G.otherEnd_ne hesib_u).symm]; exact huU i₀
            have h2 : f_sib ∈ Finset.univ.filter (fun g : E => G.Incident w_sib g ∧ G.otherEnd w_sib g ∈ U) := by
              have hws_f : G.Incident w_sib f_sib := by rw [heq]; exact G.otherEnd_incident hfsib_u
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws_f, ?_⟩
              rw [← G.incident_otherEnd_of_ne hws_f hfsib_u (show u j₀ ≠ w_sib from fun h => hwsib_notU (h ▸ huU j₀))]; exact huU j₀
            have heq_e := Finset.card_le_one.mp (show (Finset.univ.filter (fun g : E => G.Incident w_sib g ∧ G.otherEnd w_sib g ∈ U)).card ≤ 1 by change dU w_sib ≤ 1; omega) e_sib h1 f_sib h2
            exact Finset.disjoint_left.mp (hdisj_toOut i₀ j₀ hj0_ne_i0.symm) hesib_to (heq_e ▸ hfsib_to)
          -- All 4 edges in the other two groups {j₁, j₂} (j ∉ {i₀, j₀}) conflict with e₀, hence their outer vertices are adjacent to w₀!
          let Rem := (Finset.univ.filter (fun j : Fin 4 => j ≠ i₀ ∧ j ≠ j₀)).biUnion (fun j => toOut (u j))
          have hRem_card : Rem.card = 4 := by
            have hpw : (Finset.univ.filter (fun j : Fin 4 => j ≠ i₀ ∧ j ≠ j₀) : Set (Fin 4)).PairwiseDisjoint (fun j => toOut (u j)) :=
              fun a _ b _ hab => hdisj_toOut a b hab
            dsimp only [Rem]; rw [Finset.card_biUnion hpw]
            have hcnt : (Finset.univ.filter (fun j : Fin 4 => j ≠ i₀ ∧ j ≠ j₀)).card = 2 := by
              have hEq : Finset.univ.filter (fun j : Fin 4 => j ≠ i₀ ∧ j ≠ j₀) = Finset.univ \ {i₀, j₀} := by
                ext j; simp
              rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                Finset.card_pair hj0_ne_i0.symm]
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i₀ ∧ j ≠ j₀), (toOut (u j)).card
                = ∑ _j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i₀ ∧ j ≠ j₀), 2 :=
                  Finset.sum_congr rfl (fun j _ => hto_eq2 j)
              _ = 4 := by simp [hcnt]
          -- Every f ∈ Rem lies in N1w0.biUnion (fun g => toInU (otherEnd w₀ g))!
          have hRem_sub : Rem ⊆ N1w0.biUnion (fun g => Finset.univ.filter (fun f : E => G.Incident (G.otherEnd w₀ g) f ∧ G.otherEnd (G.otherEnd w₀ g) f ∈ U)) := by
            intro f hf
            obtain ⟨j, hj_flt, hfto⟩ := Finset.mem_biUnion.mp hf
            have ⟨hji, hjj⟩ := (Finset.mem_filter.mp hj_flt).2
            have ⟨hfuj, hfo⟩ := (Finset.mem_filter.mp hfto).2
            let wf := G.otherEnd (u j) f
            have hwf_inc : G.Incident wf f := G.otherEnd_incident hfuj
            have hfX : f ∈ X := Finset.mem_biUnion.mpr ⟨u j, Finset.mem_image_of_mem u (Finset.mem_univ _), hfto⟩
            obtain ⟨a, b, ha, hb, hab⟩ := hall_conf0 f hfX
            have ha_c : a = u i₀ ∨ a = w₀ := by
              by_cases h : a = u i₀; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne he0u ha h)
            have hb_c : b = u j ∨ b = wf := by
              by_cases h : b = u j; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne hfuj hb h)
            rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl
            · rcases hab with h | h; exact absurd (hu_inj h.symm) hji; exact absurd h (hno_u i₀ j)
            · rcases hab with h | h
              · have hwf_notU : wf ∉ U := hfo; exact absurd (h ▸ huU i₀) hwf_notU
              · obtain ⟨g, hgu, _, hgo⟩ := exists_edge_between G h
                have hg_to : g ∈ toOut (u i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo ▸ hfo⟩
                rw [hto_pair] at hg_to
                rcases Finset.mem_insert.mp hg_to with rfl | h2
                · have hf_in : f ∈ toInU_w0 := by
                    have hw0_f : G.Incident w₀ f := by dsimp only [w₀]; rw [hgo]; exact hwf_inc
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_f, ?_⟩
                    rw [← G.incident_otherEnd_of_ne hw0_f hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))]; exact huU j
                  rw [hf0_toIn_eq] at hf_in
                  rcases Finset.mem_insert.mp hf_in with hf_eq | hf2
                  · rw [hf_eq] at hfuj
                    exact absurd (hu_inj ((G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))).trans
                      (G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) he0u (show u i₀ ≠ w₀ from fun he => hw0_notU (he ▸ huU i₀))).symm)) hji
                  · rw [Finset.mem_singleton] at hf2; rw [hf2] at hfuj
                    have : G.otherEnd w₀ f₀ = u j := (G.incident_otherEnd_of_ne hf0w hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))).symm
                    exact absurd (hu_inj (this.symm.trans hf0_uj0)) hjj
                · rw [Finset.mem_singleton] at h2; rw [h2] at hgo
                  have h1 : e_sib ∈ Finset.univ.filter (fun g' : E => G.Incident w_sib g' ∧ G.otherEnd w_sib g' ∈ U) := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hesib_u, ?_⟩
                    rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hesib_u) hesib_u (G.otherEnd_ne hesib_u).symm]; exact huU i₀
                  have h2' : f ∈ Finset.univ.filter (fun g' : E => G.Incident w_sib g' ∧ G.otherEnd w_sib g' ∈ U) := by
                    have hw_sib_inc : G.Incident w_sib f := by dsimp only [w_sib]; rw [hgo]; exact hwf_inc
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_sib_inc, ?_⟩
                    rw [← G.incident_otherEnd_of_ne hw_sib_inc hfuj (show u j ≠ w_sib from fun he => hwsib_notU (he ▸ huU j))]; exact huU j
                  have heq_e := Finset.card_le_one.mp (show (Finset.univ.filter (fun g' : E => G.Incident w_sib g' ∧ G.otherEnd w_sib g' ∈ U)).card ≤ 1 by change dU w_sib ≤ 1; omega) f h2' e_sib h1
                  exact absurd (heq_e ▸ hfto) (Finset.disjoint_left.mp (hdisj_toOut i₀ j hji.symm) hesib_to)
            · rcases hab with h | h
              · exact absurd (h ▸ huU j) hw0_notU
              · obtain ⟨g, hgw, _, hgo⟩ := exists_edge_between G h
                have hg_in : g ∈ toInU_w0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgo ▸ huU j⟩
                rw [hf0_toIn_eq] at hg_in
                rcases Finset.mem_insert.mp hg_in with rfl | hg2
                · exact absurd (hu_inj ((G.incident_otherEnd_of_ne hgw he0u (show u i₀ ≠ w₀ from fun he => hw0_notU (he ▸ huU i₀))).trans hgo).symm) hji
                · rw [Finset.mem_singleton] at hg2; rw [hg2] at hgo; exact absurd (hu_inj (hgo.symm.trans hf0_uj0)) hjj
            · rcases hab with h | h
              · have hf_in : f ∈ toInU_w0 := by
                  have hw0_f : G.Incident w₀ f := h ▸ hwf_inc
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_f, ?_⟩
                  rw [← G.incident_otherEnd_of_ne hw0_f hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))]; exact huU j
                rw [hf0_toIn_eq] at hf_in
                rcases Finset.mem_insert.mp hf_in with hf_eq | hf2
                · rw [hf_eq] at hfuj
                  exact absurd (hu_inj ((G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))).trans
                    (G.incident_otherEnd_of_ne (G.otherEnd_incident he0u) he0u (show u i₀ ≠ w₀ from fun he => hw0_notU (he ▸ huU i₀))).symm)) hji
                · rw [Finset.mem_singleton] at hf2; rw [hf2] at hfuj
                  have : G.otherEnd w₀ f₀ = u j := (G.incident_otherEnd_of_ne hf0w hfuj (show u j ≠ w₀ from fun he => hw0_notU (he ▸ huU j))).symm
                  exact absurd (hu_inj (this.symm.trans hf0_uj0)) hjj
              · obtain ⟨g, hgw, hgw', hgo⟩ := exists_edge_between G h
                have hgO : G.OutsideSet U g := by
                  have hne := G.otherEnd_ne hgw
                  rcases hgw with h1 | h1
                  · refine ⟨h1 ▸ he0o, ?_⟩
                    rcases hgw' with h2 | h2; exact absurd (h2.trans h1.symm) (hgo ▸ hne); exact h2 ▸ hfo
                  · refine ⟨?_, h1 ▸ he0o⟩
                    rcases hgw' with h2 | h2; exact h2 ▸ hfo; exact absurd (h2.trans h1.symm) (hgo ▸ hne)
                have hgN1 : g ∈ N1w0 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgw⟩
                have hf_in : f ∈ Finset.univ.filter (fun f' : E => G.Incident (G.otherEnd w₀ g) f' ∧ G.otherEnd (G.otherEnd w₀ g) f' ∈ U) := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgo ▸ hwf_inc, ?_⟩
                  have hwf_notU : wf ∉ U := hfo; rw [← G.incident_otherEnd_of_ne (hgo ▸ hwf_inc) hfuj (show u j ≠ G.otherEnd w₀ g from fun he => hwf_notU (by rw [← hgo]; exact he ▸ huU j))]; exact huU j
                exact Finset.mem_biUnion.mpr ⟨g, hgN1, hf_in⟩
          -- Since N1w0.card ≤ 2 and every g ∈ N1w0 has dU (otherEnd w₀ g) ≤ 2 (if it hits X!),
          -- pick any g₁ ∈ N1w0 hitting Rem: its z₁ = otherEnd w₀ g₁ MUST have dU z₁ = 2!
          have hN1w0_le2 : N1w0.card ≤ 2 := by
            have hdisj : Disjoint N1w0 toInU_w0 := by
              rw [Finset.disjoint_left]; intro g h1 h2
              have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              have ⟨hgw, hgo⟩ := (Finset.mem_filter.mp h2).2
              rcases G.otherEnd_incident hgw with h | h; exact hgO.1 (h ▸ hgo); exact hgO.2 (h ▸ hgo)
            have hsub : N1w0 ∪ toInU_w0 ⊆ Finset.univ.filter (fun g : E => G.Incident w₀ g) := by
              intro g hg; rcases Finset.mem_union.mp hg with h1 | h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
            have h1 := le_trans (Finset.card_le_card hsub) (hΔ w₀)
            rw [Finset.card_union_of_disjoint hdisj] at h1
            change N1w0.card + dU w₀ ≤ 4 at h1; omega
          have hex_g1 : ∃ g₁ ∈ N1w0, ∃ f₁ ∈ Rem, G.Incident (G.otherEnd w₀ g₁) f₁ ∧ dU (G.otherEnd w₀ g₁) = 2 := by
            by_contra hno; push Not at hno
            have hRem_le : Rem.card ≤ ∑ g ∈ N1w0, (Rem.filter (fun f => G.Incident (G.otherEnd w₀ g) f)).card := by
              calc Rem.card ≤ (N1w0.biUnion (fun g => Rem.filter (fun f => G.Incident (G.otherEnd w₀ g) f))).card := by
                    apply Finset.card_le_card; intro f hf
                    obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp (hRem_sub hf)
                    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨hf, (Finset.mem_filter.mp hfg).2.1⟩⟩
                _ ≤ _ := Finset.card_biUnion_le
            have hsum_le : ∑ g ∈ N1w0, (Rem.filter (fun f => G.Incident (G.otherEnd w₀ g) f)).card ≤ N1w0.card := by
              calc _ ≤ ∑ _g ∈ N1w0, 1 := by
                    apply Finset.sum_le_sum; intro g hg
                    by_cases hne : (Rem.filter (fun f => G.Incident (G.otherEnd w₀ g) f)).Nonempty
                    · obtain ⟨f, hf⟩ := hne
                      have ⟨hfR, hfz⟩ := Finset.mem_filter.mp hf
                      obtain ⟨j, _, hfto⟩ := Finset.mem_biUnion.mp hfR
                      have ⟨hfuj, _⟩ := (Finset.mem_filter.mp hfto).2
                      have hgw := (Finset.mem_filter.mp hg).2
                      have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
                      have hz_notU : G.otherEnd w₀ g ∉ U := by
                        rcases G.otherEnd_incident hgw with h | h; exact h ▸ hgO.1; exact h ▸ hgO.2
                      have hzeq : G.otherEnd w₀ g = G.otherEnd (u j) f :=
                        G.incident_otherEnd_of_ne hfuj hfz (fun h => hz_notU (h ▸ huU j))
                      have hdle2 := hdU_le2_all j f hfto
                      have hne2 := hno g hg f hfR hfz
                      rw [← hzeq] at hdle2
                      have hdle1 : dU (G.otherEnd w₀ g) ≤ 1 := by omega
                      have hsub_in : Rem.filter (fun f' => G.Incident (G.otherEnd w₀ g) f') ⊆
                          Finset.univ.filter (fun f' : E => G.Incident (G.otherEnd w₀ g) f' ∧ G.otherEnd (G.otherEnd w₀ g) f' ∈ U) := by
                        intro f' hf'
                        have ⟨hf'R, hf'z⟩ := Finset.mem_filter.mp hf'
                        obtain ⟨j', _, hf'to⟩ := Finset.mem_biUnion.mp hf'R
                        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'z, ?_⟩
                        rw [← G.incident_otherEnd_of_ne hf'z (Finset.mem_filter.mp hf'to).2.1 (fun h => hz_notU (h ▸ huU j'))]
                        exact huU j'
                      exact le_trans (Finset.card_le_card hsub_in) hdle1
                    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
                _ = N1w0.card := by simp
            omega
          obtain ⟨g₁, hg1_N1, f₁, hf1_Rem, hf1_z1, hdU_z1⟩ := hex_g1
          let z₁ := G.otherEnd w₀ g₁
          obtain ⟨j₁, hj1_flt, hf1_to⟩ := Finset.mem_biUnion.mp hf1_Rem
          have ⟨hj1_i0, hj1_j0⟩ := (Finset.mem_filter.mp hj1_flt).2
          have ⟨hf1u, hf1o⟩ := (Finset.mem_filter.mp hf1_to).2
          have hg1w := (Finset.mem_filter.mp hg1_N1).2
          have hg1O := (Finset.mem_filter.mp (Finset.mem_filter.mp hg1_N1).1).2
          have hz1_notU : z₁ ∉ U := by
            rcases G.otherEnd_incident hg1w with h | h; exact fun hm => hg1O.1 (h ▸ hm); exact fun hm => hg1O.2 (h ▸ hm)
          have hz1_eq : G.otherEnd (u j₁) f₁ = z₁ :=
            (G.incident_otherEnd_of_ne hf1u hf1_z1 (show z₁ ≠ u j₁ from fun h => hz1_notU (h ▸ huU j₁))).symm
          -- Compute |avail(f₁)| ≥ 12! Because |C j₁| = 5, N1 z₁ has g₁ (whose colAt w₀ ⊆ C i₀ = I!) + at most 1 other edge (≤ 3 colors)!
          have hf1_avail_ge12 : 12 ≤ (G.avail D₀ φ₀ f₁).card := by
            -- First |C j₁| = 5 (since dU z₁ = 2!)
            have hCj1_eq5 : (C j₁).card = 5 := by
              have hpos : 0 < ((toOut (u j₁)).erase f₁).card := by rw [Finset.card_erase_of_mem hf1_to, hto_eq2 j₁]; omega
              obtain ⟨fs, hfs⟩ := Finset.card_pos.mp hpos
              have hfs_to := Finset.mem_of_mem_erase hfs
              have hpair : toOut (u j₁) = {f₁, fs} := by
                symm; apply Finset.eq_of_subset_of_card_le
                · intro g hg; rcases Finset.mem_insert.mp hg with rfl | h2; exact hf1_to; rw [Finset.mem_singleton.mp h2]; exact hfs_to
                · rw [Finset.card_pair (Finset.mem_erase.mp hfs).1.symm, hto_eq2 j₁]
              have hC_eq : C j₁ = colAt z₁ ∪ colAt (G.otherEnd (u j₁) fs) := by
                dsimp only [C]; rw [hpair, Finset.biUnion_insert, Finset.singleton_biUnion, hz1_eq]
              have h1 := hcolAt_le_4_sub_dU z₁ hz1_notU
              have h2 := hcolAt_le_4_sub_dU (G.otherEnd (u j₁) fs) (Finset.mem_filter.mp hfs_to).2.2
              have h3 : 1 ≤ dU (G.otherEnd (u j₁) fs) := by
                refine Finset.card_pos.mpr ⟨fs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident (Finset.mem_filter.mp hfs_to).2.1, ?_⟩⟩
                rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident (Finset.mem_filter.mp hfs_to).2.1)
                  (Finset.mem_filter.mp hfs_to).2.1 (G.otherEnd_ne (Finset.mem_filter.mp hfs_to).2.1).symm]; exact huU j₁
              have h5 : 5 ≤ (C j₁).card := by have := Finset.card_le_card (hI_sub_C j₁); omega
              have hdz1 : dU z₁ = 2 := hdU_z1
              have hu := Finset.card_union_le (colAt z₁) (colAt (G.otherEnd (u j₁) fs)); rw [← hC_eq] at hu; omega
            -- N1 z₁ has size ≤ 2 and contains g₁!
            let N1z1 := D₀.filter (fun g => G.Incident z₁ g)
            have hg1_in_z1 : g₁ ∈ N1z1 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1O⟩, G.otherEnd_incident hg1w⟩
            have hN1z1_le2 : N1z1.card ≤ 2 := by
              let toInU_z1 := Finset.univ.filter (fun g : E => G.Incident z₁ g ∧ G.otherEnd z₁ g ∈ U)
              have hdisj : Disjoint N1z1 toInU_z1 := by
                rw [Finset.disjoint_left]; intro g h1 h2
                have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                have ⟨hgz, hgo⟩ := (Finset.mem_filter.mp h2).2
                rcases G.otherEnd_incident hgz with h | h; exact hgO.1 (h ▸ hgo); exact hgO.2 (h ▸ hgo)
              have hsub : N1z1 ∪ toInU_z1 ⊆ Finset.univ.filter (fun g : E => G.Incident z₁ g) := by
                intro g hg; rcases Finset.mem_union.mp hg with h1 | h2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
              have h1 := le_trans (Finset.card_le_card hsub) (hΔ z₁)
              rw [Finset.card_union_of_disjoint hdisj] at h1
              have hdz1 : dU z₁ = 2 := hdU_z1; change N1z1.card + dU z₁ ≤ 4 at h1; omega
            -- Cover forbidden colors of f₁ by C j₁ ∪ ((N1z1.erase g₁).biUnion (fun g => ((D₀.filter (Incident (otherEnd z₁ g))).erase g).image φ₀))!
            let restCols := (N1z1.erase g₁).biUnion (fun g => ((D₀.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g).image φ₀)
            have hcov_f1 : (D₀.filter (fun f => G.Conflict f₁ f)).image φ₀ ⊆ C j₁ ∪ restCols := by
              intro c hc
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
              have ⟨hfD0, hcf⟩ := Finset.mem_filter.mp hf
              have hcov := G.conflict_outside_cover U (e := f₁) f hfD0 hcf
              have hN1u := G.N1_eq_empty_of_mem U (huU j₁)
              have hends : ((G.ends f₁).1 = u j₁ ∧ (G.ends f₁).2 = z₁) ∨ ((G.ends f₁).1 = z₁ ∧ (G.ends f₁).2 = u j₁) := by
                have hne : z₁ ≠ u j₁ := hz1_eq ▸ G.otherEnd_ne hf1u
                rcases hf1u with h1 | h1 <;> rcases hf1_z1 with h2 | h2
                · exact absurd (h1.trans h2.symm) hne.symm
                · exact Or.inl ⟨h1.symm, h2.symm⟩
                · exact Or.inr ⟨h2.symm, h1.symm⟩
                · exact absurd (h1.trans h2.symm) hne.symm
              have hraw : f ∈ N1z1 ∪
                  (Finset.univ.filter (fun g : E => G.Incident z₁ g ∧ G.otherEnd z₁ g ∉ U)).biUnion
                    (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd z₁ g) f')) ∪
                  (toOut (u j₁)).biUnion (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd (u j₁) g) f')) := by
                rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · simp only [h1, h2] at hcov
                  rw [hN1u, Finset.empty_union] at hcov
                  rcases Finset.mem_union.mp hcov with hL | hR
                  · rcases Finset.mem_union.mp hL with hLL | hLR
                    exact Finset.mem_union_left _ (Finset.mem_union_left _ hLL)
                    exact Finset.mem_union_right _ hLR
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
                · simp only [h1, h2] at hcov
                  rw [hN1u, Finset.union_empty] at hcov; exact hcov
              rcases Finset.mem_union.mp hraw with hL | hR
              · rcases Finset.mem_union.mp hL with hfN1 | hfN2
                · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨f₁, hf1_to, hz1_eq ▸ Finset.mem_image_of_mem φ₀ hfN1⟩)
                · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hfN2
                  have ⟨hgz, hgo⟩ := (Finset.mem_filter.mp hg).2
                  have hgO : G.OutsideSet U g := by
                    have hgi := G.otherEnd_incident hgz; have hne := G.otherEnd_ne hgz
                    rcases hgz with h | h
                    · refine ⟨h ▸ hz1_notU, ?_⟩; rcases hgi with h2 | h2; exact absurd (h2.trans h.symm) hne; exact h2 ▸ hgo
                    · refine ⟨?_, h ▸ hz1_notU⟩; rcases hgi with h2 | h2; exact h2 ▸ hgo; exact absurd (h2.trans h.symm) hne
                  have hgN1z : g ∈ N1z1 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgz⟩
                  by_cases hfg_eq : f = g
                  · subst hfg_eq
                    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨f₁, hf1_to, hz1_eq ▸ Finset.mem_image_of_mem φ₀ hgN1z⟩)
                  · by_cases hgg1 : g = g₁
                    · rw [hgg1] at hfg
                      have ho_w0 : G.otherEnd z₁ g₁ = w₀ :=
                        (G.incident_otherEnd_of_ne (G.otherEnd_incident hg1w) hg1w (G.otherEnd_ne hg1w).symm).symm
                      have hc_w0 : φ₀ f ∈ colAt w₀ := by rw [← ho_w0]; exact Finset.mem_image_of_mem φ₀ hfg
                      have hc_I : φ₀ f ∈ I := hCi0_eq5.2.2 ▸ Finset.mem_biUnion.mpr ⟨e₀, he0_to, hc_w0⟩
                      exact Finset.mem_union_left _ (hI_sub_C j₁ hc_I)
                    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hgg1, hgN1z⟩,
                        Finset.mem_image_of_mem φ₀ (Finset.mem_erase.mpr ⟨hfg_eq, hfg⟩)⟩)
              · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hR
                exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem φ₀ hfg⟩)
            have hrest_le3 : restCols.card ≤ 3 := by
              calc restCols.card ≤ ∑ g ∈ N1z1.erase g₁, (((D₀.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g).image φ₀).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _g ∈ N1z1.erase g₁, 3 := by
                      apply Finset.sum_le_sum; intro g hg
                      have hgz := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
                      have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).1).2
                      have hg_in : g ∈ D₀.filter (fun f => G.Incident (G.otherEnd z₁ g) f) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, G.otherEnd_incident hgz⟩
                      have h1 : (((D₀.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g).image φ₀).card ≤
                          ((D₀.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).erase g).card := Finset.card_image_le
                      rw [Finset.card_erase_of_mem hg_in] at h1
                      have hle_deg : (D₀.filter (fun f => G.Incident (G.otherEnd z₁ g) f)).card ≤ G.degree (G.otherEnd z₁ g) :=
                        Finset.card_le_card (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
                      have h4 := hΔ (G.otherEnd z₁ g); omega
                _ = (N1z1.erase g₁).card * 3 := by simp
                _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 (by rw [Finset.card_erase_of_mem hg1_in_z1]; omega)
            have hav : (G.avail D₀ φ₀ f₁).card = 20 - ((D₀.filter (fun f => G.Conflict f₁ f)).image φ₀).card := by
              unfold avail; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have h1 := le_trans (Finset.card_le_card hcov_f1) (Finset.card_union_le _ _)
            omega
          -- Finally, z₁ has at most 1 edge in D₀ other than g₁, so z₁ cannot be adjacent to BOTH w_sib and wf_sib!
          have hex_nadj : ¬ G.Adj z₁ w_sib ∨ ¬ G.Adj z₁ wf_sib := by
            by_contra hboth; push Not at hboth
            obtain ⟨ha1, ha2⟩ := hboth
            obtain ⟨h_a, hha_z, hha_ws, hha_o⟩ := exists_edge_between G ha1
            obtain ⟨h_b, hhb_z, hhb_wf, hhb_o⟩ := exists_edge_between G ha2
            have hne_ab : h_a ≠ h_b := fun heq => hwsib_ne_wfsib (hha_o.symm.trans ((congrArg (G.otherEnd z₁) heq).trans hhb_o))
            have hne_ag1 : h_a ≠ g₁ := by
              intro heq
              have : w_sib = w₀ := hha_o.symm.trans ((congrArg (G.otherEnd z₁) heq).trans
                (G.incident_otherEnd_of_ne (G.otherEnd_incident hg1w) hg1w (G.otherEnd_ne hg1w).symm).symm)
              rw [this] at hCi0_eq5; omega
            have hne_bg1 : h_b ≠ g₁ := by
              intro heq
              have : wf_sib = w₀ := hhb_o.symm.trans ((congrArg (G.otherEnd z₁) heq).trans
                (G.incident_otherEnd_of_ne (G.otherEnd_incident hg1w) hg1w (G.otherEnd_ne hg1w).symm).symm)
              rw [this] at hdU_wfsib; omega
            -- So {g₁, h_a, h_b} are 3 distinct edges of D₀ incident to z₁, plus 2 edges to U => deg(z₁) ≥ 5!
            let toInU_z1 := Finset.univ.filter (fun g : E => G.Incident z₁ g ∧ G.otherEnd z₁ g ∈ U)
            have h3_disj : Disjoint ({g₁, h_a, h_b} : Finset E) toInU_z1 := by
              rw [Finset.disjoint_left]; intro g hg1 hg2
              have ⟨hgz, hgo⟩ := (Finset.mem_filter.mp hg2).2
              rcases Finset.mem_insert.mp hg1 with hg_eq | hg1'
              · rw [hg_eq] at hgo
                have : G.otherEnd z₁ g₁ = w₀ :=
                  (G.incident_otherEnd_of_ne (G.otherEnd_incident hg1w) hg1w (G.otherEnd_ne hg1w).symm).symm
                exact hw0_notU (this ▸ hgo)
              · rcases Finset.mem_insert.mp hg1' with hg_eq | hg1''
                · rw [hg_eq] at hgo; exact hwsib_notU (hha_o ▸ hgo)
                · rw [Finset.mem_singleton] at hg1''; rw [hg1''] at hgo; have hwfsib_notU : wf_sib ∉ U := hfsib_o; exact hwfsib_notU (hhb_o ▸ hgo)
            have hsub : ({g₁, h_a, h_b} : Finset E) ∪ toInU_z1 ⊆ Finset.univ.filter (fun g : E => G.Incident z₁ g) := by
              intro g hg
              rcases Finset.mem_union.mp hg with h1 | h2
              · rcases Finset.mem_insert.mp h1 with rfl | h1'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hg1w⟩
                rcases Finset.mem_insert.mp h1' with rfl | h1''
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hha_z⟩
                rw [Finset.mem_singleton.mp h1'']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhb_z⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
            have hcard3 : ({g₁, h_a, h_b} : Finset E).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne_ag1.symm, hne_bg1.symm]), Finset.card_pair hne_ab]
            have hle := le_trans (Finset.card_le_card hsub) (hΔ z₁)
            rw [Finset.card_union_of_disjoint h3_disj, hcard3] at hle
            have hdz1 : dU z₁ = 2 := hdU_z1; change 3 + dU z₁ ≤ 4 at hle; omega
          -- Helper: if ¬ G.Adj z₁ w_star and e_star = (u j_star, w_star) with dU w_star = 1, j_star ≠ j₁,
          -- and no edge from u j_star hits z₁, then ¬ G.Conflict f₁ e_star, giving |avail(f₁)| + |avail(e_star)| ≥ 12 + 5 = 17 > 15!
          have hpair_from_nadj : ∀ (j_s : Fin 4) (e_s : E), j_s ≠ j₁ → e_s ∈ toOut (u j_s) →
              dU (G.otherEnd (u j_s) e_s) = 1 → ¬ G.Adj z₁ (G.otherEnd (u j_s) e_s) →
              (∀ g ∈ toOut (u j_s), G.otherEnd (u j_s) g ≠ z₁) →
              G.HasStrongColoring 20 := by
            intro j_s e_s hjs_ne hes_to hdU_ws hnadj hjs_noz1
            let ws := G.otherEnd (u j_s) e_s
            have ⟨hesu, heso⟩ := (Finset.mem_filter.mp hes_to).2
            have hws_notU : ws ∉ U := heso
            have hws_ne_z1 : ws ≠ z₁ := fun h => by have hdz1 : dU z₁ = 2 := hdU_z1; change dU ws = 1 at hdU_ws; rw [h] at hdU_ws; omega
            have hnconf : ¬ G.Conflict f₁ e_s := by
              rintro ⟨a, b, ha, hb, hab⟩
              have ha_c : a = u j₁ ∨ a = z₁ := by
                by_cases h : a = u j₁; exact Or.inl h; exact Or.inr (hz1_eq ▸ G.incident_otherEnd_of_ne hf1u ha h)
              have hb_c : b = u j_s ∨ b = ws := by
                by_cases h : b = u j_s; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne hesu hb h)
              rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl
              · rcases hab with h | h; exact hjs_ne (hu_inj h.symm); exact hno_u j₁ j_s h
              · rcases hab with h | h
                · exact hws_notU (h ▸ huU j₁)
                · obtain ⟨g, hgu, hgw, hgo⟩ := exists_edge_between G h
                  have h1 : e_s ∈ Finset.univ.filter (fun g' : E => G.Incident ws g' ∧ G.otherEnd ws g' ∈ U) := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hesu, ?_⟩
                    rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hesu) hesu (G.otherEnd_ne hesu).symm]; exact huU j_s
                  have h2 : g ∈ Finset.univ.filter (fun g' : E => G.Incident ws g' ∧ G.otherEnd ws g' ∈ U) := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, ?_⟩
                    rw [← G.incident_otherEnd_of_ne hgw hgu (show u j₁ ≠ ws from fun he => hws_notU (he ▸ huU j₁))]; exact huU j₁
                  have heq := Finset.card_le_one.mp (show (Finset.univ.filter (fun g' : E => G.Incident ws g' ∧ G.otherEnd ws g' ∈ U)).card ≤ 1 by exact hdU_ws.le) e_s h1 g h2
                  have hto_g : g ∈ toOut (u j₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu, hgo ▸ heso⟩
                  exact Finset.disjoint_left.mp (hdisj_toOut j₁ j_s hjs_ne.symm) hto_g (heq ▸ hes_to)
              · rcases hab with h | h
                · exact hz1_notU (h ▸ huU j_s)
                · obtain ⟨g, hgz, hgujs, _⟩ := exists_edge_between G h
                  have hgo' : G.otherEnd (u j_s) g = z₁ :=
                    (G.incident_otherEnd_of_ne hgujs hgz (fun he => hz1_notU (he ▸ huU j_s))).symm
                  have hg_to : g ∈ toOut (u j_s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgujs, hgo' ▸ hz1_notU⟩
                  exact hjs_noz1 g hg_to hgo'
              · rcases hab with h | h; exact hws_ne_z1 h.symm; exact hnadj h
            have hf1X : f₁ ∈ X := Finset.mem_biUnion.mpr ⟨u j₁, Finset.mem_image_of_mem u (Finset.mem_univ _), hf1_to⟩
            have hesX : e_s ∈ X := Finset.mem_biUnion.mpr ⟨u j_s, Finset.mem_image_of_mem u (Finset.mem_univ _), hes_to⟩
            have hne_f1_es : f₁ ≠ e_s := fun h => Finset.disjoint_left.mp (hdisj_toOut j₁ j_s hjs_ne.symm) hf1_to (h ▸ hes_to)
            have ha_es : 5 ≤ (G.avail D₀ φ₀ e_s).card := by have := hX_ext_bound j_s e_s hes_to; omega
            have hsub1 := hX_avail_sub_compl_I f₁ hf1X
            have hsub2 := hX_avail_sub_compl_I e_s hesX
            have hinter_pos : 0 < (G.avail D₀ φ₀ f₁ ∩ G.avail D₀ φ₀ e_s).card := by
              have hu_le : (G.avail D₀ φ₀ f₁ ∪ G.avail D₀ φ₀ e_s).card ≤ (Finset.univ \ I : Finset (Fin 20)).card :=
                Finset.card_le_card (Finset.union_subset hsub1 hsub2)
              have hadd := Finset.card_union_add_card_inter (G.avail D₀ φ₀ f₁) (G.avail D₀ φ₀ e_s)
              omega
            obtain ⟨c, hc⟩ := Finset.card_pos.mp hinter_pos
            exact hfinish_one_pair hI5 ⟨f₁, hf1X, e_s, hesX, hne_f1_es, hnconf, c,
              (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
          have hz1_ne_w0 : z₁ ≠ w₀ := G.otherEnd_ne hg1w
          rcases hex_nadj with hn1 | hn2
          · refine hpair_from_nadj i₀ e_sib hj1_i0.symm hesib_to hCi0_eq5.2.1 hn1 ?_
            intro g hg; rw [hto_pair] at hg
            rcases Finset.mem_insert.mp hg with rfl | h2
            · exact hz1_ne_w0.symm
            · rw [Finset.mem_singleton] at h2; rw [h2]; intro heq; have hdz1 : dU z₁ = 2 := hdU_z1; change w_sib = z₁ at heq; rw [heq] at hCi0_eq5; omega
          · refine hpair_from_nadj j₀ f_sib hj1_j0.symm hfsib_to hdU_wfsib hn2 ?_
            intro g hg
            have hf0_pair : toOut (u j₀) = {f₀, f_sib} := by
              symm; apply Finset.eq_of_subset_of_card_le
              · intro g' hg'; rcases Finset.mem_insert.mp hg' with rfl | h2
                exact hf0_to; rw [Finset.mem_singleton.mp h2]; exact hfsib_to
              · rw [Finset.card_pair hfsib_ne.symm, hto_eq2 j₀]
            rw [hf0_pair] at hg
            rcases Finset.mem_insert.mp hg with hg1 | h2
            · rw [hg1]
              have hf0_o : G.otherEnd (u j₀) f₀ = w₀ :=
                (G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf0_to).2.1 hf0w (show w₀ ≠ u j₀ from fun h => hw0_notU (h ▸ huU j₀))).symm
              rw [hf0_o]; exact hz1_ne_w0.symm
            · rw [Finset.mem_singleton] at h2; rw [h2]; intro heq; have hdz1 : dU z₁ = 2 := hdU_z1; change wf_sib = z₁ at heq; rw [heq] at hdU_wfsib; omega
    · -- Subcase 2A: ALL 8 outer vertices have dU w = 1!
      push Not at hex_dU2
      have hdU1_all : ∀ (j : Fin 4), ∀ f ∈ toOut (u j), dU (G.otherEnd (u j) f) = 1 := by
        intro j f hf
        have hlt := hex_dU2 j f hf
        have ⟨hfu, _⟩ := (Finset.mem_filter.mp hf).2
        have hpos : 1 ≤ dU (G.otherEnd (u j) f) := by
          refine Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hfu, ?_⟩⟩
          rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hfu) hfu (G.otherEnd_ne hfu).symm]; exact huU j
        omega
      -- Every e ∈ X has |avail(e)| ≥ 5 + 2 * extConf(e) and extConf(e) ≤ 3!
      have hX_av_2ext : ∀ (j : Fin 4) (e : E), e ∈ toOut (u j) →
          5 + 2 * (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ (G.avail D₀ φ₀ e).card ∧
          (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ 3 := by
        intro j e he
        have ⟨heu, heo⟩ := (Finset.mem_filter.mp he).2
        have hd1 := hdU1_all j e he
        have hforb := k2m_forbidden_colors_le_of_I G hΔ U u huU hto_u_le2 φ₀ j e heu heo (by change 3 ≤ I.card; omega)
        have hext_le_hit := ext_conf_le_N1hit_of_all_dU_one G hsimp U u huU hu_inj hno_u hdU1_all j e heu heo
        have hN1_le3 : (D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).card ≤ 3 := by
          have hgnotO : ¬ G.OutsideSet U e := fun hO => by
            rcases heu with h | h; exact hO.1 (h ▸ huU j); exact hO.2 (h ▸ huU j)
          exact G.card_N1_le U hΔ (G.otherEnd_incident heu) hgnotO
        have hhit_le3 : ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter
            (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card ≤ 3 :=
          le_trans (Finset.card_filter_le _ _) hN1_le3
        have hC6 := hC_le6 j
        have hav : (G.avail D₀ φ₀ e).card = 20 - ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card := by
          unfold avail; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        change ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card + ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card * (I.card - 3) ≤ (C j).card + (4 - dU (G.otherEnd (u j) e)) * 3 at hforb
        change (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card at hext_le_hit
        rw [hI5, hd1] at hforb
        constructor <;> omega
      obtain ⟨J, hJ_sub, hJ_ind, hJ_max⟩ := G.exists_maximal_indep_set X
      have hcov8 := hcov_indep X J (le_refl _) hJ_sub hJ_max
      rw [hX_eq8] at hcov8
      -- For each e ∈ J, conf_in_X(e) ≤ 1 + extConf(e) ≤ 4, and 5 + 2 * extConf(e) ≤ |avail(e)|!
      have hJ_term : ∀ e ∈ J,
          1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ 5 ∧
          3 + 2 * (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) ≤ (G.avail D₀ φ₀ e).card + 2 := by
        intro e heJ
        obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp (hJ_sub heJ)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have ⟨hav2, hext3⟩ := hX_av_2ext j e hto
        have hsub : X.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆
            (toOut (u j)).erase e ∪ X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f) := by
          intro f hf
          have ⟨hfX, hfne, hcf⟩ := Finset.mem_filter.mp hf
          by_cases hfj : G.Incident (u j) f
          · obtain ⟨v', hv', hf'to⟩ := Finset.mem_biUnion.mp hfX
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hv'
            have hjeq : j' = j := by
              by_contra hne
              exact (Finset.mem_filter.mp hf'to).2.2
                ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf'to).2.1 hfj (fun h => hne (hu_inj h.symm))).symm ▸ huU j)
            subst hjeq; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfne, hf'to⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfX, hfj, hcf⟩)
        have hle1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have her : ((toOut (u j)).erase e).card = 1 := by rw [Finset.card_erase_of_mem hto, hto_eq2 j]
        omega
      have hJ_ge2 : 2 ≤ J.card := by
        have h5 : 8 ≤ 5 * J.card := by
          calc 8 ≤ ∑ e ∈ J, (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) := hcov8
            _ ≤ ∑ _e ∈ J, 5 := Finset.sum_le_sum (fun e he => (hJ_term e he).1)
            _ = 5 * J.card := by simp [mul_comm]
        omega
      have hsum_gt15 : 15 < ∑ e ∈ J, (G.avail D₀ φ₀ e).card := by
        have h1 : ∑ e ∈ J, (3 + 2 * (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card)) ≤
            ∑ e ∈ J, ((G.avail D₀ φ₀ e).card + 2) :=
          Finset.sum_le_sum (fun e he => (hJ_term e he).2)
        have h1l : ∑ e ∈ J, (3 + 2 * (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card)) = 3 * J.card + 2 * ∑ e ∈ J, (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
        have h1r : ∑ e ∈ J, ((G.avail D₀ φ₀ e).card + 2) = (∑ e ∈ J, (G.avail D₀ φ₀ e).card) + 2 * J.card := by rw [Finset.sum_add_distrib]; simp [mul_comm]
        rw [h1l, h1r] at h1
        omega
      obtain ⟨e₁, he1J, e₂, he2J, hne12, c, hc1, hc2⟩ :=
        exists_shared_color_of_sum_gt (fun e he => hX_avail_sub_compl_I e (hJ_sub he)) (hcomp15 ▸ hsum_gt15)
      exact hfinish_one_pair hI5 ⟨e₁, hJ_sub he1J, e₂, hJ_sub he2J, hne12, hJ_ind e₁ he1J e₂ he2J hne12, c, hc1, hc2⟩
  · -- ========================================================================
    -- SUBCASE 3: |I| = 6, |X| = 8, |univ \ I| = 14. Find TWO disjoint shared pairs!
    -- ========================================================================
    have hI6 : I.card = 6 := by omega
    have hcomp14 : (Finset.univ \ I : Finset (Fin 20)).card = 14 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    -- All 8 outer vertices have dU = 1!
    have hdU1_all : ∀ (j : Fin 4), ∀ f ∈ toOut (u j), dU (G.otherEnd (u j) f) = 1 := by
      intro j f hf
      have ⟨hfu, hfo⟩ := (Finset.mem_filter.mp hf).2
      have hpos : 0 < ((toOut (u j)).erase f).card := by rw [Finset.card_erase_of_mem hf, hto_eq2 j]; omega
      obtain ⟨fs, hfs⟩ := Finset.card_pos.mp hpos
      have hfs_to := Finset.mem_of_mem_erase hfs
      have hpair : toOut (u j) = {f, fs} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro g hg; rcases Finset.mem_insert.mp hg with rfl | h2; exact hf; rw [Finset.mem_singleton.mp h2]; exact hfs_to
        · rw [Finset.card_pair (Finset.mem_erase.mp hfs).1.symm, hto_eq2 j]
      have hC_eq : C j = colAt (G.otherEnd (u j) f) ∪ colAt (G.otherEnd (u j) fs) := by
        dsimp only [C]; rw [hpair, Finset.biUnion_insert, Finset.singleton_biUnion]
      have h6 : 6 ≤ (C j).card := by have := Finset.card_le_card (hI_sub_C j); omega
      have h1 := hcolAt_le_4_sub_dU (G.otherEnd (u j) f) hfo
      have h2 := hcolAt_le_4_sub_dU (G.otherEnd (u j) fs) (Finset.mem_filter.mp hfs_to).2.2
      have h3 : 1 ≤ dU (G.otherEnd (u j) f) := by
        refine Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hfu, ?_⟩⟩
        rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hfu) hfu (G.otherEnd_ne hfu).symm]; exact huU j
      have h4 : 1 ≤ dU (G.otherEnd (u j) fs) := by
        refine Finset.card_pos.mpr ⟨fs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident (Finset.mem_filter.mp hfs_to).2.1, ?_⟩⟩
        rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident (Finset.mem_filter.mp hfs_to).2.1)
          (Finset.mem_filter.mp hfs_to).2.1 (G.otherEnd_ne (Finset.mem_filter.mp hfs_to).2.1).symm]; exact huU j
      have hu := Finset.card_union_le (colAt (G.otherEnd (u j) f)) (colAt (G.otherEnd (u j) fs))
      rw [← hC_eq] at hu; omega
    -- Every e ∈ X has |avail(e)| ≥ 5 + 3 * extConf(e) and extConf(e) ≤ 3!
    have hX_av_3ext : ∀ (j : Fin 4) (e : E), e ∈ toOut (u j) →
        5 + 3 * (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ (G.avail D₀ φ₀ e).card ∧
        (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ 3 := by
      intro j e he
      have ⟨heu, heo⟩ := (Finset.mem_filter.mp he).2
      have hd1 := hdU1_all j e he
      have hforb := k2m_forbidden_colors_le_of_I G hΔ U u huU hto_u_le2 φ₀ j e heu heo (by change 3 ≤ I.card; omega)
      have hext_le_hit := ext_conf_le_N1hit_of_all_dU_one G hsimp U u huU hu_inj hno_u hdU1_all j e heu heo
      have hN1_le3 : (D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).card ≤ 3 := by
        have hgnotO : ¬ G.OutsideSet U e := fun hO => by
          rcases heu with h | h; exact hO.1 (h ▸ huU j); exact hO.2 (h ▸ huU j)
        exact G.card_N1_le U hΔ (G.otherEnd_incident heu) hgnotO
      have hhit_le3 : ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter
          (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card ≤ 3 :=
        le_trans (Finset.card_filter_le _ _) hN1_le3
      have hC6 := hC_le6 j
      have hav : (G.avail D₀ φ₀ e).card = 20 - ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card := by
        unfold avail; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      change ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card + ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card * (I.card - 3) ≤ (C j).card + (4 - dU (G.otherEnd (u j) e)) * 3 at hforb
      change (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card at hext_le_hit
      rw [hI6, hd1] at hforb
      constructor <;> omega
    -- Step 1: First shared pair (e₁, e₂) with color c₁ ∈ Finset.univ \ I!
    obtain ⟨J₁, hJ1_sub, hJ1_ind, hJ1_max⟩ := G.exists_maximal_indep_set X
    have hcov8 := hcov_indep X J₁ (le_refl _) hJ1_sub hJ1_max
    rw [hX_eq8] at hcov8
    have hJ1_term : ∀ e ∈ J₁,
        1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ 5 ∧
        3 * (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) ≤ (G.avail D₀ φ₀ e).card + 1 := by
      intro e heJ
      obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp (hJ1_sub heJ)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have ⟨hav3, hext3⟩ := hX_av_3ext j e hto
      have hsub : X.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆
          (toOut (u j)).erase e ∪ X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f) := by
        intro f hf
        have ⟨hfX, hfne, hcf⟩ := Finset.mem_filter.mp hf
        by_cases hfj : G.Incident (u j) f
        · obtain ⟨v', hv', hf'to⟩ := Finset.mem_biUnion.mp hfX
          obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hv'
          have hjeq : j' = j := by
            by_contra hne
            exact (Finset.mem_filter.mp hf'to).2.2
              ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf'to).2.1 hfj (fun h => hne (hu_inj h.symm))).symm ▸ huU j)
          subst hjeq; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfne, hf'to⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfX, hfj, hcf⟩)
      have hle1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have her : ((toOut (u j)).erase e).card = 1 := by rw [Finset.card_erase_of_mem hto, hto_eq2 j]
      omega
    have hsum1_gt14 : 14 < ∑ e ∈ J₁, (G.avail D₀ φ₀ e).card := by
      have h1 : ∑ e ∈ J₁, (3 * (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card)) ≤
          ∑ e ∈ J₁, ((G.avail D₀ φ₀ e).card + 1) := Finset.sum_le_sum (fun e he => (hJ1_term e he).2)
      rw [← Finset.mul_sum] at h1
      have h1r : ∑ e ∈ J₁, ((G.avail D₀ φ₀ e).card + 1) = (∑ e ∈ J₁, (G.avail D₀ φ₀ e).card) + J₁.card := by rw [Finset.sum_add_distrib]; simp
      rw [h1r] at h1
      have hJ1_le4 : J₁.card ≤ 4 := by
        -- Independent set contains at most 1 edge per group u j (since edges at u j conflict)!
        have hinj : ∀ e ∈ J₁, ∃ j : Fin 4, e ∈ toOut (u j) := by
          intro e he; obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp (hJ1_sub he)
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨j, hto⟩
        -- Map each e ∈ J₁ to its group j ∈ Fin 4 injectively
        have hcard_per : ∀ j : Fin 4, (J₁.filter (fun e => e ∈ toOut (u j))).card ≤ 1 := by
          intro j; refine Finset.card_le_one.mpr ?_
          intro a ha b hb; by_contra hne
          have haJ := (Finset.mem_filter.mp ha).1; have hbJ := (Finset.mem_filter.mp hb).1
          have hau' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2.1
          have hbu' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2.1
          exact hJ1_ind a haJ b hbJ hne ⟨u j, u j, hau', hbu', Or.inl rfl⟩
        have hsubJ : J₁ ⊆ Finset.univ.biUnion (fun j : Fin 4 => J₁.filter (fun e => e ∈ toOut (u j))) := by
          intro e he; obtain ⟨j, hj⟩ := hinj e he
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hj⟩⟩
        calc J₁.card ≤ _ := Finset.card_le_card hsubJ
          _ ≤ ∑ j : Fin 4, (J₁.filter (fun e => e ∈ toOut (u j))).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin 4, 1 := Finset.sum_le_sum (fun j _ => hcard_per j)
          _ = 4 := by simp
      omega
    obtain ⟨e₁, he1J, e₂, he2J, hne12, c₁, hc1_1, hc1_2⟩ :=
      exists_shared_color_of_sum_gt (fun e he => hX_avail_sub_compl_I e (hJ1_sub he)) (hcomp14 ▸ hsum1_gt14)
    have he1X := hJ1_sub he1J
    have he2X := hJ1_sub he2J
    have hnconf12 := hJ1_ind e₁ he1J e₂ he2J hne12
    -- Note e₁ and e₂ lie in DIFFERENT groups i₁ ≠ i₂!
    obtain ⟨v₁, hv1, he1_to⟩ := Finset.mem_biUnion.mp he1X
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨v₂, hv2, he2_to⟩ := Finset.mem_biUnion.mp he2X
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv2
    have hi12 : i₁ ≠ i₂ := by
      intro heq; subst heq
      exact hnconf12 ⟨u i₁, u i₁, (Finset.mem_filter.mp he1_to).2.1, (Finset.mem_filter.mp he2_to).2.1, Or.inl rfl⟩
    -- Step 2: Let X' = (X.erase e₁).erase e₂ (card = 6) and L'(e) = (avail D₀ φ₀ e).erase c₁ ⊆ (univ \ I).erase c₁ (card = 13)!
    let X' := (X.erase e₁).erase e₂
    have he2_er : e₂ ∈ X.erase e₁ := Finset.mem_erase.mpr ⟨hne12.symm, he2X⟩
    have hX'_card : X'.card = 6 := by
      dsimp only [X']; rw [Finset.card_erase_of_mem he2_er, Finset.card_erase_of_mem he1X, hX_eq8]
    have hX'_sub : X' ⊆ X := fun f hf => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hf)
    have hc1_mem : c₁ ∈ (Finset.univ \ I : Finset (Fin 20)) := hX_avail_sub_compl_I e₁ he1X hc1_1
    have hcomp13 : ((Finset.univ \ I : Finset (Fin 20)).erase c₁).card = 13 := by
      rw [Finset.card_erase_of_mem hc1_mem, hcomp14]
    obtain ⟨J₂, hJ2_sub, hJ2_ind, hJ2_max⟩ := G.exists_maximal_indep_set X'
    have hcov6 := hcov_indep X' J₂ hX'_sub hJ2_sub hJ2_max
    rw [hX'_card] at hcov6
    -- Bound siblings in X': at most 2 elements of J₂ lie in groups outside {i₁, i₂}!
    let J₂_sib := J₂.filter (fun e => ¬ G.Incident (u i₁) e ∧ ¬ G.Incident (u i₂) e)
    have hJ2_sib_le2 : J₂_sib.card ≤ 2 := by
      have hcard_per : ∀ j : Fin 4, (J₂_sib.filter (fun e => e ∈ toOut (u j))).card ≤ 1 := by
        intro j; refine Finset.card_le_one.mpr ?_
        intro a ha b hb; by_contra hne
        have haJ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        have hbJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
        have hau' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2.1
        have hbu' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2.1
        exact hJ2_ind a haJ b hbJ hne ⟨u j, u j, hau', hbu', Or.inl rfl⟩
      have hsub : J₂_sib ⊆ (Finset.univ \ {i₁, i₂}).biUnion (fun j : Fin 4 => J₂_sib.filter (fun e => e ∈ toOut (u j))) := by
        intro e he
        have ⟨heJ2, hnot1, hnot2⟩ := Finset.mem_filter.mp he
        obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp (hX'_sub (hJ2_sub heJ2))
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hj1 : j ≠ i₁ := fun h => hnot1 (h ▸ (Finset.mem_filter.mp hto).2.1)
        have hj2 : j ≠ i₂ := fun h => hnot2 (h ▸ (Finset.mem_filter.mp hto).2.1)
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hj1, hj2]⟩,
          Finset.mem_filter.mpr ⟨he, hto⟩⟩
      calc J₂_sib.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin 4)), (J₂_sib.filter (fun e => e ∈ toOut (u j))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin 4)), 1 := Finset.sum_le_sum (fun j _ => hcard_per j)
        _ = 2 := by simp [Finset.card_sdiff, Finset.card_pair hi12]
    -- For each e ∈ J₂, bound conf_in_X'(e) by (if e ∈ J₂_sib then 1 else 0) + extConf_X(e)!
    have hJ2_conf_le : ∀ e ∈ J₂,
        (X'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤
          (if e ∈ J₂_sib then 1 else 0) +
            ((G.avail D₀ φ₀ e).card - 5) / 3 ∧
        (X'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ 4 := by
      intro e heJ2
      obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp (hX'_sub (hJ2_sub heJ2))
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have ⟨hav3, hext3⟩ := hX_av_3ext j e hto
      let sameGrp := X'.filter (fun f => f ≠ e ∧ G.Incident (u j) f)
      have hsub : X'.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆
          sameGrp ∪ X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f) := by
        intro f hf
        have ⟨hfX', hfne, hcf⟩ := Finset.mem_filter.mp hf
        by_cases hfj : G.Incident (u j) f
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfX', hfne, hfj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX'_sub hfX', hfj, hcf⟩)
      have hsame_le : sameGrp.card ≤ if e ∈ J₂_sib then 1 else 0 := by
        split_ifs with hsib
        · have hsub1 : sameGrp ⊆ (toOut (u j)).erase e := by
            intro f hf
            have ⟨hfX', hfne, hfj⟩ := Finset.mem_filter.mp hf
            obtain ⟨v', hv', hf'to⟩ := Finset.mem_biUnion.mp (hX'_sub hfX')
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hv'
            have hjeq : j' = j := by
              by_contra hne
              exact (Finset.mem_filter.mp hf'to).2.2
                ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf'to).2.1 hfj (fun h => hne (hu_inj h.symm))).symm ▸ huU j)
            subst hjeq; exact Finset.mem_erase.mpr ⟨hfne, hf'to⟩
          exact le_trans (Finset.card_le_card hsub1) (by rw [Finset.card_erase_of_mem hto, hto_eq2 j])
        · -- e ∉ J₂_sib => j = i₁ or j = i₂! Then toOut (u j) has size 2, containing e AND e₁ (or e₂), so NO other f in X'!
          have hj_12 : j = i₁ ∨ j = i₂ := by
            by_contra hnot; push Not at hnot
            apply hsib; refine Finset.mem_filter.mpr ⟨heJ2, ?_, ?_⟩
            · intro hi; exact (Finset.mem_filter.mp hto).2.2
                ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hto).2.1 hi (fun h => hnot.1 (hu_inj h.symm))).symm ▸ huU i₁)
            · intro hi; exact (Finset.mem_filter.mp hto).2.2
                ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hto).2.1 hi (fun h => hnot.2 (hu_inj h.symm))).symm ▸ huU i₂)
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_) |>.le
          intro f hf
          have ⟨hfX', hfne, hfj⟩ := Finset.mem_filter.mp hf
          have hf_to : f ∈ toOut (u j) := by
            obtain ⟨v', hv', hf'to⟩ := Finset.mem_biUnion.mp (hX'_sub hfX')
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hv'
            have hjeq : j' = j := by
              by_contra hne
              exact (Finset.mem_filter.mp hf'to).2.2
                ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf'to).2.1 hfj (fun h => hne (hu_inj h.symm))).symm ▸ huU j)
            subst hjeq; exact hf'to
          have hfne1 : f ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hfX').2).1
          have hfne2 : f ≠ e₂ := (Finset.mem_erase.mp hfX').1
          have hene1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (hJ2_sub heJ2)).2).1
          have hene2 : e ≠ e₂ := (Finset.mem_erase.mp (hJ2_sub heJ2)).1
          rcases hj_12 with rfl | rfl
          · have h3 : ({e₁, e, f} : Finset E) ⊆ toOut (u j) := by
              intro g hg; rcases Finset.mem_insert.mp hg with rfl | h'
              exact he1_to; rcases Finset.mem_insert.mp h' with rfl | h''; exact hto; rw [Finset.mem_singleton.mp h'']; exact hf_to
            have hc3 : ({e₁, e, f} : Finset E).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hene1.symm, hfne1.symm]), Finset.card_pair hfne.symm]
            have := Finset.card_le_card h3; rw [hc3, hto_eq2 j] at this; omega
          · have h3 : ({e₂, e, f} : Finset E) ⊆ toOut (u j) := by
              intro g hg; rcases Finset.mem_insert.mp hg with rfl | h'
              exact he2_to; rcases Finset.mem_insert.mp h' with rfl | h''; exact hto; rw [Finset.mem_singleton.mp h'']; exact hf_to
            have hc3 : ({e₂, e, f} : Finset E).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hene2.symm, hfne2.symm]), Finset.card_pair hfne.symm]
            have := Finset.card_le_card h3; rw [hc3, hto_eq2 j] at this; omega
      have hle1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      constructor
      · omega
      · split_ifs at hsame_le <;> omega
    -- Compute ∑_{e ∈ J₂} |(avail D₀ φ₀ e).erase c₁| > 13!
    have hJ2_ge2 : 2 ≤ J₂.card := by
      have h5 : 6 ≤ 5 * J₂.card := by
        calc 6 ≤ ∑ e ∈ J₂, (1 + (X'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) := hcov6
          _ ≤ ∑ _e ∈ J₂, 5 := Finset.sum_le_sum (fun e he => by have := (hJ2_conf_le e he).2; omega)
          _ = 5 * J₂.card := by simp [mul_comm]
      omega
    have hsum2_gt13 : 13 < ∑ e ∈ J₂, ((G.avail D₀ φ₀ e).erase c₁).card := by
      have hsum_step : ∑ e ∈ J₂, (3 * (X'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) ≤
          ∑ e ∈ J₂, (3 * (if e ∈ J₂_sib then 1 else 0) + ((G.avail D₀ φ₀ e).card - 5)) := by
        apply Finset.sum_le_sum; intro e he
        have h1 := (hJ2_conf_le e he).1
        omega
      have hsum_avail : ∀ e ∈ J₂, 4 + ((G.avail D₀ φ₀ e).card - 5) ≤ ((G.avail D₀ φ₀ e).erase c₁).card := by
        intro e he
        obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp (hX'_sub (hJ2_sub he))
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have ha5 : 5 ≤ (G.avail D₀ φ₀ e).card := by have := (hX_av_3ext j e hto).1; omega
        by_cases hm : c₁ ∈ G.avail D₀ φ₀ e
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      have hcov_split : 6 ≤ J₂.card + ∑ e ∈ J₂, (X'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card := by
        rw [Finset.sum_add_distrib] at hcov6; simp at hcov6; omega
      have hsib_sum : ∑ e ∈ J₂, (if e ∈ J₂_sib then 1 else 0) = J₂_sib.card := by
        rw [← Finset.card_filter]; congr 1; ext e; simp [J₂_sib]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsib_sum] at hsum_step
      have hsum_er : ∑ e ∈ J₂, (4 + ((G.avail D₀ φ₀ e).card - 5)) ≤ ∑ e ∈ J₂, ((G.avail D₀ φ₀ e).erase c₁).card :=
        Finset.sum_le_sum hsum_avail
      rw [Finset.sum_add_distrib] at hsum_er
      simp only [Finset.sum_const, smul_eq_mul] at hsum_er
      omega
    obtain ⟨e₃, he3J, e₄, he4J, hne34, c₂, hc2_3, hc2_4⟩ :=
      exists_shared_color_of_sum_gt
        (L := fun e => (G.avail D₀ φ₀ e).erase c₁)
        (U_col := (Finset.univ \ I : Finset (Fin 20)).erase c₁)
        (fun e he => Finset.erase_subset_erase c₁ (hX_avail_sub_compl_I e (hX'_sub (hJ2_sub he))))
        (hcomp13 ▸ hsum2_gt13)
    have hc2_ne_c1 : c₂ ≠ c₁ := (Finset.mem_erase.mp hc2_3).1
    have hc2_3' := Finset.mem_of_mem_erase hc2_3
    have hc2_4' := Finset.mem_of_mem_erase hc2_4
    have he3X' := hJ2_sub he3J
    have he4X' := hJ2_sub he4J
    have he3X := hX'_sub he3X'
    have he4X := hX'_sub he4X'
    have hnconf34 := hJ2_ind e₃ he3J e₄ he4J hne34
    -- Assign c₁ to {e₁, e₂} and c₂ to {e₃, e₄}!
    have he1D0 : e₁ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_X he1X
    have he2D0 : e₂ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_X he2X
    have hpair1 := G.extend_pair_same_color hφ₀ he1D0 he2D0 hne12 hnconf12 hc1_1 hc1_2
    let D₁ := insert e₂ (insert e₁ D₀)
    let φ₁ := Function.update (Function.update φ₀ e₁ c₁) e₂ c₁
    have he3_ne1 : e₃ ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he3X').2).1
    have he3_ne2 : e₃ ≠ e₂ := (Finset.mem_erase.mp he3X').1
    have he4_ne1 : e₄ ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he4X').2).1
    have he4_ne2 : e₄ ≠ e₂ := (Finset.mem_erase.mp he4X').1
    have he3D1 : e₃ ∉ D₁ := by simp [D₁, he3_ne1, he3_ne2, Finset.disjoint_right.mp hdisj_D0_X he3X]
    have he4D1 : e₄ ∉ D₁ := by simp [D₁, he4_ne1, he4_ne2, Finset.disjoint_right.mp hdisj_D0_X he4X]
    have hc2_3_D1 : c₂ ∈ G.avail D₁ φ₁ e₃ := by
      rw [G.mem_avail_iff]; intro f hf hcf
      rcases Finset.mem_insert.mp hf with hf2 | h1'
      · rw [hf2]; dsimp only [φ₁]; rw [hpair1.2.2.2]; exact hc2_ne_c1.symm
      · rcases Finset.mem_insert.mp h1' with hf1 | hfD0
        · rw [hf1]; dsimp only [φ₁]; rw [hpair1.2.2.1]; exact hc2_ne_c1.symm
        · dsimp only [φ₁]; rw [hpair1.2.1 f hfD0]; exact (G.mem_avail_iff D₀ φ₀ e₃ c₂).mp hc2_3' f hfD0 hcf
    have hc2_4_D1 : c₂ ∈ G.avail D₁ φ₁ e₄ := by
      rw [G.mem_avail_iff]; intro f hf hcf
      rcases Finset.mem_insert.mp hf with hf2 | h1'
      · rw [hf2]; dsimp only [φ₁]; rw [hpair1.2.2.2]; exact hc2_ne_c1.symm
      · rcases Finset.mem_insert.mp h1' with hf1 | hfD0
        · rw [hf1]; dsimp only [φ₁]; rw [hpair1.2.2.1]; exact hc2_ne_c1.symm
        · dsimp only [φ₁]; rw [hpair1.2.1 f hfD0]; exact (G.mem_avail_iff D₀ φ₀ e₄ c₂).mp hc2_4' f hfD0 hcf
    have hpair2 := G.extend_pair_same_color hpair1.1 he3D1 he4D1 hne34 hnconf34 hc2_3_D1 hc2_4_D1
    let φ₂ := Function.update (Function.update φ₁ e₃ c₂) e₄ c₂
    let P : Finset E := {e₁, e₂, e₃, e₄}
    have hD2_eq : insert e₄ (insert e₃ D₁) = D₀ ∪ P := by ext f; simp only [D₁, P, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | hD; exact Or.inr (Or.inr (Or.inr (Or.inr rfl))); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inl hD, fun h => by rcases h with hD | rfl | rfl | rfl | rfl; exact Or.inr (Or.inr (Or.inr (Or.inr hD))); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inl rfl⟩
    have hP_sub : P ⊆ X := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | h1; exact he1X
      rcases Finset.mem_insert.mp h1 with rfl | h2; exact he2X
      rcases Finset.mem_insert.mp h2 with rfl | h3; exact he3X
      rw [Finset.mem_singleton.mp h3]; exact he4X
    have hP_card : P.card = 4 := by
      dsimp only [P]
      rw [Finset.card_insert_of_notMem (by simp [hne12, he3_ne1.symm, he4_ne1.symm]),
        Finset.card_insert_of_notMem (by simp [he3_ne2.symm, he4_ne2.symm]),
        Finset.card_pair hne34]
    have hP_img : (P.image φ₂).card ≤ 2 := by
      have hsub : P.image φ₂ ⊆ {c₁, c₂} := by
        intro c hc
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
        rcases Finset.mem_insert.mp hf with hf1 | h1
        · rw [hf1]; dsimp only [φ₂]; rw [hpair2.2.1 e₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self e₁ D₀)), hpair1.2.2.1]; simp
        · rcases Finset.mem_insert.mp h1 with hf2 | h2
          · rw [hf2]; dsimp only [φ₂]; rw [hpair2.2.1 e₂ (Finset.mem_insert_self e₂ _), hpair1.2.2.2]; simp
          · rcases Finset.mem_insert.mp h2 with hf3 | h3
            · rw [hf3]; dsimp only [φ₂]; rw [hpair2.2.2.1]; simp
            · rw [Finset.mem_singleton] at h3; rw [h3]; dsimp only [φ₂]; rw [hpair2.2.2.2]; simp
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hagree2 : ∀ f ∈ D₀, φ₂ f = φ₀ f := fun f hf =>
      (hpair2.2.1 f (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hf))).trans (hpair1.2.1 f hf)
    obtain ⟨φ₃, hφ₃, hagree3, _, hcols3⟩ := k2m_extend_X_after_precolor G (P := P)
      (hD2_eq ▸ hpair2.1) hagree2 hdisj_D0_X hP_sub hP_img hX_gap
    have hsd : (X \ P).card = 4 := by rw [Finset.card_sdiff_of_subset hP_sub, hP_card, hX_eq8]
    exact hfinish_Y φ₃ hφ₃ hagree3 (by omega) (by omega)

/-! ### Part 3: Unconditional Induced `K_{2,3}` Reductions at `k = 20` (Case 1 & Case 2) -/

/-- Graph `(G - U) + z₁ z₂` obtained by deleting `U` and adding a single edge joining `z₁, z₂ ∉ U`. -/
def LooplessMultigraph.deleteVerticesAddEdge {V E : Type*}
    (G : LooplessMultigraph V E) (U : Finset V)
    (z₁ z₂ : V) (hz1 : z₁ ∉ U) (hz2 : z₂ ∉ U) (hz12 : z₁ ≠ z₂) :
    LooplessMultigraph { v : V // v ∉ U } (Option { e : E // G.OutsideSet U e }) where
  ends
    | none => (⟨z₁, hz1⟩, ⟨z₂, hz2⟩)
    | some e => (⟨(G.ends e.val).1, e.property.1⟩, ⟨(G.ends e.val).2, e.property.2⟩)
  loopless
    | none => fun h => hz12 (congrArg Subtype.val h)
    | some e => fun h => G.loopless e.val (congrArg Subtype.val h)

lemma LooplessMultigraph.deleteVerticesAddEdge_maxDegreeLe
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ)
    (z₁ z₂ : V) (hz1 : z₁ ∉ U) (hz2 : z₂ ∉ U) (hz12 : z₁ ≠ z₂)
    (e_z1 e_z2 : E)
    (hz1_inc : G.Incident z₁ e_z1) (hz1_notO : ¬ G.OutsideSet U e_z1)
    (hz2_inc : G.Incident z₂ e_z2) (hz2_notO : ¬ G.OutsideSet U e_z2) :
    (G.deleteVerticesAddEdge U z₁ z₂ hz1 hz2 hz12).MaxDegreeLe Δ := by
  intro v
  let G' := G.deleteVerticesAddEdge U z₁ z₂ hz1 hz2 hz12
  let someF := (Finset.univ.filter (fun e : Option { e : E // G.OutsideSet U e } => G'.Incident v e)).filter
    (fun e => e.isSome = true)
  let noneF := (Finset.univ.filter (fun e : Option { e : E // G.OutsideSet U e } => G'.Incident v e)).filter
    (fun e => ¬ (e.isSome = true))
  have hpart : G'.degree v = someF.card + noneF.card := by
    unfold degree
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun e : Option { e : E // G.OutsideSet U e } => G'.Incident v e)) (p := fun e => e.isSome = true)).symm
  -- Map someF injectively into (G-edges incident to v.val that are OutsideSet U)
  have hsome_le : someF.card ≤ (Finset.univ.filter (fun e : E => G.OutsideSet U e ∧ G.Incident v.val e)).card := by
    let f_val : Option { e : E // G.OutsideSet U e } → Option E := Option.map Subtype.val
    have hinj : Set.InjOn f_val someF := by
      intro a _ b _ heq
      cases a <;> cases b <;> simp [f_val] at heq ⊢
      exact Subtype.ext heq
    have hsub : someF.image f_val ⊆ (Finset.univ.filter (fun e : E => G.OutsideSet U e ∧ G.Incident v.val e)).image some := by
      intro x hx
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hx
      have ⟨hinc, hsome⟩ := Finset.mem_filter.mp ho
      cases o with
      | none => simp at hsome
      | some e =>
        have hinc' : G.Incident v.val e.val := by
          rcases (Finset.mem_filter.mp hinc).2 with h | h
          · left; exact congrArg Subtype.val h
          · right; exact congrArg Subtype.val h
        exact Finset.mem_image.mpr ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property, hinc'⟩, rfl⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  by_cases hv12 : v.val = z₁ ∨ v.val = z₂
  · have hnone_le : noneF.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      have hna := (Finset.mem_filter.mp ha).2; have hnb := (Finset.mem_filter.mp hb).2
      cases a <;> cases b <;> simp at hna hnb ⊢
    have hcard_out : (Finset.univ.filter (fun e : E => G.OutsideSet U e ∧ G.Incident v.val e)).card ≤ Δ - 1 := by
      have heq : Finset.univ.filter (fun e : E => G.OutsideSet U e ∧ G.Incident v.val e) =
          (Finset.univ.filter (fun e : E => G.OutsideSet U e)).filter (fun e => G.Incident v.val e) := by
        ext e; simp
      rw [heq]
      rcases hv12 with hv1 | hv2
      · exact G.card_N1_le U hΔ (hv1 ▸ hz1_inc) hz1_notO
      · exact G.card_N1_le U hΔ (hv2 ▸ hz2_inc) hz2_notO
    have hdeg_pos : 1 ≤ Δ := by
      rcases hv12 with hv1 | hv2
      · have h1 := hΔ z₁; have hpos : 1 ≤ G.degree z₁ := Finset.card_pos.mpr ⟨e_z1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_inc⟩⟩; omega
      · have h1 := hΔ z₂; have hpos : 1 ≤ G.degree z₂ := Finset.card_pos.mpr ⟨e_z2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_inc⟩⟩; omega
    rw [hpart]; omega
  · push Not at hv12
    have hnone0 : noneF = ∅ := by
      ext o; simp only [noneF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hinc hns
      cases o with
      | some _ => simp at hns
      | none =>
        rcases hinc with h | h
        · exact hv12.1 (congrArg Subtype.val h)
        · exact hv12.2 (congrArg Subtype.val h)
    have hle_deg : (Finset.univ.filter (fun e : E => G.OutsideSet U e ∧ G.Incident v.val e)).card ≤ G.degree v.val :=
      Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩)
    have h4 := hΔ v.val
    rw [hpart, hnone0, Finset.card_empty]
    omega

/--
**Induced `K_{2,3}` Reduction — Case 1 (`z₁ ~ z₂`, `k = 20`, `Δ ≤ 4`):**
Let `G` be a finite simple graph with `Δ(G) ≤ 4` containing an induced `K_{2,3}` with bipartition
`{a₁, a₂}` and `{u 0, u 1, u 2}` such that `a₁` has outer neighbor `z₁ ∉ U`, `a₂` has outer neighbor
`z₂ ∉ U`, `z₁ ≠ z₂`, and `G.Adj z₁ z₂`.
If `G - U` admits a strong 20-edge-coloring, then `G` admits a strong 20-edge-coloring.
-/
theorem k23_case1_reduction_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (a₁ a₂ : V) (u : Fin 3 → V) (z₁ z₂ : V)
    (ha12 : a₁ ≠ a₂) (hu_inj : Function.Injective u)
    (hau : ∀ i, a₁ ≠ u i ∧ a₂ ≠ u i)
    (h_a1u : ∀ i, G.Adj a₁ (u i)) (h_a2u : ∀ i, G.Adj a₂ (u i))
    (hno_a : ¬ G.Adj a₁ a₂) (hno_u : ∀ i j, ¬ G.Adj (u i) (u j))
    (hz1_notU : z₁ ∉ ({a₁, a₂} ∪ Finset.univ.image u : Finset V))
    (hz2_notU : z₂ ∉ ({a₁, a₂} ∪ Finset.univ.image u : Finset V))
    (hz12_ne : z₁ ≠ z₂)
    (h_a1z1 : G.Adj a₁ z₁) (h_a2z2 : G.Adj a₂ z₂) (h_z1z2 : G.Adj z₁ z₂)
    (hcol : (G.deleteVertices ({a₁, a₂} ∪ Finset.univ.image u)).HasStrongColoring 20) :
    G.HasStrongColoring 20 := by
  let U : Finset V := {a₁, a₂} ∪ Finset.univ.image u
  have ha1U : a₁ ∈ U := Finset.mem_union_left _ (by simp)
  have ha2U : a₂ ∈ U := Finset.mem_union_left _ (by simp)
  have huU : ∀ i, u i ∈ U := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  obtain ⟨φ₀, hφ₀⟩ := G.partialColoring_of_deleteVertices U (by omega : 0 < 20) hcol
  let toOut (v : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
  obtain ⟨e_z1, hez1_a1, hez1_z1, hez1_o⟩ := exists_edge_between G h_a1z1
  obtain ⟨e_z2, hez2_a2, hez2_z2, hez2_o⟩ := exists_edge_between G h_a2z2
  obtain ⟨e_z12, hez12_1, hez12_2, hez12_o⟩ := exists_edge_between G h_z1z2
  have hez1_to : e_z1 ∈ toOut a₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hez1_a1, hez1_o ▸ hz1_notU⟩
  have hez2_to : e_z2 ∈ toOut a₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hez2_a2, hez2_o ▸ hz2_notU⟩
  have hto_a1 : toOut a₁ = {e_z1} := by
    have hcard := card_edges_to_outside_le G hΔ U a₁ (Finset.univ.image u)
      (fun w hw => Finset.mem_union_right _ hw)
      (fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact h_a1u i)
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcard
    symm; exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hez1_to) (by simpa using hcard)
  have hto_a2 : toOut a₂ = {e_z2} := by
    have hcard := card_edges_to_outside_le G hΔ U a₂ (Finset.univ.image u)
      (fun w hw => Finset.mem_union_right _ hw)
      (fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact h_a2u i)
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcard
    symm; exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hez2_to) (by simpa using hcard)
  have hto_u_le2 : ∀ i, (toOut (u i)).card ≤ 2 := by
    intro i
    have hcard := card_edges_to_outside_le G hΔ U (u i) {a₁, a₂}
      (fun w hw => Finset.mem_union_left _ hw)
      (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | h2
        · exact G.adj_symm (h_a1u i)
        · rw [Finset.mem_singleton.mp h2]; exact G.adj_symm (h_a2u i))
    rw [Finset.card_pair ha12] at hcard; omega
  have hez12_D0 : e_z12 ∈ D₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hne := G.otherEnd_ne hez12_1
    rcases hez12_1 with h1 | h1
    · refine ⟨h1 ▸ hz1_notU, ?_⟩
      rcases hez12_2 with h2 | h2; exact absurd (h2.trans h1.symm) (hez12_o ▸ hne); exact h2 ▸ hz2_notU
    · refine ⟨?_, h1 ▸ hz1_notU⟩
      rcases hez12_2 with h2 | h2; exact h2 ▸ hz2_notU; exact absurd (h2.trans h1.symm) (hez12_o ▸ hne)
  let c₅ := φ₀ e_z12
  let X : Finset E := (Finset.univ.image u).biUnion toOut
  let Z : Finset E := {e_z1, e_z2}
  let Y : Finset E := Finset.univ.filter (fun e => (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U)
  have hez1_ne_z2 : e_z1 ≠ e_z2 := fun h => ha12 (by
    have h2 : G.Incident a₂ e_z1 := h ▸ hez2_a2
    have hother : G.otherEnd a₁ e_z1 = a₂ := (G.incident_otherEnd_of_ne hez1_a1 h2 ha12.symm).symm
    exact absurd (hother ▸ hez1_o ▸ hz1_notU) (fun h' => h' ha2U))
  have hX_le6 : X.card ≤ 6 := by
    calc X.card ≤ ∑ v ∈ Finset.univ.image u, (toOut v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Finset.univ.image u, 2 := by
            apply Finset.sum_le_sum; intro v hv
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hto_u_le2 i
      _ = 6 := by simp [Finset.card_image_of_injective _ hu_inj]
  have hdisj_D0_X : Disjoint D₀ X := by
    rw [Finset.disjoint_left]; intro e hD hX
    have hO := (Finset.mem_filter.mp hD).2
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rcases (Finset.mem_filter.mp hto).2.1 with h | h; exact hO.1 (h ▸ huU i); exact hO.2 (h ▸ huU i)
  have hdisj_D0_Z : Disjoint D₀ Z := by
    rw [Finset.disjoint_left]; intro e hD hZ
    have hO := (Finset.mem_filter.mp hD).2
    rcases Finset.mem_insert.mp hZ with rfl | h2
    · rcases hez1_a1 with h | h; exact hO.1 (h ▸ ha1U); exact hO.2 (h ▸ ha1U)
    · rw [Finset.mem_singleton.mp h2] at hO
      rcases hez2_a2 with h | h; exact hO.1 (h ▸ ha2U); exact hO.2 (h ▸ ha2U)
  have hdisj_X_Z : Disjoint X Z := by
    rw [Finset.disjoint_left]; intro e hX hZ
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have ⟨heu, heo⟩ := (Finset.mem_filter.mp hto).2
    rcases Finset.mem_insert.mp hZ with rfl | h2
    · exact heo ((G.incident_otherEnd_of_ne heu hez1_a1 (hau i).1).symm ▸ ha1U)
    · rw [Finset.mem_singleton.mp h2] at heu heo
      exact heo ((G.incident_otherEnd_of_ne heu hez2_a2 (hau i).2).symm ▸ ha2U)
  have hdisj_D0_Y : Disjoint D₀ Y := by
    rw [Finset.disjoint_left]; intro e hD hY; exact (Finset.mem_filter.mp hD).2.1 (Finset.mem_filter.mp hY).2.1
  have hdisj_X_Y : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro e hX hY
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have ⟨heu, heo⟩ := (Finset.mem_filter.mp hto).2
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hY).2
    rcases G.otherEnd_incident heu with h | h; exact heo (h ▸ h1); exact heo (h ▸ h2)
  have hdisj_Z_Y : Disjoint Z Y := by
    rw [Finset.disjoint_left]; intro e hZ hY
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hY).2
    rcases Finset.mem_insert.mp hZ with rfl | h2'
    · rcases hez1_z1 with h | h; exact hz1_notU (h ▸ h1); exact hz1_notU (h ▸ h2)
    · rw [Finset.mem_singleton.mp h2'] at h1 h2
      rcases hez2_z2 with h | h; exact hz2_notU (h ▸ h1); exact hz2_notU (h ▸ h2)
  have hpart_univ : D₀ ∪ X ∪ Z ∪ Y = Finset.univ := by
    ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
    · left
      have hne := G.loopless e
      have hto : e ∈ toOut (G.ends e).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ?_⟩
        rw [← G.incident_otherEnd_of_ne (Or.inl rfl) (Or.inr rfl) hne.symm]; exact h2
      rcases Finset.mem_union.mp h1 with ha | hu_m
      · right; rcases Finset.mem_insert.mp ha with h1' | h1'
        · rw [h1', hto_a1, Finset.mem_singleton] at hto; subst hto; simp [Z]
        · rw [Finset.mem_singleton.mp h1', hto_a2, Finset.mem_singleton] at hto; subst hto; simp [Z]
      · left; right; exact Finset.mem_biUnion.mpr ⟨(G.ends e).1, hu_m, hto⟩
    · left
      have hne := G.loopless e
      have hto : e ∈ toOut (G.ends e).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ?_⟩
        rw [← G.incident_otherEnd_of_ne (Or.inr rfl) (Or.inl rfl) hne]; exact h1
      rcases Finset.mem_union.mp h2 with ha | hu_m
      · right; rcases Finset.mem_insert.mp ha with h2' | h2'
        · rw [h2', hto_a1, Finset.mem_singleton] at hto; subst hto; simp [Z]
        · rw [Finset.mem_singleton.mp h2', hto_a2, Finset.mem_singleton] at hto; subst hto; simp [Z]
      · left; right; exact Finset.mem_biUnion.mpr ⟨(G.ends e).2, hu_m, hto⟩
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)))
  -- Structure of Y (at most 6 edges, 2 per u i)
  have hY_mem_form : ∀ e ∈ Y, ∃ i : Fin 3, G.Incident (u i) e ∧ (G.Incident a₁ e ∨ G.Incident a₂ e) := by
    intro e he
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
    have hne := G.loopless e
    have hadj : G.Adj (G.ends e).1 (G.ends e).2 := ⟨e, Or.inl rfl⟩
    rcases Finset.mem_union.mp h1 with h1a | h1u <;> rcases Finset.mem_union.mp h2 with h2a | h2u
    · rcases Finset.mem_insert.mp h1a with h1' | h1' <;> rcases Finset.mem_insert.mp h2a with h2' | h2'
      · exact absurd (h1'.trans h2'.symm) hne
      · rw [Finset.mem_singleton] at h2'; rw [h1', h2'] at hadj; exact absurd hadj hno_a
      · rw [Finset.mem_singleton] at h1'; rw [h1', h2'] at hadj; exact absurd (G.adj_symm hadj) hno_a
      · rw [Finset.mem_singleton] at h1' h2'; rw [h1', h2'] at hne; exact absurd rfl hne
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2u
      refine ⟨i, Or.inr hi, ?_⟩
      rcases Finset.mem_insert.mp h1a with h1' | h1'
      · exact Or.inl (Or.inl h1'.symm)
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1').symm)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1u
      refine ⟨i, Or.inl hi, ?_⟩
      rcases Finset.mem_insert.mp h2a with h2' | h2'
      · exact Or.inl (Or.inr h2'.symm)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp h2').symm)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1u
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2u
      rw [← hi, ← hj] at hadj; exact absurd hadj (hno_u i j)
  -- Colors at z₁, z₂ and C i, I
  let colAt (z : V) : Finset (Fin 20) := (D₀.filter (fun f => G.Incident z f)).image φ₀
  let C (i : Fin 3) : Finset (Fin 20) := (toOut (u i)).biUnion (fun g => colAt (G.otherEnd (u i) g))
  let I : Finset (Fin 20) := Finset.univ.filter (fun c : Fin 20 => ∀ i, c ∈ C i)
  let dU (v : V) : ℕ := (Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∈ U)).card
  have hC_le6 : ∀ i, (C i).card ≤ 6 := by
    intro i
    calc (C i).card ≤ ∑ g ∈ toOut (u i), (colAt (G.otherEnd (u i) g)).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ toOut (u i), 3 := by
            apply Finset.sum_le_sum; intro g hg
            have ⟨hgu, _⟩ := (Finset.mem_filter.mp hg).2
            have hgnotO : ¬ G.OutsideSet U g := fun hO => by
              rcases hgu with h | h; exact hO.1 (h ▸ huU i); exact hO.2 (h ▸ huU i)
            exact le_trans Finset.card_image_le (G.card_N1_le U hΔ (G.otherEnd_incident hgu) hgnotO)
      _ = (toOut (u i)).card * 3 := by simp
      _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (hto_u_le2 i)
  have hI_sub_C : ∀ i, I ⊆ C i := fun i c hc => (Finset.mem_filter.mp hc).2 i
  have hI_le6 : I.card ≤ 6 := le_trans (Finset.card_le_card (hI_sub_C 0)) (hC_le6 0)
  have hcz1_le3 : (colAt z₁).card ≤ 3 :=
    le_trans Finset.card_image_le (G.card_N1_le U hΔ hez1_z1 (fun h => by rcases hez1_a1 with h1 | h1; exact h.1 (h1 ▸ ha1U); exact h.2 (h1 ▸ ha1U)))
  have hcz2_le3 : (colAt z₂).card ≤ 3 :=
    le_trans Finset.card_image_le (G.card_N1_le U hΔ hez2_z2 (fun h => by rcases hez2_a2 with h1 | h1; exact h.1 (h1 ▸ ha2U); exact h.2 (h1 ▸ ha2U)))
  have hc5_in_z1 : c₅ ∈ colAt z₁ := Finset.mem_image.mpr ⟨e_z12, Finset.mem_filter.mpr ⟨hez12_D0, hez12_1⟩, rfl⟩
  have hc5_in_z2 : c₅ ∈ colAt z₂ := Finset.mem_image.mpr ⟨e_z12, Finset.mem_filter.mpr ⟨hez12_D0, hez12_2⟩, rfl⟩
  -- Key property: colAt z₁ ∩ colAt z₂ = {c₅}!
  have hcz12_inter : colAt z₁ ∩ colAt z₂ = {c₅} := by
    ext c; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨f₁, hf1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨f₂, hf2, hfeq⟩ := Finset.mem_image.mp h2
      have ⟨hf1D0, hf1z1⟩ := Finset.mem_filter.mp hf1
      have ⟨hf2D0, hf2z2⟩ := Finset.mem_filter.mp hf2
      have hconf : G.Conflict f₁ f₂ := ⟨z₁, z₂, hf1z1, hf2z2, Or.inr h_z1z2⟩
      have hf12 : f₁ = f₂ := by
        by_contra hne; exact hφ₀ f₁ hf1D0 f₂ hf2D0 hne hconf hfeq.symm
      subst hf12
      -- f₁ is incident to both z₁ and z₂, so by simplicity f₁ = e_z12!
      have hfeq12 : f₁ = e_z12 := simple_eq_of_incident_both G hsimp hz12_ne hf1z1 hf2z2 hez12_1 hez12_2
      exact congrArg φ₀ hfeq12
    · rintro rfl; exact ⟨hc5_in_z1, hc5_in_z2⟩
  -- Bound on D₀ conflicts of e_z1 and e_z2: ≤ 11 (since z₁ ~ z₂ and z₂ has e_z2 ∉ D₀!)
  have hez_D0_le11 : ∀ (a_r z_r z_o : V) (e_r e_o : E),
      a_r ∈ U → z_r ∉ U → z_o ∉ U → z_r ≠ z_o →
      toOut a_r = {e_r} → G.Incident a_r e_r → G.Incident z_r e_r →
      G.Incident z_o e_o → ¬ G.OutsideSet U e_o →
      G.Incident z_r e_z12 → G.Incident z_o e_z12 →
      (D₀.filter (fun f => G.Conflict e_r f)).card ≤ 11 := by
    intro a_r z_r z_o e_r e_o haU hzU hzoU hzne hto_r her_a her_z heo_z heo_notO h12_r h12_o
    let N1 (v : V) := D₀.filter (fun f => G.Incident v f)
    have hN1r_le3 : (N1 z_r).card ≤ 3 :=
      G.card_N1_le U hΔ her_z (fun h => by rcases her_a with h1 | h1; exact h.1 (h1 ▸ haU); exact h.2 (h1 ▸ haU))
    have h12_in_r : e_z12 ∈ N1 z_r := Finset.mem_filter.mpr ⟨hez12_D0, h12_r⟩
    have hcov_r : D₀.filter (fun f => G.Conflict e_r f) ⊆
        N1 z_r ∪ (N1 z_r).biUnion (fun g => (N1 (G.otherEnd z_r g)).erase g) := by
      intro f hf
      have ⟨hfD0, hcf⟩ := Finset.mem_filter.mp hf
      have hcov := G.conflict_outside_cover U (e := e_r) f hfD0 hcf
      have hN1a := G.N1_eq_empty_of_mem U haU
      have hne_az : a_r ≠ z_r := fun h => hzU (h ▸ haU)
      have hends : ((G.ends e_r).1 = a_r ∧ (G.ends e_r).2 = z_r) ∨ ((G.ends e_r).1 = z_r ∧ (G.ends e_r).2 = a_r) := by
        rcases her_a with h1 | h1 <;> rcases her_z with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_az
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact absurd (h1.trans h2.symm) hne_az
      have hraw : f ∈ N1 z_r ∪
          (Finset.univ.filter (fun g : E => G.Incident z_r g ∧ G.otherEnd z_r g ∉ U)).biUnion
            (fun g => N1 (G.otherEnd z_r g)) ∪
          (toOut a_r).biUnion (fun g => N1 (G.otherEnd a_r g)) := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2] at hcov; rw [hN1a, Finset.empty_union] at hcov
          rcases Finset.mem_union.mp hcov with hL | hR
          · rcases Finset.mem_union.mp hL with hLL | hLR
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hLL)
            exact Finset.mem_union_right _ hLR
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
        · simp only [h1, h2] at hcov; rw [hN1a, Finset.union_empty] at hcov; exact hcov
      rcases Finset.mem_union.mp hraw with hL | hR
      · rcases Finset.mem_union.mp hL with h1 | h2
        · exact Finset.mem_union_left _ h1
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp h2
          have ⟨hgz, hgo⟩ := (Finset.mem_filter.mp hg).2
          have hgO : G.OutsideSet U g := by
            have hgi := G.otherEnd_incident hgz; have hne := G.otherEnd_ne hgz
            rcases hgz with h | h
            · refine ⟨h ▸ hzU, ?_⟩; rcases hgi with h2' | h2'; exact absurd (h2'.trans h.symm) hne; exact h2' ▸ hgo
            · refine ⟨?_, h ▸ hzU⟩; rcases hgi with h2' | h2'; exact h2' ▸ hgo; exact absurd (h2'.trans h.symm) hne
          have hgN1 : g ∈ N1 z_r := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgz⟩
          by_cases hfg_eq : f = g
          · subst hfg_eq; exact Finset.mem_union_left _ hgN1
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hgN1, Finset.mem_erase.mpr ⟨hfg_eq, hfg⟩⟩)
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hR
        rw [hto_r, Finset.mem_singleton] at hg; rw [hg] at hfg
        have ho_zr : G.otherEnd a_r e_r = z_r := (G.incident_otherEnd_of_ne her_a her_z hne_az.symm).symm
        exact Finset.mem_union_left _ (ho_zr ▸ hfg)
    have hbi_le8 : ((N1 z_r).biUnion (fun g => (N1 (G.otherEnd z_r g)).erase g)).card ≤ 8 := by
      have hsplit : ∑ g ∈ N1 z_r, ((N1 (G.otherEnd z_r g)).erase g).card =
          ((N1 (G.otherEnd z_r e_z12)).erase e_z12).card +
          ∑ g ∈ (N1 z_r).erase e_z12, ((N1 (G.otherEnd z_r g)).erase g).card :=
        (Finset.add_sum_erase _ _ h12_in_r).symm
      have h12_term : ((N1 (G.otherEnd z_r e_z12)).erase e_z12).card ≤ 2 := by
        have ho_zo : G.otherEnd z_r e_z12 = z_o := (G.incident_otherEnd_of_ne h12_r h12_o hzne.symm).symm
        rw [ho_zo]
        have h12_in_o : e_z12 ∈ N1 z_o := Finset.mem_filter.mpr ⟨hez12_D0, h12_o⟩
        rw [Finset.card_erase_of_mem h12_in_o]
        have hle3 := G.card_N1_le U hΔ heo_z heo_notO
        change (N1 z_o).card ≤ 3 at hle3; omega
      have hrest_term : ∑ g ∈ (N1 z_r).erase e_z12, ((N1 (G.otherEnd z_r g)).erase g).card ≤ 6 := by
        calc _ ≤ ∑ _g ∈ (N1 z_r).erase e_z12, 3 := by
              apply Finset.sum_le_sum; intro g hg
              have hgz := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
              have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).1).2
              have hg_in : g ∈ N1 (G.otherEnd z_r g) :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, G.otherEnd_incident hgz⟩
              rw [Finset.card_erase_of_mem hg_in]
              have hle_deg : (N1 (G.otherEnd z_r g)).card ≤ G.degree (G.otherEnd z_r g) :=
                Finset.card_le_card (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
              have h4 := hΔ (G.otherEnd z_r g); omega
          _ = ((N1 z_r).erase e_z12).card * 3 := by simp
          _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (by rw [Finset.card_erase_of_mem h12_in_r]; omega)
      calc _ ≤ ∑ g ∈ N1 z_r, ((N1 (G.otherEnd z_r g)).erase g).card := Finset.card_biUnion_le
        _ ≤ 8 := by omega
    have h1 := le_trans (Finset.card_le_card hcov_r) (Finset.card_union_le _ _)
    omega
  -- Master Z+Y completion lemma: ANY coloring φ₁ on D₀ ∪ X agreeing with φ₀ on D₀ with
  -- (I ∪ {c₅} ∪ X.image φ₁).card ≤ 12 (and (X.image φ₁).card ≤ 6) extends to Z then Y!
  have hfinish_ZY : ∀ φ₁ : E → Fin 20,
      G.IsPartialStrongColoring (D₀ ∪ X) φ₁ →
      (∀ f ∈ D₀, φ₁ f = φ₀ f) →
      (X.image φ₁).card ≤ 6 →
      (I ∪ {c₅} ∪ X.image φ₁).card ≤ 12 →
      G.HasStrongColoring 20 := by
    intro φ₁ hφ₁ hagree1 hX_le6_c hICX_le12
    -- First color e_z1 and e_z2 greedily (each has ≥ 9 - 6 = 3 > 1 available colors)!
    have hz1_avail : 3 ≤ (G.avail (D₀ ∪ X) φ₁ e_z1).card := by
      have h11 := hez_D0_le11 a₁ z₁ z₂ e_z1 e_z2 ha1U hz1_notU hz2_notU hz12_ne hto_a1 hez1_a1 hez1_z1
        hez2_z2 (fun h => by rcases hez2_a2 with h1 | h1; exact h.1 (h1 ▸ ha2U); exact h.2 (h1 ▸ ha2U)) hez12_1 hez12_2
      have hsub : ((D₀ ∪ X).filter (fun f => G.Conflict e_z1 f)).image φ₁ ⊆
          (D₀.filter (fun f => G.Conflict e_z1 f)).image φ₀ ∪ X.image φ₁ := by
        intro c hc; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hf).1 with hD | hX
        · rw [hagree1 f hD]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ₀ (Finset.mem_filter.mpr ⟨hD, (Finset.mem_filter.mp hf).2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ₁ hX)
      have hle : (((D₀ ∪ X).filter (fun f => G.Conflict e_z1 f)).image φ₁).card ≤ 17 := by
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ (D₀.filter (fun f => G.Conflict e_z1 f)).card + (X.image φ₁).card := Nat.add_le_add Finset.card_image_le (le_refl _)
          _ ≤ 11 + 6 := Nat.add_le_add h11 hX_le6_c
      unfold avail; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    have hz2_avail : 3 ≤ (G.avail (D₀ ∪ X) φ₁ e_z2).card := by
      have h11 := hez_D0_le11 a₂ z₂ z₁ e_z2 e_z1 ha2U hz2_notU hz1_notU hz12_ne.symm hto_a2 hez2_a2 hez2_z2
        hez1_z1 (fun h => by rcases hez1_a1 with h1 | h1; exact h.1 (h1 ▸ ha1U); exact h.2 (h1 ▸ ha1U)) hez12_2 hez12_1
      have hsub : ((D₀ ∪ X).filter (fun f => G.Conflict e_z2 f)).image φ₁ ⊆
          (D₀.filter (fun f => G.Conflict e_z2 f)).image φ₀ ∪ X.image φ₁ := by
        intro c hc; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hf).1 with hD | hX
        · rw [hagree1 f hD]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ₀ (Finset.mem_filter.mpr ⟨hD, (Finset.mem_filter.mp hf).2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ₁ hX)
      have hle : (((D₀ ∪ X).filter (fun f => G.Conflict e_z2 f)).image φ₁).card ≤ 17 := by
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ (D₀.filter (fun f => G.Conflict e_z2 f)).card + (X.image φ₁).card := Nat.add_le_add Finset.card_image_le (le_refl _)
          _ ≤ 11 + 6 := Nat.add_le_add h11 hX_le6_c
      unfold avail; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    have hdisj_DX_Z : Disjoint (D₀ ∪ X) Z := Finset.disjoint_union_left.mpr ⟨hdisj_D0_Z, hdisj_X_Z⟩
    obtain ⟨φ₂, hφ₂, hagree2, _⟩ := G.extend_greedy_deg Z.card (D₀ ∪ X) Z φ₁ rfl hφ₁ hdisj_DX_Z (by
      intro e he
      have hdeg_lt : (Z.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ 1 := by
        have hsub : Z.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆ Z.erase e :=
          fun f hf => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).1⟩
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem he, Finset.card_pair hez1_ne_z2])
      rcases Finset.mem_insert.mp he with rfl | h2
      · omega
      · rw [Finset.mem_singleton] at h2; subst h2; omega)
    -- Now color Y via Hall SDR!
    let colZ := Z.image φ₂
    have hcolZ_le2 : colZ.card ≤ 2 := le_trans Finset.card_image_le (by rw [Finset.card_pair hez1_ne_z2])
    have hdisj_DXZ_Y : Disjoint (D₀ ∪ X ∪ Z) Y :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_D0_Y, hdisj_X_Y⟩, hdisj_Z_Y⟩
    have hY_avail_sup : ∀ e ∈ Y, ∀ i : Fin 3, G.Incident (u i) e →
        (G.Incident a₁ e → Finset.univ \ (C i ∪ colAt z₁ ∪ X.image φ₁ ∪ colZ) ⊆ G.avail (D₀ ∪ X ∪ Z) φ₂ e) ∧
        (G.Incident a₂ e → Finset.univ \ (C i ∪ colAt z₂ ∪ X.image φ₁ ∪ colZ) ⊆ G.avail (D₀ ∪ X ∪ Z) φ₂ e) := by
      intro e heY i heui
      have hgen : ∀ (a_r z_r : V) (e_r : E), a_r ∈ U → a_r ≠ u i → toOut a_r = {e_r} →
          G.Incident a_r e_r → G.Incident z_r e_r → z_r ∉ U → G.Incident a_r e →
          Finset.univ \ (C i ∪ colAt z_r ∪ X.image φ₁ ∪ colZ) ⊆ G.avail (D₀ ∪ X ∪ Z) φ₂ e := by
        intro a_r z_r e_r haU ha_ne hto_r her_a her_z hzU hea c hc
        have hcnot := (Finset.mem_sdiff.mp hc).2
        rw [G.mem_avail_iff]; intro f hf hcf
        rcases Finset.mem_union.mp hf with hDX | hZ
        · rw [hagree2 f hDX]
          rcases Finset.mem_union.mp hDX with hD0 | hX
          · rw [hagree1 f hD0]; intro hceq
            have hcov := G.conflict_outside_cover U (e := e) f hD0 hcf
            have hN1u := G.N1_eq_empty_of_mem U (huU i)
            have hN1a := G.N1_eq_empty_of_mem U haU
            have hends : ((G.ends e).1 = u i ∧ (G.ends e).2 = a_r) ∨ ((G.ends e).1 = a_r ∧ (G.ends e).2 = u i) := by
              rcases heui with h1 | h1 <;> rcases hea with h2 | h2
              · exact absurd (h1.trans h2.symm) ha_ne.symm
              · exact Or.inl ⟨h1.symm, h2.symm⟩
              · exact Or.inr ⟨h2.symm, h1.symm⟩
              · exact absurd (h1.trans h2.symm) ha_ne.symm
            have hmem : f ∈ (toOut (u i)).biUnion (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd (u i) g) f')) ∪
                (toOut a_r).biUnion (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd a_r g) f')) := by
              rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp only [h1, h2] at hcov; rw [hN1u, hN1a, Finset.empty_union, Finset.empty_union] at hcov; exact hcov
              · simp only [h1, h2] at hcov; rw [hN1u, hN1a, Finset.empty_union, Finset.empty_union] at hcov
                exact Finset.mem_union.mpr (Finset.mem_union.mp hcov).symm
            rcases Finset.mem_union.mp hmem with hL | hR
            · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hL
              exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨g, hg, hceq ▸ Finset.mem_image_of_mem φ₀ hfg⟩))))
            · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hR
              rw [hto_r, Finset.mem_singleton] at hg; rw [hg] at hfg
              have ho_zr : G.otherEnd a_r e_r = z_r := (G.incident_otherEnd_of_ne her_a her_z (fun h => hzU (h ▸ haU))).symm
              rw [ho_zr] at hfg
              exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (hceq ▸ Finset.mem_image_of_mem φ₀ hfg))))
          · exact fun hceq => hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ (hceq ▸ Finset.mem_image_of_mem φ₁ hX)))
        · exact fun hceq => hcnot (Finset.mem_union_right _ (hceq ▸ Finset.mem_image_of_mem φ₂ hZ))
      exact ⟨hgen a₁ z₁ e_z1 ha1U (hau i).1 hto_a1 hez1_a1 hez1_z1 hz1_notU,
             hgen a₂ z₂ e_z2 ha2U (hau i).2 hto_a2 hez2_a2 hez2_z2 hz2_notU⟩
    -- Each u i has ≤ 2 edges in Y, so Y.card ≤ 6
    have hY_per_u_le2 : ∀ i : Fin 3, (Y.filter (fun e => G.Incident (u i) e)).card ≤ 2 := by
      intro i
      have hsub : (Y.filter (fun e => G.Incident (u i) e)).image (fun e => G.otherEnd (u i) e) ⊆ {a₁, a₂} := by
        intro v hv; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
        have ⟨heY, heui⟩ := Finset.mem_filter.mp he
        obtain ⟨_, _, har⟩ := hY_mem_form e heY
        rcases har with ha1 | ha2
        · rw [← G.incident_otherEnd_of_ne heui ha1 (hau i).1]; simp
        · rw [← G.incident_otherEnd_of_ne heui ha2 (hau i).2]; simp
      have hinj : Set.InjOn (fun e => G.otherEnd (u i) e) (Y.filter (fun e => G.Incident (u i) e)) := by
        intro e₁ he1 e₂ he2 hEq
        have h1 := (Finset.mem_filter.mp he1).2; have h2 := (Finset.mem_filter.mp he2).2
        have ho1 := G.otherEnd_incident h1; dsimp only at hEq; have ho2 : G.Incident (G.otherEnd (u i) e₁) e₂ := by rw [hEq]; exact G.otherEnd_incident h2
        exact simple_eq_of_incident_both G hsimp (G.otherEnd_ne h1).symm h1 ho1 h2 ho2
      rw [← Finset.card_image_of_injOn hinj]
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair ha12])
    have hY_le6 : Y.card ≤ 6 := by
      have hsubY : Y ⊆ Finset.univ.biUnion (fun i : Fin 3 => Y.filter (fun e => G.Incident (u i) e)) := by
        intro e he; obtain ⟨i, hi, _⟩ := hY_mem_form e he
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hi⟩⟩
      calc Y.card ≤ _ := Finset.card_le_card hsubY
        _ ≤ ∑ i : Fin 3, (Y.filter (fun e => G.Incident (u i) e)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum (fun i _ => hY_per_u_le2 i)
        _ = 6 := by simp
    obtain ⟨φ₃, hφ₃, _⟩ := G.extend_by_sdr hφ₂ hdisj_DXZ_Y (by
      intro T hT
      by_cases hTe : T = ∅
      · subst hTe; simp
      · obtain ⟨e₀, he₀T⟩ := Finset.ne_empty_iff_nonempty.mp hTe
        obtain ⟨i₀, hi₀, ha₀⟩ := hY_mem_form e₀ (hT he₀T)
        by_cases hT3 : T.card ≤ 3
        · rcases ha₀ with h1 | h2
          · have hsub := (hY_avail_sup e₀ (hT he₀T) i₀ hi₀).1 h1
            have hle1 := Finset.card_le_card (le_trans hsub (Finset.subset_biUnion_of_mem _ he₀T))
            have hsd : (Finset.univ \ (C i₀ ∪ colAt z₁ ∪ X.image φ₁ ∪ colZ)).card =
                20 - (C i₀ ∪ colAt z₁ ∪ X.image φ₁ ∪ colZ).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hu1 := Finset.card_union_le (C i₀ ∪ colAt z₁ ∪ X.image φ₁) colZ
            have hu2 := Finset.card_union_le (C i₀ ∪ colAt z₁) (X.image φ₁)
            have hu3 := Finset.card_union_le (C i₀) (colAt z₁)
            have h6 := hC_le6 i₀; omega
          · have hsub := (hY_avail_sup e₀ (hT he₀T) i₀ hi₀).2 h2
            have hle1 := Finset.card_le_card (le_trans hsub (Finset.subset_biUnion_of_mem _ he₀T))
            have hsd : (Finset.univ \ (C i₀ ∪ colAt z₂ ∪ X.image φ₁ ∪ colZ)).card =
                20 - (C i₀ ∪ colAt z₂ ∪ X.image φ₁ ∪ colZ).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hu1 := Finset.card_union_le (C i₀ ∪ colAt z₂ ∪ X.image φ₁) colZ
            have hu2 := Finset.card_union_le (C i₀ ∪ colAt z₂) (X.image φ₁)
            have hu3 := Finset.card_union_le (C i₀) (colAt z₂)
            have h6 := hC_le6 i₀; omega
        · by_cases hT5 : T.card ≤ 5
          · -- 4 ≤ T.card ≤ 5: by pigeonhole on 3 groups, some group i has BOTH a₁-edge and a₂-edge in T!
            have hex_pair : ∃ i : Fin 3, ∃ e₁ ∈ T, ∃ e₂ ∈ T,
                G.Incident (u i) e₁ ∧ G.Incident a₁ e₁ ∧ G.Incident (u i) e₂ ∧ G.Incident a₂ e₂ := by
              have hgt3 : 3 < T.card := by omega
              have hex_i : ∃ i : Fin 3, 2 ≤ (T.filter (fun e => G.Incident (u i) e)).card := by
                by_contra hno; push Not at hno
                have hsub : T ⊆ Finset.univ.biUnion (fun i : Fin 3 => T.filter (fun e => G.Incident (u i) e)) := by
                  intro e he; obtain ⟨i, hi, _⟩ := hY_mem_form e (hT he)
                  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hi⟩⟩
                have hle : T.card ≤ 3 := by
                  calc T.card ≤ _ := Finset.card_le_card hsub
                    _ ≤ ∑ i : Fin 3, (T.filter (fun e => G.Incident (u i) e)).card := Finset.card_biUnion_le
                    _ ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum (fun i _ => by have := hno i; omega)
                    _ = 3 := by simp
                omega
              obtain ⟨i, hi2⟩ := hex_i
              obtain ⟨e₁, he1, e₂, he2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.filter (fun e => G.Incident (u i) e)).card)
              have ⟨he1T, he1u⟩ := Finset.mem_filter.mp he1
              have ⟨he2T, he2u⟩ := Finset.mem_filter.mp he2
              obtain ⟨_, _, ha1⟩ := hY_mem_form e₁ (hT he1T)
              obtain ⟨_, _, ha2⟩ := hY_mem_form e₂ (hT he2T)
              have hsame_imp_eq : ∀ a_r : V, a_r ≠ u i → G.Incident a_r e₁ → G.Incident a_r e₂ → e₁ = e₂ := by
                intro a_r hne_au h1a h2a
                exact simple_eq_of_incident_both G hsimp hne_au.symm he1u h1a he2u h2a
              rcases ha1 with h1a | h1b <;> rcases ha2 with h2a | h2b
              · exact absurd (hsame_imp_eq a₁ (hau i).1 h1a h2a) hne
              · exact ⟨i, e₁, he1T, e₂, he2T, he1u, h1a, he2u, h2b⟩
              · exact ⟨i, e₂, he2T, e₁, he1T, he2u, h2a, he1u, h1b⟩
              · exact absurd (hsame_imp_eq a₂ (hau i).2 h1b h2b) hne
            obtain ⟨i, e₁, he1T, e₂, he2T, he1u, he1a, he2u, he2a⟩ := hex_pair
            have hsub_pair : Finset.univ \ (C i ∪ {c₅} ∪ X.image φ₁ ∪ colZ) ⊆ T.biUnion (G.avail (D₀ ∪ X ∪ Z) φ₂) := by
              intro c hc
              have hcnot := (Finset.mem_sdiff.mp hc).2
              by_cases hcz1 : c ∈ colAt z₁
              · have hcz2 : c ∉ colAt z₂ := fun h2 => by
                  have : c ∈ colAt z₁ ∩ colAt z₂ := Finset.mem_inter.mpr ⟨hcz1, h2⟩
                  rw [hcz12_inter, Finset.mem_singleton] at this
                  exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [this]))))
                exact Finset.mem_biUnion.mpr ⟨e₂, he2T, (hY_avail_sup e₂ (hT he2T) i he2u).2 he2a
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                    rcases Finset.mem_union.mp h with hL | hR
                    · rcases Finset.mem_union.mp hL with hLL | hLR
                      · rcases Finset.mem_union.mp hLL with h1 | h2
                        · exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
                        · exact hcz2 h2
                      · exact hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ hLR))
                    · exact hcnot (Finset.mem_union_right _ hR)⟩)⟩
              · exact Finset.mem_biUnion.mpr ⟨e₁, he1T, (hY_avail_sup e₁ (hT he1T) i he1u).1 he1a
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                    rcases Finset.mem_union.mp h with hL | hR
                    · rcases Finset.mem_union.mp hL with hLL | hLR
                      · rcases Finset.mem_union.mp hLL with h1 | h2
                        · exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
                        · exact hcz1 h2
                      · exact hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ hLR))
                    · exact hcnot (Finset.mem_union_right _ hR)⟩)⟩
            have hle1 := Finset.card_le_card hsub_pair
            have hsd : (Finset.univ \ (C i ∪ {c₅} ∪ X.image φ₁ ∪ colZ)).card =
                20 - (C i ∪ {c₅} ∪ X.image φ₁ ∪ colZ).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hu1 := Finset.card_union_le (C i ∪ {c₅} ∪ X.image φ₁) colZ
            have hu2 := Finset.card_union_le (C i ∪ {c₅}) (X.image φ₁)
            have hu3 := Finset.card_union_le (C i) {c₅}
            have h6 := hC_le6 i; rw [Finset.card_singleton] at hu3; omega
          · -- T.card = 6: T = Y, so for EVERY i ∈ Fin 3, T contains BOTH (a₁, u i) and (a₂, u i)!
            have hT_eq_Y : T = Y := Finset.eq_of_subset_of_card_le hT (by omega)
            have hT6 : T.card = 6 := by have := Finset.card_le_card hT; omega
            have hsub_all : Finset.univ \ (I ∪ {c₅} ∪ X.image φ₁ ∪ colZ) ⊆ T.biUnion (G.avail (D₀ ∪ X ∪ Z) φ₂) := by
              intro c hc
              have hcnot := (Finset.mem_sdiff.mp hc).2
              have hcnotI : c ∉ I := fun h => hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
              have hex_i : ∃ i : Fin 3, c ∉ C i := by
                by_contra hall; push Not at hall
                exact hcnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
              obtain ⟨i, hci⟩ := hex_i
              obtain ⟨e₁, he1a, he1u, _⟩ := exists_edge_between G (h_a1u i)
              obtain ⟨e₂, he2a, he2u, _⟩ := exists_edge_between G (h_a2u i)
              have he1Y : e₁ ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rcases he1a with h1 | h1 <;> rcases he1u with h2 | h2
                · exact absurd (h1.trans h2.symm) (hau i).1
                · exact ⟨h1 ▸ ha1U, h2 ▸ huU i⟩
                · exact ⟨h2 ▸ huU i, h1 ▸ ha1U⟩
                · exact absurd (h1.trans h2.symm) (hau i).1⟩
              have he2Y : e₂ ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rcases he2a with h1 | h1 <;> rcases he2u with h2 | h2
                · exact absurd (h1.trans h2.symm) (hau i).2
                · exact ⟨h1 ▸ ha2U, h2 ▸ huU i⟩
                · exact ⟨h2 ▸ huU i, h1 ▸ ha2U⟩
                · exact absurd (h1.trans h2.symm) (hau i).2⟩
              by_cases hcz1 : c ∈ colAt z₁
              · have hcz2 : c ∉ colAt z₂ := fun h2 => by
                  have : c ∈ colAt z₁ ∩ colAt z₂ := Finset.mem_inter.mpr ⟨hcz1, h2⟩
                  rw [hcz12_inter, Finset.mem_singleton] at this
                  exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [this]))))
                exact Finset.mem_biUnion.mpr ⟨e₂, hT_eq_Y ▸ he2Y, (hY_avail_sup e₂ he2Y i he2u).2 he2a
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                    rcases Finset.mem_union.mp h with hL | hR
                    · rcases Finset.mem_union.mp hL with hLL | hLR
                      · rcases Finset.mem_union.mp hLL with h1 | h2; exact hci h1; exact hcz2 h2
                      · exact hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ hLR))
                    · exact hcnot (Finset.mem_union_right _ hR)⟩)⟩
              · exact Finset.mem_biUnion.mpr ⟨e₁, hT_eq_Y ▸ he1Y, (hY_avail_sup e₁ he1Y i he1u).1 he1a
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                    rcases Finset.mem_union.mp h with hL | hR
                    · rcases Finset.mem_union.mp hL with hLL | hLR
                      · rcases Finset.mem_union.mp hLL with h1 | h2; exact hci h1; exact hcz1 h2
                      · exact hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ hLR))
                    · exact hcnot (Finset.mem_union_right _ hR)⟩)⟩
            have hle1 := Finset.card_le_card hsub_all
            have hsd : (Finset.univ \ (I ∪ {c₅} ∪ X.image φ₁ ∪ colZ)).card =
                20 - (I ∪ {c₅} ∪ X.image φ₁ ∪ colZ).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hu1 := Finset.card_union_le (I ∪ {c₅} ∪ X.image φ₁) colZ
            omega)
    exact ⟨φ₃, G.isStrongColoring_of_partial_univ (hpart_univ ▸ hφ₃)⟩
  -- Universal gap bound for X:
  have hX_ext_bound : ∀ (i : Fin 3) (e : E), e ∈ toOut (u i) →
      5 + (X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f)).card +
        2 * (dU (G.otherEnd (u i) e) - 1) ≤ (G.avail D₀ φ₀ e).card := by
    intro i e he
    have ⟨heu, heo⟩ := (Finset.mem_filter.mp he).2
    exact k2m_boundary_avail_and_ext_conf G hΔ U u huU hu_inj hno_u hto_u_le2 φ₀ i e heu heo
  have hX_gap : ∀ e ∈ X, (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card + 4 ≤ (G.avail D₀ φ₀ e).card := by
    intro e heX
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp heX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hX_ext_bound i e hto
    have hsub : X.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆
        (toOut (u i)).erase e ∪ X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f) := by
      intro f hf
      have ⟨hfX, hfne, hcf⟩ := Finset.mem_filter.mp hf
      by_cases hfi : G.Incident (u i) f
      · obtain ⟨v', hv', hf'to⟩ := Finset.mem_biUnion.mp hfX
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
        have hji : j = i := by
          by_contra hne
          exact (Finset.mem_filter.mp hf'to).2.2
            ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf'to).2.1 hfi (fun h => hne (hu_inj h.symm))).symm ▸ huU i)
        subst hji; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfne, hf'to⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfX, hfi, hcf⟩)
    have hle1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have her : ((toOut (u i)).erase e).card ≤ 1 := by rw [Finset.card_erase_of_mem hto]; have := hto_u_le2 i; omega
    omega
  -- Split: if (I ∪ {c₅}).card + X.card ≤ 12 (covers |I| ≤ 5, OR c₅ ∈ I, OR |X| ≤ 5), greedy X finishes immediately!
  by_cases hEasy : (I ∪ {c₅}).card + X.card ≤ 12
  · obtain ⟨φ₁, hφ₁, hagree1, _, hcols1⟩ := k2m_extend_X_after_precolor G (P := ∅)
      (by simpa using hφ₀) (fun _ _ => rfl) hdisj_D0_X (Finset.empty_subset _) (by simp) hX_gap
    simp only [Finset.image_empty, Finset.card_empty, Finset.sdiff_empty, zero_add] at hcols1
    have hu := Finset.card_union_le (I ∪ {c₅}) (X.image φ₁)
    exact hfinish_ZY φ₁ hφ₁ hagree1 (by omega) (by omega)
  -- Otherwise: |I| = 6, c₅ ∉ I, and |X| = 6!
  have hI6 : I.card = 6 := by
    have hu := Finset.card_union_le I {c₅}; rw [Finset.card_singleton] at hu; omega
  have hc5_notI : c₅ ∉ I := by
    intro hm
    have heq : I ∪ {c₅} = I := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hm)
    rw [heq] at hEasy; omega
  have hX_eq6 : X.card = 6 := by
    have hu := Finset.card_union_le I {c₅}; rw [Finset.card_singleton] at hu; omega
  -- If ∃ e₀ ∈ X with c₅ ∈ avail D₀ φ₀ e₀, color e₀ with c₅ and greedily color X \ {e₀}:
  -- then (I ∪ {c₅} ∪ X.image φ₁).card ≤ 7 + 5 = 12!
  by_cases hex_c5 : ∃ e₀ ∈ X, c₅ ∈ G.avail D₀ φ₀ e₀
  · obtain ⟨e₀, he0X, hc5_av⟩ := hex_c5
    have he0D0 : e₀ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_X he0X
    have h1 := G.extend_single hφ₀ he0D0 hc5_av
    let φ₁ := Function.update φ₀ e₀ c₅
    let P : Finset E := {e₀}
    have hD1_eq : insert e₀ D₀ = D₀ ∪ P := by ext f; simp only [P, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | hD; exact Or.inr rfl; exact Or.inl hD, fun h => by rcases h with hD | rfl; exact Or.inr hD; exact Or.inl rfl⟩
    have hagree1 : ∀ f ∈ D₀, φ₁ f = φ₀ f := fun f hf => Function.update_of_ne (show f ≠ e₀ from fun h => he0D0 (h ▸ hf)) _ _
    have hP_sub : P ⊆ X := Finset.singleton_subset_iff.mpr he0X
    have hP_img : (P.image φ₁).card ≤ 1 := by simp [P]
    have hD1_eq' : G.IsPartialStrongColoring (D₀ ∪ P) φ₁ := hD1_eq ▸ h1
    obtain ⟨φ₂, hφ₂, hagree2, hagreeP, hcols2⟩ := k2m_extend_X_after_precolor G (P := P) (φ₁ := φ₁)
      hD1_eq' hagree1 hdisj_D0_X hP_sub (le_trans hP_img (by omega)) hX_gap
    have hsd : (X \ P).card = 5 := by rw [Finset.card_sdiff_of_subset hP_sub, Finset.card_singleton, hX_eq6]
    have hsub_u : I ∪ {c₅} ∪ X.image φ₂ ⊆ I ∪ {c₅} ∪ (X \ P).image φ₂ := by
      intro c hc
      rcases Finset.mem_union.mp hc with hL | hR
      · exact Finset.mem_union_left _ hL
      · obtain ⟨f, hfX, rfl⟩ := Finset.mem_image.mp hR
        by_cases hfe0 : f = e₀
        · rw [hfe0, hagreeP e₀ (Finset.mem_singleton_self e₀)]
          dsimp only [φ₁]; rw [Function.update_self]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self c₅))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂ (Finset.mem_sdiff.mpr ⟨hfX, by simp [P, hfe0]⟩))
    have hcard_u : (I ∪ {c₅} ∪ X.image φ₂).card ≤ 12 := by
      calc (I ∪ {c₅} ∪ X.image φ₂).card ≤ (I ∪ {c₅} ∪ (X \ P).image φ₂).card := Finset.card_le_card hsub_u
        _ ≤ (I ∪ {c₅}).card + ((X \ P).image φ₂).card := Finset.card_union_le _ _
        _ ≤ (I.card + 1) + (X \ P).card := Nat.add_le_add (by have := Finset.card_union_le I {c₅}; rw [Finset.card_singleton] at this; omega) Finset.card_image_le
        _ = 12 := by omega
    exact hfinish_ZY φ₂ hφ₂ hagree2 (by omega) hcard_u
  · -- c₅ ∉ avail D₀ φ₀ e for ALL e ∈ X, so avail D₀ φ₀ e ⊆ (univ \ I).erase c₅ (card = 13)!
    push Not at hex_c5
    have hto_eq2 : ∀ i : Fin 3, (toOut (u i)).card = 2 := by
      intro i
      have hle := hto_u_le2 i
      by_contra hne
      have hCi_le3 : (C i).card ≤ 3 := by
        calc (C i).card ≤ ∑ g ∈ toOut (u i), (colAt (G.otherEnd (u i) g)).card := Finset.card_biUnion_le
          _ ≤ ∑ _g ∈ toOut (u i), 3 := by
                apply Finset.sum_le_sum; intro g hg
                have ⟨hgu, _⟩ := (Finset.mem_filter.mp hg).2
                have hgnotO : ¬ G.OutsideSet U g := fun hO => by rcases hgu with h | h; exact hO.1 (h ▸ huU i); exact hO.2 (h ▸ huU i)
                exact le_trans Finset.card_image_le (G.card_N1_le U hΔ (G.otherEnd_incident hgu) hgnotO)
          _ = (toOut (u i)).card * 3 := by simp
          _ ≤ 3 := by omega
      have := Finset.card_le_card (hI_sub_C i); omega
    have hcolAt_le_4_sub_dU : ∀ w : V, w ∉ U → (colAt w).card + dU w ≤ 4 := by
      intro w _
      let N1w := D₀.filter (fun f => G.Incident w f)
      let toInU := Finset.univ.filter (fun g : E => G.Incident w g ∧ G.otherEnd w g ∈ U)
      have hdisj : Disjoint N1w toInU := by
        rw [Finset.disjoint_left]; intro g hg1 hg2
        have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp hg1).1).2
        have ⟨hgw, hgo⟩ := (Finset.mem_filter.mp hg2).2
        rcases G.otherEnd_incident hgw with h | h; exact hgO.1 (h ▸ hgo); exact hgO.2 (h ▸ hgo)
      have hsub : N1w ∪ toInU ⊆ Finset.univ.filter (fun g : E => G.Incident w g) := by
        intro g hg; rcases Finset.mem_union.mp hg with h1 | h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
      have h1 : N1w.card + dU w ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hdisj]; exact le_trans (Finset.card_le_card hsub) (hΔ w)
      have h2 : (colAt w).card ≤ N1w.card := Finset.card_image_le; omega
    have hdU1_all : ∀ (j : Fin 3), ∀ f ∈ toOut (u j), dU (G.otherEnd (u j) f) = 1 := by
      intro j f hf
      have ⟨hfu, hfo⟩ := (Finset.mem_filter.mp hf).2
      have hpos : 0 < ((toOut (u j)).erase f).card := by rw [Finset.card_erase_of_mem hf, hto_eq2 j]; omega
      obtain ⟨fs, hfs⟩ := Finset.card_pos.mp hpos
      have hfs_to := Finset.mem_of_mem_erase hfs
      have hpair : toOut (u j) = {f, fs} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro g hg; rcases Finset.mem_insert.mp hg with rfl | h2; exact hf; rw [Finset.mem_singleton.mp h2]; exact hfs_to
        · rw [Finset.card_pair (Finset.mem_erase.mp hfs).1.symm, hto_eq2 j]
      have hC_eq : C j = colAt (G.otherEnd (u j) f) ∪ colAt (G.otherEnd (u j) fs) := by
        dsimp only [C]; rw [hpair, Finset.biUnion_insert, Finset.singleton_biUnion]
      have h6 : 6 ≤ (C j).card := by have := Finset.card_le_card (hI_sub_C j); omega
      have h1 := hcolAt_le_4_sub_dU (G.otherEnd (u j) f) hfo
      have h2 := hcolAt_le_4_sub_dU (G.otherEnd (u j) fs) (Finset.mem_filter.mp hfs_to).2.2
      have h3 : 1 ≤ dU (G.otherEnd (u j) f) := by
        refine Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident hfu, ?_⟩⟩
        rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident hfu) hfu (G.otherEnd_ne hfu).symm]; exact huU j
      have h4 : 1 ≤ dU (G.otherEnd (u j) fs) := by
        refine Finset.card_pos.mpr ⟨fs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.otherEnd_incident (Finset.mem_filter.mp hfs_to).2.1, ?_⟩⟩
        rw [← G.incident_otherEnd_of_ne (G.otherEnd_incident (Finset.mem_filter.mp hfs_to).2.1)
          (Finset.mem_filter.mp hfs_to).2.1 (G.otherEnd_ne (Finset.mem_filter.mp hfs_to).2.1).symm]; exact huU j
      have hu := Finset.card_union_le (colAt (G.otherEnd (u j) f)) (colAt (G.otherEnd (u j) fs))
      rw [← hC_eq] at hu; omega
    have hX_av_3ext : ∀ (j : Fin 3) (e : E), e ∈ toOut (u j) →
        5 + 3 * (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ (G.avail D₀ φ₀ e).card ∧
        (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ 3 := by
      intro j e he
      have ⟨heu, heo⟩ := (Finset.mem_filter.mp he).2
      have hd1 := hdU1_all j e he
      have hforb := k2m_forbidden_colors_le_of_I G hΔ U u huU hto_u_le2 φ₀ j e heu heo (by change 3 ≤ I.card; omega)
      have hext_le_hit := ext_conf_le_N1hit_of_all_dU_one G hsimp U u huU hu_inj hno_u hdU1_all j e heu heo
      have hN1_le3 : (D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).card ≤ 3 := by
        have hgnotO : ¬ G.OutsideSet U e := fun hO => by rcases heu with h | h; exact hO.1 (h ▸ huU j); exact hO.2 (h ▸ huU j)
        exact G.card_N1_le U hΔ (G.otherEnd_incident heu) hgnotO
      have hhit_le3 : ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter
          (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card ≤ 3 :=
        le_trans (Finset.card_filter_le _ _) hN1_le3
      have hC6 := hC_le6 j
      have hav : (G.avail D₀ φ₀ e).card = 20 - ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card := by
        unfold avail; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      change ((D₀.filter (fun f => G.Conflict e f)).image φ₀).card + ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card * (I.card - 3) ≤ (C j).card + (4 - dU (G.otherEnd (u j) e)) * 3 at hforb
      change (X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f)).card ≤ ((D₀.filter (fun f => G.Incident (G.otherEnd (u j) e) f)).filter (fun g => ∃ f ∈ X, G.Incident (G.otherEnd (G.otherEnd (u j) e) g) f)).card at hext_le_hit
      rw [hI6, hd1] at hforb
      constructor <;> omega
    have hX_sub13 : ∀ e ∈ X, G.avail D₀ φ₀ e ⊆ (Finset.univ \ I : Finset (Fin 20)).erase c₅ := by
      intro e heX c hc
      obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp heX
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_erase.mpr ⟨fun hceq => hex_c5 e heX (hceq ▸ hc),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcI => ?_⟩⟩
      obtain ⟨g, hg_to, hcg⟩ := Finset.mem_biUnion.mp (hI_sub_C i hcI)
      obtain ⟨f, hf_flt, rfl⟩ := Finset.mem_image.mp hcg
      have ⟨hfD0, hfgw⟩ := Finset.mem_filter.mp hf_flt
      have hconf : G.Conflict e f := by
        have ⟨heu, _⟩ := (Finset.mem_filter.mp hto).2; have ⟨hgu, _⟩ := (Finset.mem_filter.mp hg_to).2
        refine ⟨u i, G.otherEnd (u i) g, heu, hfgw, Or.inr ?_⟩
        exact (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hgu).symm, g, hgu, G.otherEnd_incident hgu⟩
      exact (G.mem_avail_iff D₀ φ₀ e (φ₀ f)).mp hc f hfD0 hconf rfl
    have hcomp13 : ((Finset.univ \ I : Finset (Fin 20)).erase c₅).card = 13 := by
      have hc5_mem : c₅ ∈ (Finset.univ \ I : Finset (Fin 20)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc5_notI⟩
      rw [Finset.card_erase_of_mem hc5_mem, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI6]
    obtain ⟨J, hJ_sub, hJ_ind, hJ_max⟩ := G.exists_maximal_indep_set X
    have hcov6 : 6 ≤ ∑ e ∈ J, (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) := by
      have hW_sub : X ⊆ J.biUnion (fun e => insert e (X.filter (fun f => f ≠ e ∧ G.Conflict e f))) := by
        intro f hfX
        by_cases hfJ : f ∈ J
        · exact Finset.mem_biUnion.mpr ⟨f, hfJ, Finset.mem_insert_self _ _⟩
        · obtain ⟨e', he'J, hcf⟩ := hJ_max f hfX hfJ
          exact Finset.mem_biUnion.mpr ⟨e', he'J, Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hfX, fun h => hfJ (h ▸ he'J), G.conflict_symm hcf⟩)⟩
      calc 6 = X.card := hX_eq6.symm
        _ ≤ _ := Finset.card_le_card hW_sub
        _ ≤ ∑ e ∈ J, (insert e (X.filter (fun f => f ≠ e ∧ G.Conflict e f))).card := Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum (fun e _ => by have := Finset.card_insert_le e (X.filter (fun f => f ≠ e ∧ G.Conflict e f)); omega)
    have hJ_term : ∀ e ∈ J,
        1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ 5 ∧
        3 * (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card) ≤ (G.avail D₀ φ₀ e).card + 1 := by
      intro e heJ
      obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp (hJ_sub heJ)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have ⟨hav3, hext3⟩ := hX_av_3ext j e hto
      have hsub : X.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆
          (toOut (u j)).erase e ∪ X.filter (fun f => ¬ G.Incident (u j) f ∧ G.Conflict e f) := by
        intro f hf
        have ⟨hfX, hfne, hcf⟩ := Finset.mem_filter.mp hf
        by_cases hfj : G.Incident (u j) f
        · obtain ⟨v', hv', hf'to⟩ := Finset.mem_biUnion.mp hfX
          obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hv'
          have hjeq : j' = j := by
            by_contra hne
            exact (Finset.mem_filter.mp hf'to).2.2
              ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf'to).2.1 hfj (fun h => hne (hu_inj h.symm))).symm ▸ huU j)
          subst hjeq; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfne, hf'to⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfX, hfj, hcf⟩)
      have hle1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have her : ((toOut (u j)).erase e).card = 1 := by rw [Finset.card_erase_of_mem hto, hto_eq2 j]
      omega
    have hJ_le3 : J.card ≤ 3 := by
      have hcard_per : ∀ j : Fin 3, (J.filter (fun e => e ∈ toOut (u j))).card ≤ 1 := by
        intro j; refine Finset.card_le_one.mpr ?_
        intro a ha b hb; by_contra hne
        exact hJ_ind a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
          ⟨u j, u j, (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2.1,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2.1, Or.inl rfl⟩
      have hsubJ : J ⊆ Finset.univ.biUnion (fun j : Fin 3 => J.filter (fun e => e ∈ toOut (u j))) := by
        intro e he; obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp (hJ_sub he)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hto⟩⟩
      calc J.card ≤ _ := Finset.card_le_card hsubJ
        _ ≤ ∑ j : Fin 3, (J.filter (fun e => e ∈ toOut (u j))).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin 3, 1 := Finset.sum_le_sum (fun j _ => hcard_per j)
        _ = 3 := by simp
    have hsum_gt13 : 13 < ∑ e ∈ J, (G.avail D₀ φ₀ e).card := by
      have h1 : ∑ e ∈ J, (3 * (1 + (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card)) ≤
          ∑ e ∈ J, ((G.avail D₀ φ₀ e).card + 1) := Finset.sum_le_sum (fun e he => (hJ_term e he).2)
      rw [← Finset.mul_sum] at h1
      have h1r : ∑ e ∈ J, ((G.avail D₀ φ₀ e).card + 1) = (∑ e ∈ J, (G.avail D₀ φ₀ e).card) + J.card := by rw [Finset.sum_add_distrib]; simp
      rw [h1r] at h1
      omega
    obtain ⟨e₁, he1J, e₂, he2J, hne12, c₀, hc0_1, hc0_2⟩ :=
      exists_shared_color_of_sum_gt (fun e he => hX_sub13 e (hJ_sub he)) (hcomp13 ▸ hsum_gt13)
    have he1X := hJ_sub he1J; have he2X := hJ_sub he2J
    have he1D0 : e₁ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_X he1X
    have he2D0 : e₂ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_X he2X
    have hpair := G.extend_pair_same_color hφ₀ he1D0 he2D0 hne12 (hJ_ind e₁ he1J e₂ he2J hne12) hc0_1 hc0_2
    let φ₁ := Function.update (Function.update φ₀ e₁ c₀) e₂ c₀
    let P : Finset E := {e₁, e₂}
    have hD1_eq : insert e₂ (insert e₁ D₀) = D₀ ∪ P := by ext f; simp only [P, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | hD; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl hD, fun h => by rcases h with hD | rfl | rfl; exact Or.inr (Or.inr hD); exact Or.inr (Or.inl rfl); exact Or.inl rfl⟩
    have hP_sub : P ⊆ X := by intro f hf; rcases Finset.mem_insert.mp hf with rfl | h2; exact he1X; rw [Finset.mem_singleton.mp h2]; exact he2X
    have hP_img : (P.image φ₁).card ≤ 1 := by
      have hsub : P.image φ₁ ⊆ {c₀} := by
        intro c hc; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
        rcases Finset.mem_insert.mp hf with rfl | h2
        exact Finset.mem_singleton.mpr hpair.2.2.1; rw [Finset.mem_singleton.mp h2]; exact Finset.mem_singleton.mpr hpair.2.2.2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    obtain ⟨φ₂, hφ₂, hagree2, _, hcols2⟩ := k2m_extend_X_after_precolor G (P := P) (φ₁ := φ₁)
      (hD1_eq ▸ hpair.1) hpair.2.1 hdisj_D0_X hP_sub (le_trans hP_img (by omega)) hX_gap
    have hsd : (X \ P).card = 4 := by rw [Finset.card_sdiff_of_subset hP_sub, Finset.card_pair hne12, hX_eq6]
    have hu1 := Finset.card_union_le (I ∪ {c₅}) (X.image φ₂)
    have hu2 := Finset.card_union_le I {c₅}; rw [Finset.card_singleton] at hu2
    exact hfinish_ZY φ₂ hφ₂ hagree2 (by omega) (by omega)

/--
**Induced `K_{2,3}` Reduction — Case 2 (`z₁ ≁ z₂`, `k = 20`, `Δ ≤ 4`):**
Let `G` be a finite simple graph with `Δ(G) ≤ 4` containing an induced `K_{2,3}` with bipartition
`{a₁, a₂}` and `{u 0, u 1, u 2}` such that `a₁` has outer neighbor `z₁ ∉ U`, `a₂` has outer neighbor
`z₂ ∉ U`, `z₁ ≠ z₂`, and `¬ G.Adj z₁ z₂`.
If `(G - U) + z₁ z₂` admits a strong 20-edge-coloring, then `G` admits a strong 20-edge-coloring.
-/
theorem k23_case2_reduction_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (a₁ a₂ : V) (u : Fin 3 → V) (z₁ z₂ : V)
    (ha12 : a₁ ≠ a₂) (hu_inj : Function.Injective u)
    (hau : ∀ i, a₁ ≠ u i ∧ a₂ ≠ u i)
    (h_a1u : ∀ i, G.Adj a₁ (u i)) (h_a2u : ∀ i, G.Adj a₂ (u i))
    (hno_a : ¬ G.Adj a₁ a₂) (hno_u : ∀ i j, ¬ G.Adj (u i) (u j))
    (hz1_notU : z₁ ∉ ({a₁, a₂} ∪ Finset.univ.image u : Finset V))
    (hz2_notU : z₂ ∉ ({a₁, a₂} ∪ Finset.univ.image u : Finset V))
    (hz12_ne : z₁ ≠ z₂)
    (h_a1z1 : G.Adj a₁ z₁) (h_a2z2 : G.Adj a₂ z₂) (hno_z1z2 : ¬ G.Adj z₁ z₂)
    (hcol : (G.deleteVerticesAddEdge ({a₁, a₂} ∪ Finset.univ.image u) z₁ z₂ hz1_notU hz2_notU hz12_ne).HasStrongColoring 20) :
    G.HasStrongColoring 20 := by
  let U : Finset V := {a₁, a₂} ∪ Finset.univ.image u
  have ha1U : a₁ ∈ U := Finset.mem_union_left _ (by simp)
  have ha2U : a₂ ∈ U := Finset.mem_union_left _ (by simp)
  have huU : ∀ i, u i ∈ U := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  let G' := G.deleteVerticesAddEdge U z₁ z₂ hz1_notU hz2_notU hz12_ne
  obtain ⟨φ', hφ'⟩ := hcol
  let α := φ' none
  let φ₀ : E → Fin 20 := fun e => if h : G.OutsideSet U e then φ' (some ⟨e, h⟩) else α
  have hφ₀ : G.IsPartialStrongColoring D₀ φ₀ := by
    intro e₁ he1 e₂ he2 hne hconf
    have h1 := (Finset.mem_filter.mp he1).2; have h2 := (Finset.mem_filter.mp he2).2
    simp only [φ₀, h1, h2, ↓reduceDIte]
    have hconf' : G'.Conflict (some ⟨e₁, h1⟩) (some ⟨e₂, h2⟩) := by
      obtain ⟨p, q, hp, hq, hpq⟩ := hconf
      have hpU : p ∉ U := by rcases hp with rfl | rfl; exact h1.1; exact h1.2
      have hqU : q ∉ U := by rcases hq with rfl | rfl; exact h2.1; exact h2.2
      refine ⟨⟨p, hpU⟩, ⟨q, hqU⟩, ?_, ?_, ?_⟩
      · rcases hp with h | h <;> [left; right] <;> exact Subtype.ext h
      · rcases hq with h | h <;> [left; right] <;> exact Subtype.ext h
      · rcases hpq with rfl | ⟨h, hh | hh⟩
        · exact Or.inl rfl
        · right
          have hhU : G.OutsideSet U h := by rw [OutsideSet, hh]; exact ⟨hpU, hqU⟩
          refine ⟨some ⟨h, hhU⟩, Or.inl (Prod.ext (Subtype.ext (by simp [G', deleteVerticesAddEdge, hh]))
            (Subtype.ext (by simp [G', deleteVerticesAddEdge, hh])))⟩
        · right
          have hhU : G.OutsideSet U h := by rw [OutsideSet, hh]; exact ⟨hqU, hpU⟩
          refine ⟨some ⟨h, hhU⟩, Or.inr (Prod.ext (Subtype.ext (by simp [G', deleteVerticesAddEdge, hh]))
            (Subtype.ext (by simp [G', deleteVerticesAddEdge, hh])))⟩
    exact hφ' (some ⟨e₁, h1⟩) (some ⟨e₂, h2⟩) (fun h => hne (congrArg Subtype.val (Option.some.inj h))) hconf'
  let toOut (v : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
  obtain ⟨e_z1, hez1_a1, hez1_z1, hez1_o⟩ := exists_edge_between G h_a1z1
  obtain ⟨e_z2, hez2_a2, hez2_z2, hez2_o⟩ := exists_edge_between G h_a2z2
  have hez1_to : e_z1 ∈ toOut a₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hez1_a1, hez1_o ▸ hz1_notU⟩
  have hez2_to : e_z2 ∈ toOut a₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hez2_a2, hez2_o ▸ hz2_notU⟩
  have hto_a1 : toOut a₁ = {e_z1} := by
    have hcard := card_edges_to_outside_le G hΔ U a₁ (Finset.univ.image u)
      (fun w hw => Finset.mem_union_right _ hw)
      (fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact h_a1u i)
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcard
    symm; exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hez1_to) (by simpa using hcard)
  have hto_a2 : toOut a₂ = {e_z2} := by
    have hcard := card_edges_to_outside_le G hΔ U a₂ (Finset.univ.image u)
      (fun w hw => Finset.mem_union_right _ hw)
      (fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact h_a2u i)
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcard
    symm; exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hez2_to) (by simpa using hcard)
  have hto_u_le2 : ∀ i, (toOut (u i)).card ≤ 2 := by
    intro i
    have hcard := card_edges_to_outside_le G hΔ U (u i) {a₁, a₂}
      (fun w hw => Finset.mem_union_left _ hw)
      (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | h2
        · exact G.adj_symm (h_a1u i)
        · rw [Finset.mem_singleton.mp h2]; exact G.adj_symm (h_a2u i))
    rw [Finset.card_pair ha12] at hcard; omega
  let X : Finset E := (Finset.univ.image u).biUnion toOut
  let Z : Finset E := {e_z1, e_z2}
  let Y : Finset E := Finset.univ.filter (fun e => (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U)
  have hez1_ne_z2 : e_z1 ≠ e_z2 := fun h => ha12 (by
    have h2 : G.Incident a₂ e_z1 := h ▸ hez2_a2
    have hother : G.otherEnd a₁ e_z1 = a₂ := (G.incident_otherEnd_of_ne hez1_a1 h2 ha12.symm).symm
    exact absurd (hother ▸ hez1_o ▸ hz1_notU) (fun h' => h' ha2U))
  -- e_z1 and e_z2 do NOT conflict in G, AND α ∈ avail D₀ φ₀ e_z1 ∩ avail D₀ φ₀ e_z2!
  have hnconf_z12 : ¬ G.Conflict e_z1 e_z2 := by
    rintro ⟨p, q, hp, hq, hpq⟩
    have hp_c : p = a₁ ∨ p = z₁ := by
      by_cases h : p = a₁; exact Or.inl h; exact Or.inr (hez1_o ▸ G.incident_otherEnd_of_ne hez1_a1 hp h)
    have hq_c : q = a₂ ∨ q = z₂ := by
      by_cases h : q = a₂; exact Or.inl h; exact Or.inr (hez2_o ▸ G.incident_otherEnd_of_ne hez2_a2 hq h)
    rcases hp_c with hp_eq | hp_eq <;> rcases hq_c with hq_eq | hq_eq <;> rw [hp_eq, hq_eq] at hpq
    · rcases hpq with h | h; exact ha12 h; exact hno_a h
    · rcases hpq with h | h
      · exact hz2_notU (h ▸ ha1U)
      · obtain ⟨g, hga, _, hgo⟩ := exists_edge_between G h
        have hg_to : g ∈ toOut a₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga, hgo ▸ hz2_notU⟩
        rw [hto_a1, Finset.mem_singleton] at hg_to; rw [hg_to] at hgo
        exact hz12_ne (hez1_o.symm.trans hgo)
    · rcases hpq with h | h
      · exact hz1_notU (h.symm ▸ ha2U)
      · obtain ⟨g, hga, _, hgo⟩ := exists_edge_between G (G.adj_symm h)
        have hg_to : g ∈ toOut a₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga, hgo ▸ hz1_notU⟩
        rw [hto_a2, Finset.mem_singleton] at hg_to; rw [hg_to] at hgo
        exact hz12_ne (hgo.symm.trans hez2_o)
    · rcases hpq with h | h; exact hz12_ne h; exact hno_z1z2 h
  have hα_avail : ∀ (a_r z_r : V) (e_r : E) (hz_notU : z_r ∉ U),
      a_r ∈ U → toOut a_r = {e_r} → G.Incident a_r e_r → G.Incident z_r e_r →
      G'.Incident ⟨z_r, hz_notU⟩ none → α ∈ G.avail D₀ φ₀ e_r := by
    intro a_r z_r e_r hzU haU hto_r her_a her_z hnone_inc
    rw [G.mem_avail_iff]; intro f hfD0 hcf
    have hfO := (Finset.mem_filter.mp hfD0).2
    have hcov := G.conflict_outside_cover U (e := e_r) f hfD0 hcf
    have hN1a := G.N1_eq_empty_of_mem U haU
    have hne_az : a_r ≠ z_r := fun h => hzU (h ▸ haU)
    have hends : ((G.ends e_r).1 = a_r ∧ (G.ends e_r).2 = z_r) ∨ ((G.ends e_r).1 = z_r ∧ (G.ends e_r).2 = a_r) := by
      rcases her_a with h1 | h1 <;> rcases her_z with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_az
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
      · exact absurd (h1.trans h2.symm) hne_az
    -- Therefore f is either incident to z_r, or incident to a neighbor of z_r outside U!
    have hf_near : G.Incident z_r f ∨ ∃ g : E, G.OutsideSet U g ∧ G.Incident z_r g ∧ G.Incident (G.otherEnd z_r g) f := by
      have hraw : f ∈ D₀.filter (fun f' => G.Incident z_r f') ∪
          (Finset.univ.filter (fun g : E => G.Incident z_r g ∧ G.otherEnd z_r g ∉ U)).biUnion
            (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd z_r g) f')) ∪
          (toOut a_r).biUnion (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd a_r g) f')) := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2] at hcov; rw [hN1a, Finset.empty_union] at hcov
          rcases Finset.mem_union.mp hcov with hL | hR
          · rcases Finset.mem_union.mp hL with hLL | hLR
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hLL)
            exact Finset.mem_union_right _ hLR
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
        · simp only [h1, h2] at hcov; rw [hN1a, Finset.union_empty] at hcov; exact hcov
      rcases Finset.mem_union.mp hraw with hL | hR
      · rcases Finset.mem_union.mp hL with h1 | h2
        · exact Or.inl (Finset.mem_filter.mp h1).2
        · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp h2
          have ⟨hgz, hgo⟩ := (Finset.mem_filter.mp hg).2
          have hgO : G.OutsideSet U g := by
            have hgi := G.otherEnd_incident hgz; have hne := G.otherEnd_ne hgz
            rcases hgz with h | h
            · refine ⟨h ▸ hzU, ?_⟩; rcases hgi with h2' | h2'; exact absurd (h2'.trans h.symm) hne; exact h2' ▸ hgo
            · refine ⟨?_, h ▸ hzU⟩; rcases hgi with h2' | h2'; exact h2' ▸ hgo; exact absurd (h2'.trans h.symm) hne
          exact Or.inr ⟨g, hgO, hgz, (Finset.mem_filter.mp hfg).2⟩
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hR
        rw [hto_r, Finset.mem_singleton] at hg; rw [hg] at hfg
        have ho_zr : G.otherEnd a_r e_r = z_r := (G.incident_otherEnd_of_ne her_a her_z hne_az.symm).symm
        exact Or.inl (ho_zr ▸ (Finset.mem_filter.mp hfg).2)
    have hconf' : G'.Conflict (some ⟨f, hfO⟩) none := by
      rcases hf_near with hf_inc | ⟨g, hgO, hgz, hf_o⟩
      · refine ⟨⟨z_r, hzU⟩, ⟨z_r, hzU⟩, ?_, hnone_inc, Or.inl rfl⟩
        rcases hf_inc with h | h <;> [left; right] <;> exact Subtype.ext h
      · have hgo_notU : G.otherEnd z_r g ∉ U := by
          rcases G.otherEnd_incident hgz with h | h; exact h ▸ hgO.1; exact h ▸ hgO.2
        refine ⟨⟨G.otherEnd z_r g, hgo_notU⟩, ⟨z_r, hzU⟩, ?_, hnone_inc, Or.inr ?_⟩
        · rcases hf_o with h | h <;> [left; right] <;> exact Subtype.ext h
        · refine ⟨some ⟨g, hgO⟩, ?_⟩
          have hgi := G.otherEnd_incident hgz; have hne := G.otherEnd_ne hgz
          rcases hgz with h1 | h1
          · have h2 : (G.ends g).2 = G.otherEnd z_r g := by rcases hgi with h | h; exact absurd (h.trans h1.symm) hne; exact h.symm
            exact Or.inr (Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2))
          · have h2 : (G.ends g).1 = G.otherEnd z_r g := by rcases hgi with h | h; exact h.symm; exact absurd (h.trans h1.symm) hne
            exact Or.inl (Prod.ext (Subtype.ext h2) (Subtype.ext h1.symm))
    simp only [φ₀, hfO, ↓reduceDIte]
    exact hφ' (some ⟨f, hfO⟩) none (by simp) hconf'
  have hα1 : α ∈ G.avail D₀ φ₀ e_z1 := hα_avail a₁ z₁ e_z1 hz1_notU ha1U hto_a1 hez1_a1 hez1_z1 (Or.inl rfl)
  have hα2 : α ∈ G.avail D₀ φ₀ e_z2 := hα_avail a₂ z₂ e_z2 hz2_notU ha2U hto_a2 hez2_a2 hez2_z2 (Or.inr rfl)
  -- Color e_z1 and e_z2 BOTH with α!
  have hdisj_D0_Z : Disjoint D₀ Z := by
    rw [Finset.disjoint_left]; intro e hD hZ
    have hO := (Finset.mem_filter.mp hD).2
    rcases Finset.mem_insert.mp hZ with rfl | h2
    · rcases hez1_a1 with h | h; exact hO.1 (h ▸ ha1U); exact hO.2 (h ▸ ha1U)
    · rw [Finset.mem_singleton.mp h2] at hO; rcases hez2_a2 with h | h; exact hO.1 (h ▸ ha2U); exact hO.2 (h ▸ ha2U)
  have hez1_notD0 : e_z1 ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_Z (by simp [Z])
  have hez2_notD0 : e_z2 ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_Z (by simp [Z])
  have hpairZ := G.extend_pair_same_color hφ₀ hez1_notD0 hez2_notD0 hez1_ne_z2 hnconf_z12 hα1 hα2
  let φ₁ := Function.update (Function.update φ₀ e_z1 α) e_z2 α
  have hDZ_eq : insert e_z2 (insert e_z1 D₀) = D₀ ∪ Z := by ext f; simp only [Z, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | hD; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl hD, fun h => by rcases h with hD | rfl | rfl; exact Or.inr (Or.inr hD); exact Or.inr (Or.inl rfl); exact Or.inl rfl⟩
  have hφ₁ : G.IsPartialStrongColoring (D₀ ∪ Z) φ₁ := hDZ_eq ▸ hpairZ.1
  -- Disjointness & partition
  have hdisj_D0_X : Disjoint D₀ X := by
    rw [Finset.disjoint_left]; intro e hD hX
    have hO := (Finset.mem_filter.mp hD).2
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp hX; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rcases (Finset.mem_filter.mp hto).2.1 with h | h; exact hO.1 (h ▸ huU i); exact hO.2 (h ▸ huU i)
  have hdisj_X_Z : Disjoint X Z := by
    rw [Finset.disjoint_left]; intro e hX hZ
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp hX; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have ⟨heu, heo⟩ := (Finset.mem_filter.mp hto).2
    rcases Finset.mem_insert.mp hZ with rfl | h2
    · exact heo ((G.incident_otherEnd_of_ne heu hez1_a1 (hau i).1).symm ▸ ha1U)
    · rw [Finset.mem_singleton.mp h2] at heu heo; exact heo ((G.incident_otherEnd_of_ne heu hez2_a2 (hau i).2).symm ▸ ha2U)
  have hdisj_DZ_X : Disjoint (D₀ ∪ Z) X := Finset.disjoint_union_left.mpr ⟨hdisj_D0_X, hdisj_X_Z.symm⟩
  -- Greedily color X (each e ∈ X loses at most 1 color α from Z, leaving ≥ conf_in_X(e) + 3 > conf_in_X(e))!
  obtain ⟨φ₂, hφ₂, hagree2, _⟩ := G.extend_greedy_deg X.card (D₀ ∪ Z) X φ₁ rfl hφ₁ hdisj_DZ_X (by
    intro e heX
    obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp heX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have ⟨heu, heo⟩ := (Finset.mem_filter.mp hto).2
    have hbound := k2m_boundary_avail_and_ext_conf G hΔ U u huU hu_inj hno_u hto_u_le2 φ₀ i e heu heo
    have hsub_conf : X.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆
        (toOut (u i)).erase e ∪ X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f) := by
      intro f hf
      have ⟨hfX, hfne, hcf⟩ := Finset.mem_filter.mp hf
      by_cases hfi : G.Incident (u i) f
      · obtain ⟨v', hv', hf'to⟩ := Finset.mem_biUnion.mp hfX; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
        have hji : j = i := by
          by_contra hne
          exact (Finset.mem_filter.mp hf'to).2.2
            ((G.incident_otherEnd_of_ne (Finset.mem_filter.mp hf'to).2.1 hfi (fun h => hne (hu_inj h.symm))).symm ▸ huU i)
        subst hji; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfne, hf'to⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfX, hfi, hcf⟩)
    have hdeg_le : (X.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤
        1 + (X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f)).card := by
      have h1 := le_trans (Finset.card_le_card hsub_conf) (Finset.card_union_le _ _)
      have h2 : ((toOut (u i)).erase e).card ≤ 1 := by rw [Finset.card_erase_of_mem hto]; have := hto_u_le2 i; omega
      omega
    have hav_sub : (G.avail D₀ φ₀ e).erase α ⊆ G.avail (D₀ ∪ Z) φ₁ e := by
      intro c hc
      have ⟨hcne, hcav⟩ := Finset.mem_erase.mp hc
      rw [G.mem_avail_iff]; intro f hf hcf
      rcases Finset.mem_union.mp hf with hD | hZ
      · dsimp only [φ₁]; rw [hpairZ.2.1 f hD]; exact (G.mem_avail_iff D₀ φ₀ e c).mp hcav f hD hcf
      · rcases Finset.mem_insert.mp hZ with rfl | h2
        · dsimp only [φ₁]; rw [hpairZ.2.2.1]; exact hcne.symm
        · rw [Finset.mem_singleton] at h2; rw [h2]; dsimp only [φ₁]; rw [hpairZ.2.2.2]; exact hcne.symm
    have hcard_er : (G.avail D₀ φ₀ e).card - 1 ≤ (G.avail (D₀ ∪ Z) φ₁ e).card := by
      have h1 : (G.avail D₀ φ₀ e).card - 1 ≤ ((G.avail D₀ φ₀ e).erase α).card := by
        by_cases hm : α ∈ G.avail D₀ φ₀ e
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      exact le_trans h1 (Finset.card_le_card hav_sub)
    change 5 + (X.filter (fun f => ¬ G.Incident (u i) f ∧ G.Conflict e f)).card + 2 * ((Finset.univ.filter (fun g : E => G.Incident (G.otherEnd (u i) e) g ∧ G.otherEnd (G.otherEnd (u i) e) g ∈ U)).card - 1) ≤ (G.avail D₀ φ₀ e).card at hbound; omega)
  -- Finally, color Y via Hall SDR! Since colAt z₁ ∩ colAt z₂ = ∅ (from none = (z₁, z₂) in G'!),
  -- every y ∈ Y has |avail| ≥ 4, and every vertical pair (a₁ u i, a₂ u i) has |L₁ ∪ L₂| ≥ 20 - (6 + 1 + 6) = 7 ≥ 6!
  let colAt (z : V) : Finset (Fin 20) := (D₀.filter (fun f => G.Incident z f)).image φ₀
  let C (i : Fin 3) : Finset (Fin 20) := (toOut (u i)).biUnion (fun g => colAt (G.otherEnd (u i) g))
  have hcz12_disj : Disjoint (colAt z₁) (colAt z₂) := by
    rw [Finset.disjoint_left]; intro c hc1 hc2
    obtain ⟨f₁, hf1, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨f₂, hf2, hfeq⟩ := Finset.mem_image.mp hc2
    have ⟨hf1D0, hf1z1⟩ := Finset.mem_filter.mp hf1; have ⟨hf2D0, hf2z2⟩ := Finset.mem_filter.mp hf2
    have h1O := (Finset.mem_filter.mp hf1D0).2; have h2O := (Finset.mem_filter.mp hf2D0).2
    have hne : f₁ ≠ f₂ := fun heq => hno_z1z2 (by
      subst heq; refine ⟨f₁, ?_⟩
      rcases hf1z1 with h1 | h1 <;> rcases hf2z2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hz12_ne
      · exact Or.inl (Prod.ext h1.symm h2.symm)
      · exact Or.inr (Prod.ext h2.symm h1.symm)
      · exact absurd (h1.trans h2.symm) hz12_ne)
    have hconf' : G'.Conflict (some ⟨f₁, h1O⟩) (some ⟨f₂, h2O⟩) := by
      refine ⟨⟨z₁, hz1_notU⟩, ⟨z₂, hz2_notU⟩, ?_, ?_, Or.inr ⟨none, Or.inl rfl⟩⟩
      · rcases hf1z1 with h | h <;> [left; right] <;> exact Subtype.ext h
      · rcases hf2z2 with h | h <;> [left; right] <;> exact Subtype.ext h
    have h1' : φ₀ f₁ = φ' (some ⟨f₁, h1O⟩) := by simp [φ₀, h1O]
    have h2' : φ₀ f₂ = φ' (some ⟨f₂, h2O⟩) := by simp [φ₀, h2O]
    exact hφ' (some ⟨f₁, h1O⟩) (some ⟨f₂, h2O⟩) (fun h => hne (congrArg Subtype.val (Option.some.inj h)))
      hconf' (h1'.symm.trans (hfeq.symm.trans h2'))
  have hC_le6 : ∀ i, (C i).card ≤ 6 := by
    intro i
    calc (C i).card ≤ ∑ g ∈ toOut (u i), (colAt (G.otherEnd (u i) g)).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ toOut (u i), 3 := by
            apply Finset.sum_le_sum; intro g hg
            have ⟨hgu, _⟩ := (Finset.mem_filter.mp hg).2
            have hgnotO : ¬ G.OutsideSet U g := fun hO => by rcases hgu with h | h; exact hO.1 (h ▸ huU i); exact hO.2 (h ▸ huU i)
            exact le_trans Finset.card_image_le (G.card_N1_le U hΔ (G.otherEnd_incident hgu) hgnotO)
      _ = (toOut (u i)).card * 3 := by simp
      _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (hto_u_le2 i)
  have hcz1_le3 : (colAt z₁).card ≤ 3 :=
    le_trans Finset.card_image_le (G.card_N1_le U hΔ hez1_z1 (fun h => by rcases hez1_a1 with h1 | h1; exact h.1 (h1 ▸ ha1U); exact h.2 (h1 ▸ ha1U)))
  have hcz2_le3 : (colAt z₂).card ≤ 3 :=
    le_trans Finset.card_image_le (G.card_N1_le U hΔ hez2_z2 (fun h => by rcases hez2_a2 with h1 | h1; exact h.1 (h1 ▸ ha2U); exact h.2 (h1 ▸ ha2U)))
  have hX_le6 : (X.image φ₂).card ≤ 6 := by
    calc (X.image φ₂).card ≤ X.card := Finset.card_image_le
      _ ≤ ∑ v ∈ Finset.univ.image u, (toOut v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Finset.univ.image u, 2 := by
            apply Finset.sum_le_sum; intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hto_u_le2 i
      _ = 6 := by simp [Finset.card_image_of_injective _ hu_inj]
  have hY_mem_form : ∀ e ∈ Y, ∃ i : Fin 3, G.Incident (u i) e ∧ (G.Incident a₁ e ∨ G.Incident a₂ e) := by
    intro e he
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2; have hne := G.loopless e
    have hadj : G.Adj (G.ends e).1 (G.ends e).2 := ⟨e, Or.inl rfl⟩
    rcases Finset.mem_union.mp h1 with h1a | h1u <;> rcases Finset.mem_union.mp h2 with h2a | h2u
    · rcases Finset.mem_insert.mp h1a with h1' | h1' <;> rcases Finset.mem_insert.mp h2a with h2' | h2'
      · exact absurd (h1'.trans h2'.symm) hne
      · rw [Finset.mem_singleton] at h2'; rw [h1', h2'] at hadj; exact absurd hadj hno_a
      · rw [Finset.mem_singleton] at h1'; rw [h1', h2'] at hadj; exact absurd (G.adj_symm hadj) hno_a
      · rw [Finset.mem_singleton] at h1' h2'; rw [h1', h2'] at hne; exact absurd rfl hne
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2u; refine ⟨i, Or.inr hi, ?_⟩
      rcases Finset.mem_insert.mp h1a with h1' | h1'
      · exact Or.inl (Or.inl h1'.symm)
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1').symm)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1u; refine ⟨i, Or.inl hi, ?_⟩
      rcases Finset.mem_insert.mp h2a with h2' | h2'
      · exact Or.inl (Or.inr h2'.symm)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp h2').symm)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1u; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2u
      rw [← hi, ← hj] at hadj; exact absurd hadj (hno_u i j)
  have hY_avail_sup : ∀ e ∈ Y, ∀ i : Fin 3, G.Incident (u i) e →
      (G.Incident a₁ e → Finset.univ \ (C i ∪ colAt z₁ ∪ {α} ∪ X.image φ₂) ⊆ G.avail (D₀ ∪ Z ∪ X) φ₂ e) ∧
      (G.Incident a₂ e → Finset.univ \ (C i ∪ colAt z₂ ∪ {α} ∪ X.image φ₂) ⊆ G.avail (D₀ ∪ Z ∪ X) φ₂ e) := by
    intro e heY i heui
    have hgen : ∀ (a_r z_r : V) (e_r : E), a_r ∈ U → a_r ≠ u i → toOut a_r = {e_r} →
        G.Incident a_r e_r → G.Incident z_r e_r → z_r ∉ U → G.Incident a_r e →
        Finset.univ \ (C i ∪ colAt z_r ∪ {α} ∪ X.image φ₂) ⊆ G.avail (D₀ ∪ Z ∪ X) φ₂ e := by
      intro a_r z_r e_r haU ha_ne hto_r her_a her_z hzU hea c hc
      have hcnot := (Finset.mem_sdiff.mp hc).2
      rw [G.mem_avail_iff]; intro f hf hcf
      rcases Finset.mem_union.mp hf with hDZ | hX
      · rw [hagree2 f hDZ]
        rcases Finset.mem_union.mp hDZ with hD0 | hZ
        · dsimp only [φ₁]; rw [hpairZ.2.1 f hD0]; intro hceq
          have hcov := G.conflict_outside_cover U (e := e) f hD0 hcf
          have hN1u := G.N1_eq_empty_of_mem U (huU i); have hN1a := G.N1_eq_empty_of_mem U haU
          have hends : ((G.ends e).1 = u i ∧ (G.ends e).2 = a_r) ∨ ((G.ends e).1 = a_r ∧ (G.ends e).2 = u i) := by
            rcases heui with h1 | h1 <;> rcases hea with h2 | h2
            · exact absurd (h1.trans h2.symm) ha_ne.symm
            · exact Or.inl ⟨h1.symm, h2.symm⟩
            · exact Or.inr ⟨h2.symm, h1.symm⟩
            · exact absurd (h1.trans h2.symm) ha_ne.symm
          have hmem : f ∈ (toOut (u i)).biUnion (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd (u i) g) f')) ∪
              (toOut a_r).biUnion (fun g => D₀.filter (fun f' => G.Incident (G.otherEnd a_r g) f')) := by
            rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [h1, h2] at hcov; rw [hN1u, hN1a, Finset.empty_union, Finset.empty_union] at hcov; exact hcov
            · simp only [h1, h2] at hcov; rw [hN1u, hN1a, Finset.empty_union, Finset.empty_union] at hcov
              exact Finset.mem_union.mpr (Finset.mem_union.mp hcov).symm
          rcases Finset.mem_union.mp hmem with hL | hR
          · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hL
            exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨g, hg, hceq ▸ Finset.mem_image_of_mem φ₀ hfg⟩))))
          · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hR
            rw [hto_r, Finset.mem_singleton] at hg; rw [hg] at hfg
            have ho_zr : G.otherEnd a_r e_r = z_r := (G.incident_otherEnd_of_ne her_a her_z (fun h => hzU (h ▸ haU))).symm
            rw [ho_zr] at hfg
            exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (hceq ▸ Finset.mem_image_of_mem φ₀ hfg))))
        · rcases Finset.mem_insert.mp hZ with rfl | h2
          · dsimp only [φ₁]; rw [hpairZ.2.2.1]; exact fun hceq => hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hceq])))
          · rw [Finset.mem_singleton] at h2; rw [h2]; dsimp only [φ₁]; rw [hpairZ.2.2.2]
            exact fun hceq => hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hceq])))
      · exact fun hceq => hcnot (Finset.mem_union_right _ (hceq ▸ Finset.mem_image_of_mem φ₂ hX))
    exact ⟨hgen a₁ z₁ e_z1 ha1U (hau i).1 hto_a1 hez1_a1 hez1_z1 hz1_notU,
           hgen a₂ z₂ e_z2 ha2U (hau i).2 hto_a2 hez2_a2 hez2_z2 hz2_notU⟩
  have hdisj_DZX_Y : Disjoint (D₀ ∪ Z ∪ X) Y := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]; intro e hD hY; exact (Finset.mem_filter.mp hD).2.1 (Finset.mem_filter.mp hY).2.1
    · rw [Finset.disjoint_left]; intro e hZ hY
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hY).2
      rcases Finset.mem_insert.mp hZ with rfl | h2'
      · rcases hez1_z1 with h | h; exact hz1_notU (h ▸ h1); exact hz1_notU (h ▸ h2)
      · rw [Finset.mem_singleton.mp h2'] at h1 h2; rcases hez2_z2 with h | h; exact hz2_notU (h ▸ h1); exact hz2_notU (h ▸ h2)
    · rw [Finset.disjoint_left]; intro e hX hY
      obtain ⟨v, hv, hto⟩ := Finset.mem_biUnion.mp hX; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have ⟨heu, heo⟩ := (Finset.mem_filter.mp hto).2; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hY).2
      rcases G.otherEnd_incident heu with h | h; exact heo (h ▸ h1); exact heo (h ▸ h2)
  have hY_le6 : Y.card ≤ 6 := by
    have hY_per_u_le2 : ∀ i : Fin 3, (Y.filter (fun e => G.Incident (u i) e)).card ≤ 2 := by
      intro i
      have hsub : (Y.filter (fun e => G.Incident (u i) e)).image (fun e => G.otherEnd (u i) e) ⊆ {a₁, a₂} := by
        intro v hv; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
        have ⟨heY, heui⟩ := Finset.mem_filter.mp he; obtain ⟨_, _, har⟩ := hY_mem_form e heY
        rcases har with ha1 | ha2
        · rw [← G.incident_otherEnd_of_ne heui ha1 (hau i).1]; simp
        · rw [← G.incident_otherEnd_of_ne heui ha2 (hau i).2]; simp
      have hinj : Set.InjOn (fun e => G.otherEnd (u i) e) (Y.filter (fun e => G.Incident (u i) e)) := by
        intro e₁ he1 e₂ he2 hEq
        have h1 := (Finset.mem_filter.mp he1).2; have h2 := (Finset.mem_filter.mp he2).2
        have ho1 := G.otherEnd_incident h1; dsimp only at hEq; have ho2 : G.Incident (G.otherEnd (u i) e₁) e₂ := by rw [hEq]; exact G.otherEnd_incident h2
        exact simple_eq_of_incident_both G hsimp (G.otherEnd_ne h1).symm h1 ho1 h2 ho2
      rw [← Finset.card_image_of_injOn hinj]
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair ha12])
    have hsubY : Y ⊆ Finset.univ.biUnion (fun i : Fin 3 => Y.filter (fun e => G.Incident (u i) e)) := by
      intro e he; obtain ⟨i, hi, _⟩ := hY_mem_form e he
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hi⟩⟩
    calc Y.card ≤ _ := Finset.card_le_card hsubY
      _ ≤ ∑ i : Fin 3, (Y.filter (fun e => G.Incident (u i) e)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum (fun i _ => hY_per_u_le2 i)
      _ = 6 := by simp
  obtain ⟨φ₃, hφ₃, _⟩ := G.extend_by_sdr hφ₂ hdisj_DZX_Y (by
    intro T hT
    by_cases hTe : T = ∅
    · subst hTe; simp
    · obtain ⟨e₀, he₀T⟩ := Finset.ne_empty_iff_nonempty.mp hTe
      obtain ⟨i₀, hi₀, ha₀⟩ := hY_mem_form e₀ (hT he₀T)
      by_cases hT4 : T.card ≤ 4
      · rcases ha₀ with h1 | h2
        · have hsub := (hY_avail_sup e₀ (hT he₀T) i₀ hi₀).1 h1
          have hle1 := Finset.card_le_card (le_trans hsub (Finset.subset_biUnion_of_mem _ he₀T))
          have hsd : (Finset.univ \ (C i₀ ∪ colAt z₁ ∪ {α} ∪ X.image φ₂)).card =
              20 - (C i₀ ∪ colAt z₁ ∪ {α} ∪ X.image φ₂).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hu1 := Finset.card_union_le (C i₀ ∪ colAt z₁ ∪ {α}) (X.image φ₂)
          have hu2 := Finset.card_union_le (C i₀ ∪ colAt z₁) {α}
          have hu3 := Finset.card_union_le (C i₀) (colAt z₁)
          have h6 := hC_le6 i₀; rw [Finset.card_singleton] at hu2; omega
        · have hsub := (hY_avail_sup e₀ (hT he₀T) i₀ hi₀).2 h2
          have hle1 := Finset.card_le_card (le_trans hsub (Finset.subset_biUnion_of_mem _ he₀T))
          have hsd : (Finset.univ \ (C i₀ ∪ colAt z₂ ∪ {α} ∪ X.image φ₂)).card =
              20 - (C i₀ ∪ colAt z₂ ∪ {α} ∪ X.image φ₂).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hu1 := Finset.card_union_le (C i₀ ∪ colAt z₂ ∪ {α}) (X.image φ₂)
          have hu2 := Finset.card_union_le (C i₀ ∪ colAt z₂) {α}
          have hu3 := Finset.card_union_le (C i₀) (colAt z₂)
          have h6 := hC_le6 i₀; rw [Finset.card_singleton] at hu2; omega
      · -- T.card ∈ {5, 6}: some u i has BOTH (a₁, u i) and (a₂, u i) in T!
        have hex_i : ∃ i : Fin 3, 2 ≤ (T.filter (fun e => G.Incident (u i) e)).card := by
          by_contra hno; push Not at hno
          have hsub : T ⊆ Finset.univ.biUnion (fun i : Fin 3 => T.filter (fun e => G.Incident (u i) e)) := by
            intro e he; obtain ⟨i, hi, _⟩ := hY_mem_form e (hT he)
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hi⟩⟩
          have hle : T.card ≤ 3 := by
            calc T.card ≤ _ := Finset.card_le_card hsub
              _ ≤ ∑ i : Fin 3, (T.filter (fun e => G.Incident (u i) e)).card := Finset.card_biUnion_le
              _ ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum (fun i _ => by have := hno i; omega)
              _ = 3 := by simp
          omega
        obtain ⟨i, hi2⟩ := hex_i
        obtain ⟨e₁, he1, e₂, he2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.filter (fun e => G.Incident (u i) e)).card)
        have ⟨he1T, he1u⟩ := Finset.mem_filter.mp he1; have ⟨he2T, he2u⟩ := Finset.mem_filter.mp he2
        obtain ⟨_, _, ha1⟩ := hY_mem_form e₁ (hT he1T); obtain ⟨_, _, ha2⟩ := hY_mem_form e₂ (hT he2T)
        have hsame_imp_eq : ∀ a_r : V, a_r ≠ u i → G.Incident a_r e₁ → G.Incident a_r e₂ → e₁ = e₂ := by
          intro a_r hne_au h1a h2a
          exact simple_eq_of_incident_both G hsimp hne_au.symm he1u h1a he2u h2a
        have hex_p : ∃ f₁ ∈ T, ∃ f₂ ∈ T, G.Incident (u i) f₁ ∧ G.Incident a₁ f₁ ∧ G.Incident (u i) f₂ ∧ G.Incident a₂ f₂ := by
          rcases ha1 with h1a | h1b <;> rcases ha2 with h2a | h2b
          · exact absurd (hsame_imp_eq a₁ (hau i).1 h1a h2a) hne
          · exact ⟨e₁, he1T, e₂, he2T, he1u, h1a, he2u, h2b⟩
          · exact ⟨e₂, he2T, e₁, he1T, he2u, h2a, he1u, h1b⟩
          · exact absurd (hsame_imp_eq a₂ (hau i).2 h1b h2b) hne
        obtain ⟨f₁, hf1T, f₂, hf2T, hf1u, hf1a, hf2u, hf2a⟩ := hex_p
        have hsub_pair : Finset.univ \ (C i ∪ {α} ∪ X.image φ₂) ⊆ T.biUnion (G.avail (D₀ ∪ Z ∪ X) φ₂) := by
          intro c hc
          have hcnot := (Finset.mem_sdiff.mp hc).2
          by_cases hcz1 : c ∈ colAt z₁
          · have hcz2 : c ∉ colAt z₂ := Finset.disjoint_left.mp hcz12_disj hcz1
            exact Finset.mem_biUnion.mpr ⟨f₂, hf2T, (hY_avail_sup f₂ (hT hf2T) i hf2u).2 hf2a
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                rcases Finset.mem_union.mp h with hL | hR
                · rcases Finset.mem_union.mp hL with hLL | hLR
                  · rcases Finset.mem_union.mp hLL with h1 | h2
                    exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ h1)); exact hcz2 h2
                  · exact hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ hLR))
                · exact hcnot (Finset.mem_union_right _ hR)⟩)⟩
          · exact Finset.mem_biUnion.mpr ⟨f₁, hf1T, (hY_avail_sup f₁ (hT hf1T) i hf1u).1 hf1a
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                rcases Finset.mem_union.mp h with hL | hR
                · rcases Finset.mem_union.mp hL with hLL | hLR
                  · rcases Finset.mem_union.mp hLL with h1 | h2
                    exact hcnot (Finset.mem_union_left _ (Finset.mem_union_left _ h1)); exact hcz1 h2
                  · exact hcnot (Finset.mem_union_left _ (Finset.mem_union_right _ hLR))
                · exact hcnot (Finset.mem_union_right _ hR)⟩)⟩
        have hle1 := Finset.card_le_card hsub_pair
        have hsd : (Finset.univ \ (C i ∪ {α} ∪ X.image φ₂)).card = 20 - (C i ∪ {α} ∪ X.image φ₂).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hu1 := Finset.card_union_le (C i ∪ {α}) (X.image φ₂)
        have hu2 := Finset.card_union_le (C i) {α}
        have h6 := hC_le6 i; have hT6 := le_trans (Finset.card_le_card hT) hY_le6; rw [Finset.card_singleton] at hu2; omega)
  have hpart_univ : D₀ ∪ Z ∪ X ∪ Y = Finset.univ := by
    ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
    · left; have hne := G.loopless e
      have hto : e ∈ toOut (G.ends e).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ?_⟩
        rw [← G.incident_otherEnd_of_ne (Or.inl rfl) (Or.inr rfl) hne.symm]; exact h2
      rcases Finset.mem_union.mp h1 with ha | hu_m
      · left; right; rcases Finset.mem_insert.mp ha with h1' | h1'
        · rw [h1', hto_a1, Finset.mem_singleton] at hto; subst hto; simp [Z]
        · rw [Finset.mem_singleton.mp h1', hto_a2, Finset.mem_singleton] at hto; subst hto; simp [Z]
      · right; exact Finset.mem_biUnion.mpr ⟨(G.ends e).1, hu_m, hto⟩
    · left; have hne := G.loopless e
      have hto : e ∈ toOut (G.ends e).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ?_⟩
        rw [← G.incident_otherEnd_of_ne (Or.inr rfl) (Or.inl rfl) hne]; exact h1
      rcases Finset.mem_union.mp h2 with ha | hu_m
      · left; right; rcases Finset.mem_insert.mp ha with h2' | h2'
        · rw [h2', hto_a1, Finset.mem_singleton] at hto; subst hto; simp [Z]
        · rw [Finset.mem_singleton.mp h2', hto_a2, Finset.mem_singleton] at hto; subst hto; simp [Z]
      · right; exact Finset.mem_biUnion.mpr ⟨(G.ends e).2, hu_m, hto⟩
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)))
  exact ⟨φ₃, G.isStrongColoring_of_partial_univ (hpart_univ ▸ hφ₃)⟩

/-! ### Part 4: Minimal-Counterexample Wrapper Corollaries (`K_4^-`, `K_4`, `K_{3,3}`, `K_{2,4}`, `K_{2,3}`) -/

/-- **Minimal Counterexample is Diamond-Free (`K_4^-`-Free) for all `k ≥ 19` (`Δ ≤ 4`):** -/
theorem minimal_counterexample_no_diamond_19
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4) (hk : 19 ≤ k)
    (hcounter : ¬ G.HasStrongColoring k)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring k)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (h_u1u2 : G.Adj u₁ u₂) (h_u1v1 : G.Adj u₁ v₁) (h_u1v2 : G.Adj u₁ v₂)
    (h_u2v1 : G.Adj u₂ v₁) (h_u2v2 : G.Adj u₂ v₂) : False := by
  have hsimp : G.IsSimple := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  let U : Finset V := {u₁, u₂, v₁, v₂}
  have hcol := hmin _ _ (G.deleteVertices U) (G.deleteVertices_maxDegreeLe U hΔ)
    (G.deleteVertices_size_lt U ⟨u₁, by simp [U]⟩)
  exact hcounter (diamond_reduction_19 G hsimp hΔ hk u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
    h_u1u2 h_u1v1 h_u1v2 h_u2v1 h_u2v2 hcol)

/-- **Minimal Counterexample is `K_4`-Free for all `k ≥ 19` (`Δ ≤ 4`):** -/
theorem minimal_counterexample_no_k4_19
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hΔ : G.MaxDegreeLe 4) (hk : 19 ≤ k)
    (hcounter : ¬ G.HasStrongColoring k)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring k)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (h_u1u2 : G.Adj u₁ u₂) (h_u1v1 : G.Adj u₁ v₁) (h_u1v2 : G.Adj u₁ v₂)
    (h_u2v1 : G.Adj u₂ v₁) (h_u2v2 : G.Adj u₂ v₂) (_h_v1v2 : G.Adj v₁ v₂) : False :=
  minimal_counterexample_no_diamond_19 G hΔ hk hcounter hmin u₁ u₂ v₁ v₂
    hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12 h_u1u2 h_u1v1 h_u1v2 h_u2v1 h_u2v2

/-- **Minimal Counterexample Contains No Induced `K_{3,3}` at `k = 20` (`Δ ≤ 4`):** -/
theorem minimal_counterexample_no_k33_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (u v : Fin 3 → V)
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (huv_disj : ∀ i j, u i ≠ v j)
    (h_adj : ∀ i j, G.Adj (u i) (v j))
    (hno_u : ∀ i j, ¬ G.Adj (u i) (u j)) (hno_v : ∀ i j, ¬ G.Adj (v i) (v j)) : False := by
  have hsimp : G.IsSimple := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  let U : Finset V := Finset.univ.image u ∪ Finset.univ.image v
  have hcol := hmin _ _ (G.deleteVertices U) (G.deleteVertices_maxDegreeLe U hΔ)
    (G.deleteVertices_size_lt U ⟨u 0, Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ _))⟩)
  exact hcounter (k33_reduction_20 G hsimp hΔ u v hu_inj hv_inj huv_disj h_adj hno_u hno_v hcol)

/-- **Minimal Counterexample Contains No Induced `K_{2,4}` at `k = 20` (`Δ ≤ 4`):** -/
theorem minimal_counterexample_no_k24_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (a₁ a₂ : V) (u : Fin 4 → V)
    (ha12 : a₁ ≠ a₂) (hu_inj : Function.Injective u)
    (hau : ∀ i, a₁ ≠ u i ∧ a₂ ≠ u i)
    (h_a1u : ∀ i, G.Adj a₁ (u i)) (h_a2u : ∀ i, G.Adj a₂ (u i))
    (hno_a : ¬ G.Adj a₁ a₂) (hno_u : ∀ i j, ¬ G.Adj (u i) (u j)) : False := by
  have hsimp : G.IsSimple := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  let U : Finset V := {a₁, a₂} ∪ Finset.univ.image u
  have hcol := hmin _ _ (G.deleteVertices U) (G.deleteVertices_maxDegreeLe U hΔ)
    (G.deleteVertices_size_lt U ⟨a₁, Finset.mem_union_left _ (by simp)⟩)
  exact hcounter (k24_reduction_20 G hsimp hΔ a₁ a₂ u ha12 hu_inj hau h_a1u h_a2u hno_a hno_u hcol)

/-- **Minimal Counterexample Contains No Induced `K_{2,3}` at `k = 20` (`Δ ≤ 4`, Completely Unconditional):**
    Combines `deg_three_in_four_cycle_20`, `minimal_counterexample_no_diamond_19`,
    `minimal_counterexample_no_k24_20`, `k23_case1_reduction_20`, and `k23_case2_reduction_20`! -/
theorem minimal_counterexample_no_k23_20
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (a₁ a₂ : V) (u : Fin 3 → V)
    (ha12 : a₁ ≠ a₂) (hu_inj : Function.Injective u)
    (hau : ∀ i, a₁ ≠ u i ∧ a₂ ≠ u i)
    (h_a1u : ∀ i, G.Adj a₁ (u i)) (h_a2u : ∀ i, G.Adj a₂ (u i))
    (hno_a : ¬ G.Adj a₁ a₂) (hno_u : ∀ i j, ¬ G.Adj (u i) (u j)) : False := by
  have hsimp : G.IsSimple := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  let U : Finset V := {a₁, a₂} ∪ Finset.univ.image u
  let toOut (v : V) := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
  -- Helper: neither a₁ nor a₂ can have toOut = ∅ (else degree = 3 in 4-cycle a₁ - u 0 - a₂ - u 1 - a₁)!
  have ha_has_out : ∀ (a_r a_o : V), ({a₁, a₂} : Finset V) = {a_r, a_o} → a_r ≠ a_o →
      (∀ i : Fin 3, a_r ≠ u i ∧ a_o ≠ u i) →
      (∀ i : Fin 3, G.Adj a_r (u i)) → (∀ i : Fin 3, G.Adj a_o (u i)) →
      ¬ G.Adj a_r a_o → (toOut a_r).Nonempty := by
    intro a_r a_o ha_pair_eq hne_ao hne_au h_aru h_aou hno_ao
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    -- Every edge incident to a_r goes into U, and a_r ≁ a_o, so goes to {u 0, u 1, u 2} (card = 3)!
    have hdeg3 : G.degree a_r = 3 := by
      have hge3 : 3 ≤ G.degree a_r := by
        have hsub : Finset.univ.image u ⊆ (Finset.univ.filter (fun e : E => G.Incident a_r e)).image (G.otherEnd a_r) := by
          intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨e, he1, _, heo⟩ := exists_edge_between G (h_aru i)
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩, heo⟩
        calc 3 = (Finset.univ.image u).card := by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
          _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_image_le
      have hle3 : G.degree a_r ≤ 3 := by
        have hinj : Set.InjOn (G.otherEnd a_r) (Finset.univ.filter (fun e : E => G.Incident a_r e)) := by
          intro e₁ he1 e₂ he2 hEq
          have h1 := (Finset.mem_filter.mp he1).2; have h2 := (Finset.mem_filter.mp he2).2
          have ho1 := G.otherEnd_incident h1; have ho2 : G.Incident (G.otherEnd a_r e₁) e₂ := by rw [hEq]; exact G.otherEnd_incident h2
          exact simple_eq_of_incident_both G hsimp (G.otherEnd_ne h1).symm h1 ho1 h2 ho2
        have hsub : (Finset.univ.filter (fun e : E => G.Incident a_r e)).image (G.otherEnd a_r) ⊆ Finset.univ.image u := by
          intro w hw; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
          have he_inc := (Finset.mem_filter.mp he).2
          have hwU : G.otherEnd a_r e ∈ U := by
            by_contra hnot
            have : e ∈ toOut a_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_inc, hnot⟩
            rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
          rcases Finset.mem_union.mp hwU with ha | hu_m
          · have hadj : G.Adj a_r (G.otherEnd a_r e) :=
              (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne he_inc).symm, e, he_inc, G.otherEnd_incident he_inc⟩
            rw [ha_pair_eq] at ha
            rcases Finset.mem_insert.mp ha with h1 | h2
            · exact absurd h1 (G.otherEnd_ne he_inc)
            · rw [Finset.mem_singleton.mp h2] at hadj; exact absurd hadj hno_ao
          · exact hu_m
        unfold degree; rw [← Finset.card_image_of_injOn hinj]
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin])
      omega
    obtain ⟨e1, he1a, he1u0, he1o⟩ := exists_edge_between G (h_aru 0)
    obtain ⟨e2, he2a, he2u1, he2o⟩ := exists_edge_between G (h_aru 1)
    obtain ⟨g1, hg1u0, hg1ao, hg1o⟩ := exists_edge_between G (G.adj_symm (h_aou 0))
    obtain ⟨g2, hg2u1, hg2ao, hg2o⟩ := exists_edge_between G (G.adj_symm (h_aou 1))
    have he12 : e1 ≠ e2 := fun h => by
      have : u 0 = u 1 := he1o.symm.trans ((congrArg (G.otherEnd a_r) h).trans he2o)
      exact absurd (hu_inj this) (by decide)
    have hcol := hmin _ _ (G.deleteVertex a_r) (G.deleteVertex_maxDegreeLe a_r hΔ) (G.deleteVertex_size_lt a_r)
    have hg1_ne_e1 : g1 ≠ e1 := fun h => hne_ao.symm (by
      have h1 : G.otherEnd (u 0) g1 = a_r := (G.incident_otherEnd_of_ne hg1u0 (h ▸ he1a) (hne_au 0).1).symm
      exact hg1o.symm.trans h1)
    have hg2_ne_g1 : g2 ≠ g1 := fun h => by
      have h1 : G.otherEnd a_o g1 = u 1 := (G.incident_otherEnd_of_ne hg1ao (h ▸ hg2u1) (hne_au 1).2.symm).symm
      have h2 : G.otherEnd a_o g1 = u 0 := (G.incident_otherEnd_of_ne hg1ao hg1u0 (hne_au 0).2.symm).symm
      exact absurd (hu_inj (h2.symm.trans h1)) (by decide)
    have hg2_ne_e2 : g2 ≠ e2 := fun h => hne_ao.symm (by
      have h1 : G.otherEnd (u 1) g2 = a_r := (G.incident_otherEnd_of_ne hg2u1 (h ▸ he2a) (hne_au 1).1).symm
      exact hg2o.symm.trans h1)
    exact hcounter (deg_three_in_four_cycle_20 G hΔ a_r hdeg3 hcol e1 e2 g1 g2 he1a he2a he12
      hg1_ne_e1 (by rw [he1o]; exact hg1u0)
      hg2_ne_g1 hg2_ne_e2
      (by rw [he1o, hg1o]; exact hg2ao)
      (by rw [he2o]; exact hg2u1))
  obtain ⟨e_z1, hez1_to⟩ := ha_has_out a₁ a₂ rfl ha12 hau h_a1u h_a2u hno_a
  obtain ⟨e_z2, hez2_to⟩ := ha_has_out a₂ a₁ (Finset.pair_comm a₁ a₂) ha12.symm (fun i => ⟨(hau i).2, (hau i).1⟩) h_a2u h_a1u (fun h => hno_a (G.adj_symm h))
  let z₁ := G.otherEnd a₁ e_z1
  let z₂ := G.otherEnd a₂ e_z2
  have ⟨hez1_a1, hz1_notU⟩ := (Finset.mem_filter.mp hez1_to).2
  have ⟨hez2_a2, hz2_notU⟩ := (Finset.mem_filter.mp hez2_to).2
  have hz1_notU' : z₁ ∉ U := hz1_notU
  have h_a1z1 : G.Adj a₁ z₁ := (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hez1_a1).symm, e_z1, hez1_a1, G.otherEnd_incident hez1_a1⟩
  have h_a2z2 : G.Adj a₂ z₂ := (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hez2_a2).symm, e_z2, hez2_a2, G.otherEnd_incident hez2_a2⟩
  by_cases hz12 : z₁ = z₂
  · -- z₁ = z₂: either z₁ ~ some u i (diamond {u i, z₁, a₁, a₂}!) or ∀ i, z₁ ≁ u i (induced K_{2,4}!)
    rw [← hz12] at h_a2z2
    by_cases hex_u : ∃ i : Fin 3, G.Adj z₁ (u i)
    · obtain ⟨i, hzi⟩ := hex_u
      have hz_ne_a1 : z₁ ≠ a₁ := fun h => hz1_notU' (h ▸ Finset.mem_union_left _ (by simp))
      have hz_ne_a2 : z₁ ≠ a₂ := fun h => hz1_notU' (h ▸ Finset.mem_union_left _ (by simp))
      have hz_ne_ui : z₁ ≠ u i := fun h => hz1_notU' (h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ _)))
      exact minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin
        z₁ (u i) a₁ a₂ hz_ne_ui hz_ne_a1 hz_ne_a2 (hau i).1.symm (hau i).2.symm ha12
        hzi (G.adj_symm h_a1z1) (G.adj_symm h_a2z2) (G.adj_symm (h_a1u i)) (G.adj_symm (h_a2u i))
    · push Not at hex_u
      let u4 : Fin 4 → V := fun j => if h : j.val < 3 then u ⟨j.val, h⟩ else z₁
      have hu4_inj : Function.Injective u4 := by
        intro j₁ j₂ hEq; dsimp only [u4] at hEq
        split_ifs at hEq with h1 h2 h2
        · exact Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) (hu_inj hEq))
        · exact absurd (hEq.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ _))) hz1_notU'
        · exact absurd (hEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ _))) hz1_notU'
        · exact Fin.ext (by omega)
      exact minimal_counterexample_no_k24_20 G hΔ hcounter hmin a₁ a₂ u4 ha12 hu4_inj
        (fun j => by dsimp only [u4]; split_ifs with h; exact hau ⟨j.val, h⟩; exact ⟨fun he => hz1_notU' (he ▸ Finset.mem_union_left _ (by simp)), fun he => hz1_notU' (he ▸ Finset.mem_union_left _ (by simp))⟩)
        (fun j => by dsimp only [u4]; split_ifs with h; exact h_a1u ⟨j.val, h⟩; exact h_a1z1)
        (fun j => by dsimp only [u4]; split_ifs with h; exact h_a2u ⟨j.val, h⟩; exact h_a2z2)
        hno_a
        (fun j₁ j₂ => by
          dsimp only [u4]; split_ifs with h1 h2 h2
          · exact hno_u _ _
          · exact fun h => hex_u _ (G.adj_symm h)
          · exact hex_u _
          · rintro ⟨e, he | he⟩ <;> exact G.loopless e (by rw [he]))
  · -- z₁ ≠ z₂: Case 1 (z₁ ~ z₂) or Case 2 (z₁ ≁ z₂)!
    by_cases hadj12 : G.Adj z₁ z₂
    · have hcol := hmin _ _ (G.deleteVertices U) (G.deleteVertices_maxDegreeLe U hΔ)
        (G.deleteVertices_size_lt U ⟨a₁, Finset.mem_union_left _ (by simp)⟩)
      exact hcounter (k23_case1_reduction_20 G hsimp hΔ a₁ a₂ u z₁ z₂ ha12 hu_inj hau h_a1u h_a2u hno_a hno_u
        hz1_notU hz2_notU hz12 h_a1z1 h_a2z2 hadj12 hcol)
    · have hG'_deg := G.deleteVerticesAddEdge_maxDegreeLe U hΔ z₁ z₂ hz1_notU hz2_notU hz12 e_z1 e_z2
        (G.otherEnd_incident hez1_a1)
        (fun h => by rcases hez1_a1 with h1 | h1; exact h.1 (h1 ▸ Finset.mem_union_left _ (by simp)); exact h.2 (h1 ▸ Finset.mem_union_left _ (by simp)))
        (G.otherEnd_incident hez2_a2)
        (fun h => by rcases hez2_a2 with h1 | h1; exact h.1 (h1 ▸ Finset.mem_union_left _ (by simp)); exact h.2 (h1 ▸ Finset.mem_union_left _ (by simp)))
      have hG'_lt : Fintype.card { v : V // v ∉ U } + Fintype.card (Option { e : E // G.OutsideSet U e }) <
          Fintype.card V + Fintype.card E := by
        have hU_card : 2 ≤ U.card := by
          have hsub : ({a₁, a₂} : Finset V) ⊆ U := Finset.subset_union_left
          have := Finset.card_le_card hsub; rw [Finset.card_pair ha12] at this; exact this
        have hV_lt : Fintype.card { v : V // v ∉ U } + 2 ≤ Fintype.card V := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
          have hle : U.card ≤ Fintype.card V := by
            have := Fintype.card_subtype_le (fun v : V => v ∈ U); rwa [Fintype.card_coe] at this
          omega
        have hE_le : Fintype.card (Option { e : E // G.OutsideSet U e }) ≤ Fintype.card E + 1 := by
          rw [Fintype.card_option]
          have := Fintype.card_subtype_le (fun e : E => G.OutsideSet U e); omega
        omega
      have hcol := hmin _ _ (G.deleteVerticesAddEdge U z₁ z₂ hz1_notU hz2_notU hz12) hG'_deg hG'_lt
      exact hcounter (k23_case2_reduction_20 G hsimp hΔ a₁ a₂ u z₁ z₂ ha12 hu_inj hau h_a1u h_a2u hno_a hno_u
        hz1_notU hz2_notU hz12 h_a1z1 h_a2z2 hadj12 hcol)

end ErdosProof
