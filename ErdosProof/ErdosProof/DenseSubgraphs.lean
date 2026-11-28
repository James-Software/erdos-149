/-
  Formal verification of Unconditional Dense-Subgraph Structural Reductions for Strong
  Edge-Colorings with `Δ(G) ≤ 4` (without assuming 4-regularity or triangle-freeness):
  - `diamond_reduction_19` & `k4_reduction_19`: Reducibility of `K_4^-` (diamond) and `K_4`
    for all `k ≥ 19` (strictly stronger than `k = 20`!).
  - `k33_reduction_20`: Reducibility of induced `K_{3,3}` at `k = 20`.
  (Induced `K_{2,4}` and `K_{2,3}` reductions are formalized in `K24K23.lean`.)
-/

import ErdosProof.StructuralReductions

open Finset BigOperators

namespace ErdosProof

open LooplessMultigraph

/-! ### Part 1: Reusable Induced-Subgraph Deletion & Partial Strong Coloring API -/

namespace LooplessMultigraph

variable {V E : Type*}

/-- Predicate that edge `e` has both endpoints outside `U`. -/
def OutsideSet (G : LooplessMultigraph V E) (U : Finset V) (e : E) : Prop :=
  (G.ends e).1 ∉ U ∧ (G.ends e).2 ∉ U

instance [DecidableEq V] (G : LooplessMultigraph V E) (U : Finset V) (e : E) :
    Decidable (G.OutsideSet U e) := by
  unfold OutsideSet; infer_instance

/-- Induced subgraph `G - U` obtained by deleting a finite vertex set `U`. -/
def deleteVertices (G : LooplessMultigraph V E) (U : Finset V) :
    LooplessMultigraph { v : V // v ∉ U } { e : E // G.OutsideSet U e } where
  ends e := (⟨(G.ends e.val).1, e.property.1⟩, ⟨(G.ends e.val).2, e.property.2⟩)
  loopless e := fun h => G.loopless e.val (congrArg Subtype.val h)

lemma deleteVertices_maxDegreeLe [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ) :
    (G.deleteVertices U).MaxDegreeLe Δ := by
  intro v
  unfold degree
  have hinj : Function.Injective (Subtype.val : { e : E // G.OutsideSet U e } → E) :=
    Subtype.val_injective
  have hle : (Finset.univ.filter (fun e : { e : E // G.OutsideSet U e } =>
      (G.deleteVertices U).Incident v e)).card ≤ G.degree v.val := by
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

lemma deleteVertices_size_lt [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) (hU : U.Nonempty) :
    Fintype.card { v : V // v ∉ U } + Fintype.card { e : E // G.OutsideSet U e } <
      Fintype.card V + Fintype.card E := by
  have hV : Fintype.card { v : V // v ∉ U } < Fintype.card V := by
    rw [Fintype.card_subtype_compl]
    have hpos : 0 < Fintype.card { v : V // v ∈ U } := by
      rw [Fintype.card_coe]; exact Finset.card_pos.mpr hU
    have hle : Fintype.card { v : V // v ∈ U } ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  have hE : Fintype.card { e : E // G.OutsideSet U e } ≤ Fintype.card E :=
    Fintype.card_subtype_le _
  omega

/-- Conflicts between edges outside `U` are preserved in the induced subgraph `G - U`. -/
lemma conflict_deleteVertices (G : LooplessMultigraph V E) (U : Finset V)
    {e₁ e₂ : { e : E // G.OutsideSet U e }}
    (hconf : G.Conflict e₁.val e₂.val) :
    (G.deleteVertices U).Conflict e₁ e₂ := by
  obtain ⟨u, v, hu, hv, huv⟩ := hconf
  have huU : u ∉ U := by rcases hu with rfl | rfl; exact e₁.property.1; exact e₁.property.2
  have hvU : v ∉ U := by rcases hv with rfl | rfl; exact e₂.property.1; exact e₂.property.2
  refine ⟨⟨u, huU⟩, ⟨v, hvU⟩, ?_, ?_, ?_⟩
  · rcases hu with h | h <;> [left; right] <;> exact Subtype.ext h
  · rcases hv with h | h <;> [left; right] <;> exact Subtype.ext h
  · rcases huv with rfl | ⟨h, hh | hh⟩
    · exact Or.inl rfl
    · right
      have hhU : G.OutsideSet U h := by rw [OutsideSet, hh]; exact ⟨huU, hvU⟩
      refine ⟨⟨h, hhU⟩, Or.inl ?_⟩
      exact Prod.ext (Subtype.ext (by simp [deleteVertices, hh])) (Subtype.ext (by simp [deleteVertices, hh]))
    · right
      have hhU : G.OutsideSet U h := by rw [OutsideSet, hh]; exact ⟨hvU, huU⟩
      refine ⟨⟨h, hhU⟩, Or.inr ?_⟩
      exact Prod.ext (Subtype.ext (by simp [deleteVertices, hh])) (Subtype.ext (by simp [deleteVertices, hh]))

/-- Partial strong `k`-edge-coloring on a finite set of edges `D : Finset E`. -/
def IsPartialStrongColoring (G : LooplessMultigraph V E) {k : ℕ}
    (D : Finset E) (φ : E → Fin k) : Prop :=
  ∀ e₁ ∈ D, ∀ e₂ ∈ D, e₁ ≠ e₂ → G.Conflict e₁ e₂ → φ e₁ ≠ φ e₂

lemma isStrongColoring_of_partial_univ [Fintype E] (G : LooplessMultigraph V E) {k : ℕ}
    {φ : E → Fin k} (h : G.IsPartialStrongColoring Finset.univ φ) :
    G.IsStrongColoring φ :=
  fun e₁ e₂ hne hconf => h e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _) hne hconf

/-- Available colors in `Fin k` for edge `e` given a coloring `φ` on `D`. -/
def avail [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ} (D : Finset E) (φ : E → Fin k) (e : E) : Finset (Fin k) :=
  Finset.univ \ (D.filter (fun f => G.Conflict e f)).image φ

lemma mem_avail_iff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ} (D : Finset E) (φ : E → Fin k) (e : E) (c : Fin k) :
    c ∈ G.avail D φ e ↔ ∀ f ∈ D, G.Conflict e f → φ f ≠ c := by
  simp only [avail, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, not_exists, not_and]
  constructor
  · intro h f hf hconf heq; exact h f ⟨hf, hconf⟩ heq
  · intro h f ⟨hf, hconf⟩ heq; exact h f hf hconf heq

/-- Lift a strong coloring of `G - U` to a partial strong coloring of `G` on `D_out`. -/
lemma partialColoring_of_deleteVertices [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) {k : ℕ} (hk : 0 < k)
    (hcol : (G.deleteVertices U).HasStrongColoring k) :
    ∃ φ : E → Fin k,
      G.IsPartialStrongColoring (Finset.univ.filter (fun e => G.OutsideSet U e)) φ := by
  obtain ⟨φ₀, hφ₀⟩ := hcol
  refine ⟨fun e => if h : G.OutsideSet U e then φ₀ ⟨e, h⟩ else ⟨0, hk⟩, ?_⟩
  intro e₁ he₁ e₂ he₂ hne hconf
  have h1 : G.OutsideSet U e₁ := (Finset.mem_filter.mp he₁).2
  have h2 : G.OutsideSet U e₂ := (Finset.mem_filter.mp he₂).2
  simp only [h1, h2, ↓reduceDIte]
  exact hφ₀ ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (congrArg Subtype.val h))
    (G.conflict_deleteVertices U hconf)

/-- Extending a partial strong coloring by a single edge `e ∉ D` with an available color `c`. -/
lemma extend_single [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ} {D : Finset E} {φ : E → Fin k}
    (hφ : G.IsPartialStrongColoring D φ) {e : E} (he : e ∉ D) {c : Fin k}
    (hc : c ∈ G.avail D φ e) :
    G.IsPartialStrongColoring (insert e D) (Function.update φ e c) := by
  have hc' := (G.mem_avail_iff D φ e c).mp hc
  intro e₁ he₁ e₂ he₂ hne hconf
  rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
  · exact absurd rfl hne
  · have h2ne : e₂ ≠ e₁ := fun h => he (h ▸ h2)
    rw [Function.update_self, Function.update_of_ne h2ne]
    exact (hc' e₂ h2 hconf).symm
  · have h1ne : e₁ ≠ e₂ := fun h => he (h ▸ h1)
    rw [Function.update_self, Function.update_of_ne h1ne]
    exact hc' e₁ h1 (G.conflict_symm hconf)
  · have h1ne : e₁ ≠ e := fun h => he (h ▸ h1)
    have h2ne : e₂ ≠ e := fun h => he (h ▸ h2)
    rw [Function.update_of_ne h1ne, Function.update_of_ne h2ne]
    exact hφ e₁ h1 e₂ h2 hne hconf

/-- Extending a partial strong coloring by assigning the SAME color `c` to two non-conflicting edges. -/
lemma extend_pair_same_color [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ} {D : Finset E} {φ : E → Fin k}
    (hφ : G.IsPartialStrongColoring D φ) {e₁ e₂ : E}
    (he₁ : e₁ ∉ D) (he₂ : e₂ ∉ D) (hne : e₁ ≠ e₂) (hnconf : ¬ G.Conflict e₁ e₂)
    {c : Fin k} (hc₁ : c ∈ G.avail D φ e₁) (hc₂ : c ∈ G.avail D φ e₂) :
    let φ' := Function.update (Function.update φ e₁ c) e₂ c
    G.IsPartialStrongColoring (insert e₂ (insert e₁ D)) φ' ∧
    (∀ f ∈ D, φ' f = φ f) ∧ φ' e₁ = c ∧ φ' e₂ = c := by
  have h1 := G.extend_single hφ he₁ hc₁
  have he₂' : e₂ ∉ insert e₁ D := by simp [hne.symm, he₂]
  have hc₂' : c ∈ G.avail (insert e₁ D) (Function.update φ e₁ c) e₂ := by
    rw [G.mem_avail_iff]
    intro f hf hconf
    rcases Finset.mem_insert.mp hf with rfl | hfD
    · exact absurd (G.conflict_symm hconf) hnconf
    · have hfne : f ≠ e₁ := fun h => he₁ (h ▸ hfD)
      rw [Function.update_of_ne hfne]
      exact (G.mem_avail_iff D φ e₂ c).mp hc₂ f hfD hconf
  refine ⟨G.extend_single h1 he₂' hc₂', ?_, ?_, ?_⟩
  · intro f hf
    have hne2 : f ≠ e₂ := fun h => he₂ (h ▸ hf)
    have hne1 : f ≠ e₁ := fun h => he₁ (h ▸ hf)
    rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
  · rw [Function.update_of_ne hne, Function.update_self]
  · rw [Function.update_self]

/-- Extending a partial strong coloring to `D ∪ W` using an SDR (Hall's Marriage Theorem). -/
lemma extend_by_sdr [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ} {D W : Finset E} {φ : E → Fin k}
    (hφ : G.IsPartialStrongColoring D φ) (hdisj : Disjoint D W)
    (hHall : ∀ S ⊆ W, S.card ≤ (S.biUnion (G.avail D φ)).card) :
    ∃ φ' : E → Fin k,
      G.IsPartialStrongColoring (D ∪ W) φ' ∧ ∀ f ∈ D, φ' f = φ f := by
  let L : { e : E // e ∈ W } → Finset (Fin k) := fun e => G.avail D φ e.val
  have hHall' : ∀ S : Finset { e : E // e ∈ W }, S.card ≤ (S.biUnion L).card := by
    intro S
    have hsub : S.image Subtype.val ⊆ W := by
      intro x hx; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx; exact e.property
    have hcard := hHall (S.image Subtype.val) hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
    have hbi : (S.image Subtype.val).biUnion (G.avail D φ) = S.biUnion L := by
      ext c; simp [L]
    rwa [hbi] at hcard
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hHall'
  let φ' : E → Fin k := fun e => if h : e ∈ W then g ⟨e, h⟩ else φ e
  refine ⟨φ', ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne hconf
    by_cases h1W : e₁ ∈ W <;> by_cases h2W : e₂ ∈ W
    · simp only [φ', h1W, h2W, ↓reduceDIte]
      exact fun heq => hne (congrArg Subtype.val (hg_inj heq))
    · have h2D : e₂ ∈ D := by rcases Finset.mem_union.mp he₂ with h | h; exact h; exact absurd h h2W
      simp only [φ', h1W, h2W, ↓reduceDIte]
      exact ((G.mem_avail_iff D φ e₁ (g ⟨e₁, h1W⟩)).mp (hg_mem ⟨e₁, h1W⟩) e₂ h2D hconf).symm
    · have h1D : e₁ ∈ D := by rcases Finset.mem_union.mp he₁ with h | h; exact h; exact absurd h h1W
      simp only [φ', h1W, h2W, ↓reduceDIte]
      exact (G.mem_avail_iff D φ e₂ (g ⟨e₂, h2W⟩)).mp (hg_mem ⟨e₂, h2W⟩) e₁ h1D (G.conflict_symm hconf)
    · have h1D : e₁ ∈ D := by rcases Finset.mem_union.mp he₁ with h | h; exact h; exact absurd h h1W
      have h2D : e₂ ∈ D := by rcases Finset.mem_union.mp he₂ with h | h; exact h; exact absurd h h2W
      simp only [φ', h1W, h2W, ↓reduceDIte]
      exact hφ e₁ h1D e₂ h2D hne hconf
  · intro f hf
    have hfW : f ∉ W := Finset.disjoint_left.mp hdisj hf
    simp [φ', hfW]

/--
**Reusable Greedy List-Coloring Extension Lemma:**
If every edge `e ∈ W` has strictly more available colors than its number of conflicting neighbors
in `W`, then any partial strong coloring on `D` (disjoint from `W`) extends greedily to `D ∪ W`,
and every newly colored edge receives a color from its original available list `avail D φ e`
(hence `W` uses at most `W.card` colors, all from `W.biUnion (avail D φ)`).
-/
lemma extend_greedy_deg [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ} :
    ∀ (n : ℕ) (D W : Finset E) (φ : E → Fin k),
      W.card = n →
      G.IsPartialStrongColoring D φ →
      Disjoint D W →
      (∀ e ∈ W, (W.filter (fun f => f ≠ e ∧ G.Conflict e f)).card < (G.avail D φ e).card) →
      ∃ φ' : E → Fin k,
        G.IsPartialStrongColoring (D ∪ W) φ' ∧
        (∀ f ∈ D, φ' f = φ f) ∧
        (∀ e ∈ W, φ' e ∈ G.avail D φ e) := by
  intro n
  induction n with
  | zero =>
    intro D W φ hW hφ _ _
    have hWe : W = ∅ := Finset.card_eq_zero.mp hW
    subst hWe
    exact ⟨φ, by simpa using hφ, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro D W φ hW hφ hdisj hdeg
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    have hav_pos : 0 < (G.avail D φ e₀).card := lt_of_le_of_lt (Nat.zero_le _) (hdeg e₀ he₀)
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hav_pos
    have he₀D : e₀ ∉ D := Finset.disjoint_right.mp hdisj he₀
    let D' := insert e₀ D
    let W' := W.erase e₀
    let φ₁ := Function.update φ e₀ c₀
    have hφ₁ : G.IsPartialStrongColoring D' φ₁ := G.extend_single hφ he₀D hc₀
    have hdisj' : Disjoint D' W' := by
      rw [Finset.disjoint_left]
      intro x hxD' hxW'
      rcases Finset.mem_insert.mp hxD' with rfl | hxD
      · exact (Finset.mem_erase.mp hxW').1 rfl
      · exact Finset.disjoint_left.mp hdisj hxD (Finset.mem_of_mem_erase hxW')
    have hW'_card : W'.card = m := by rw [Finset.card_erase_of_mem he₀]; omega
    have hdeg' : ∀ e ∈ W', (W'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card < (G.avail D' φ₁ e).card := by
      intro e heW'
      have he_ne : e ≠ e₀ := (Finset.mem_erase.mp heW').1
      have heW : e ∈ W := Finset.mem_of_mem_erase heW'
      have horig := hdeg e heW
      by_cases hconf : G.Conflict e e₀
      · -- Both degree in W' drops by 1 and avail drops by at most 1!
        have he0_in : e₀ ∈ W.filter (fun f => f ≠ e ∧ G.Conflict e f) :=
          Finset.mem_filter.mpr ⟨he₀, he_ne.symm, hconf⟩
        have hflt_eq : W'.filter (fun f => f ≠ e ∧ G.Conflict e f) =
            (W.filter (fun f => f ≠ e ∧ G.Conflict e f)).erase e₀ := by
          ext x; simp [W', Finset.mem_erase, Finset.mem_filter]; tauto
        have hdeg_drop : (W'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card + 1 =
            (W.filter (fun f => f ≠ e ∧ G.Conflict e f)).card := by
          rw [hflt_eq, Finset.card_erase_of_mem he0_in]
          have hpos := Finset.card_pos.mpr ⟨e₀, he0_in⟩; omega
        have hav_sub : (G.avail D φ e).erase c₀ ⊆ G.avail D' φ₁ e := by
          intro c hc
          have ⟨hcne, hcav⟩ := Finset.mem_erase.mp hc
          rw [G.mem_avail_iff]
          intro f hf hcf
          rcases Finset.mem_insert.mp hf with rfl | hfD
          · dsimp [φ₁]; rw [Function.update_self]; exact hcne.symm
          · have hfne : f ≠ e₀ := fun h => he₀D (h ▸ hfD)
            dsimp [φ₁]; rw [Function.update_of_ne hfne]
            exact (G.mem_avail_iff D φ e c).mp hcav f hfD hcf
        have hav_card : (G.avail D φ e).card - 1 ≤ (G.avail D' φ₁ e).card := by
          have h1 : (G.avail D φ e).card - 1 ≤ ((G.avail D φ e).erase c₀).card := by
            by_cases hm : c₀ ∈ G.avail D φ e
            · rw [Finset.card_erase_of_mem hm]
            · rw [Finset.erase_eq_of_notMem hm]; omega
          exact le_trans h1 (Finset.card_le_card hav_sub)
        omega
      · -- e does not conflict with e₀: avail is preserved and degree does not increase!
        have hflt_sub : W'.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆
            W.filter (fun f => f ≠ e ∧ G.Conflict e f) := by
          intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxW', hx2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hxW', hx2⟩
        have hav_sub : G.avail D φ e ⊆ G.avail D' φ₁ e := by
          intro c hc
          rw [G.mem_avail_iff]
          intro f hf hcf
          rcases Finset.mem_insert.mp hf with rfl | hfD
          · exact absurd hcf hconf
          · have hfne : f ≠ e₀ := fun h => he₀D (h ▸ hfD)
            dsimp [φ₁]; rw [Function.update_of_ne hfne]
            exact (G.mem_avail_iff D φ e c).mp hc f hfD hcf
        have h1 := Finset.card_le_card hflt_sub
        have h2 := Finset.card_le_card hav_sub
        omega
    obtain ⟨φ', hφ', hagree, hlists⟩ := ih D' W' φ₁ hW'_card hφ₁ hdisj' hdeg'
    have hunion : D' ∪ W' = D ∪ W := by
      ext x; simp only [D', W', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = e₀
      · subst hx; simp [he₀]
      · simp [hx]
    refine ⟨φ', hunion ▸ hφ', ?_, ?_⟩
    · intro f hf
      have hfD' : f ∈ D' := Finset.mem_insert_of_mem hf
      have hfne : f ≠ e₀ := fun h => he₀D (h ▸ hf)
      rw [hagree f hfD']; dsimp [φ₁]; rw [Function.update_of_ne hfne]
    · intro e heW
      by_cases he0 : e = e₀
      · subst he0
        rw [hagree e (Finset.mem_insert_self e D)]; dsimp [φ₁]; rw [Function.update_self]
        exact hc₀
      · have heW' : e ∈ W' := Finset.mem_erase.mpr ⟨he0, heW⟩
        have hmem := hlists e heW'
        rw [G.mem_avail_iff] at hmem ⊢
        intro f hfD hcf
        have hfD' : f ∈ D' := Finset.mem_insert_of_mem hfD
        have hfne : f ≠ e₀ := fun h => he₀D (h ▸ hfD)
        have := hmem f hfD' hcf
        dsimp [φ₁] at this
        rwa [Function.update_of_ne hfne] at this

/-- Every finite set of edges `W` contains a maximal independent subset `I ⊆ W` with respect
    to `G.Conflict`. -/
lemma exists_maximal_indep_set [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (W : Finset E) :
    ∃ I ⊆ W,
      (∀ e₁ ∈ I, ∀ e₂ ∈ I, e₁ ≠ e₂ → ¬ G.Conflict e₁ e₂) ∧
      (∀ e ∈ W, e ∉ I → ∃ e' ∈ I, G.Conflict e e') := by
  let Inds : Finset (Finset E) := W.powerset.filter
    (fun I => ∀ e₁ ∈ I, ∀ e₂ ∈ I, e₁ ≠ e₂ → ¬ G.Conflict e₁ e₂)
  have hne : Inds.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset W, by simp⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image Inds Finset.card hne
  have hI_sub : I ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hI_mem).1
  have hI_ind : ∀ e₁ ∈ I, ∀ e₂ ∈ I, e₁ ≠ e₂ → ¬ G.Conflict e₁ e₂ := (Finset.mem_filter.mp hI_mem).2
  refine ⟨I, hI_sub, hI_ind, ?_⟩
  intro e heW heI
  by_contra hno; push Not at hno
  have hins_in : insert e I ∈ Inds := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset heW hI_sub), ?_⟩
    intro e₁ h1 e₂ h2 hne12
    rcases Finset.mem_insert.mp h1 with rfl | h1I <;> rcases Finset.mem_insert.mp h2 with rfl | h2I
    · exact absurd rfl hne12
    · exact hno e₂ h2I
    · exact fun hc => hno e₁ h1I (G.conflict_symm hc)
    · exact hI_ind e₁ h1I e₂ h2I hne12
  have hle := hI_max (insert e I) hins_in
  rw [Finset.card_insert_of_notMem heI] at hle
  omega

/-- Pigeonhole on an independent set: if lists `L e ⊆ U_col` satisfy `U_col.card < ∑ e ∈ I, (L e).card`,
    then two distinct elements of `I` share a color `c`. -/
lemma exists_shared_color_of_sum_gt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {U_col : Finset β} {L : α → Finset β}
    (hsub : ∀ e ∈ I, L e ⊆ U_col)
    (hgt : U_col.card < ∑ e ∈ I, (L e).card) :
    ∃ e₁ ∈ I, ∃ e₂ ∈ I, e₁ ≠ e₂ ∧ ∃ c : β, c ∈ L e₁ ∧ c ∈ L e₂ := by
  by_contra hno
  push Not at hno
  have hdisj : (I : Set α).PairwiseDisjoint L := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (L e₁) (L e₂)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hno e₁ he₁ e₂ he₂ hne c hc1 hc2
  have hcard_eq : (I.biUnion L).card = ∑ e ∈ I, (L e).card := Finset.card_biUnion hdisj
  have hbi_sub : I.biUnion L ⊆ U_col := Finset.biUnion_subset.mpr hsub
  have hle : (I.biUnion L).card ≤ U_col.card := Finset.card_le_card hbi_sub
  omega

/-- Generic conflict-cover lemma for an edge `e` in `G` against `D_out` (`G - U`):
    every edge `f` outside `U` conflicting with `e` (whose endpoints are `x, y`) is either
    incident to `x` or `y` (if outside `U`), or incident to a neighbor of `x` or `y` outside `U`. -/
lemma conflict_outside_cover [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) {e : E} :
    let x := (G.ends e).1
    let y := (G.ends e).2
    let OutE := Finset.univ.filter (fun f : E => G.OutsideSet U f)
    let N1 (v : V) : Finset E := OutE.filter (fun f => G.Incident v f)
    let N2 (v : V) : Finset E :=
      (Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)).biUnion
        (fun g => OutE.filter (fun f => G.Incident (G.otherEnd v g) f))
    ∀ f ∈ OutE, G.Conflict e f → f ∈ N1 x ∪ N1 y ∪ N2 x ∪ N2 y := by
  intro x y OutE N1 N2 f hf ⟨a, b, ha, hb, hab⟩
  have hfb : b ∉ U := by
    have hfO := (Finset.mem_filter.mp hf).2
    rcases hb with rfl | rfl; exact hfO.1; exact hfO.2
  rcases hab with rfl | ⟨g, hg | hg⟩
  · rcases ha with ha | ha
    · have : f ∈ N1 x := Finset.mem_filter.mpr ⟨hf, by dsimp [x]; rwa [← ha]⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ this))
    · have : f ∈ N1 y := Finset.mem_filter.mpr ⟨hf, by dsimp [y]; rwa [← ha]⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ this))
  · have hga : G.Incident a g := Or.inl (congrArg Prod.fst hg).symm
    have hgb : G.Incident b g := Or.inr (congrArg Prod.snd hg).symm
    have hba : b ≠ a := by have := G.loopless g; rw [hg] at this; exact this.symm
    have hb_eq : b = G.otherEnd a g := G.incident_otherEnd_of_ne hga hgb hba
    rcases ha with ha | ha
    · have hga' : G.Incident x g := by dsimp [x]; rwa [← ha]
      have hbf : G.otherEnd x g ∉ U := by dsimp [x]; rw [← ha, ← hb_eq]; exact hfb
      have hbi : G.Incident (G.otherEnd x g) f := by dsimp [x]; rw [← ha, ← hb_eq]; exact hb
      have : f ∈ N2 x := Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga', hbf⟩, Finset.mem_filter.mpr ⟨hf, hbi⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ this)
    · have hga' : G.Incident y g := by dsimp [y]; rwa [← ha]
      have hbf : G.otherEnd y g ∉ U := by dsimp [y]; rw [← ha, ← hb_eq]; exact hfb
      have hbi : G.Incident (G.otherEnd y g) f := by dsimp [y]; rw [← ha, ← hb_eq]; exact hb
      have : f ∈ N2 y := Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga', hbf⟩, Finset.mem_filter.mpr ⟨hf, hbi⟩⟩
      exact Finset.mem_union_right _ this
  · have hga : G.Incident a g := Or.inr (congrArg Prod.snd hg).symm
    have hgb : G.Incident b g := Or.inl (congrArg Prod.fst hg).symm
    have hba : b ≠ a := by have := G.loopless g; rw [hg] at this; exact this
    have hb_eq : b = G.otherEnd a g := G.incident_otherEnd_of_ne hga hgb hba
    rcases ha with ha | ha
    · have hga' : G.Incident x g := by dsimp [x]; rwa [← ha]
      have hbf : G.otherEnd x g ∉ U := by dsimp [x]; rw [← ha, ← hb_eq]; exact hfb
      have hbi : G.Incident (G.otherEnd x g) f := by dsimp [x]; rw [← ha, ← hb_eq]; exact hb
      have : f ∈ N2 x := Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga', hbf⟩, Finset.mem_filter.mpr ⟨hf, hbi⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ this)
    · have hga' : G.Incident y g := by dsimp [y]; rwa [← ha]
      have hbf : G.otherEnd y g ∉ U := by dsimp [y]; rw [← ha, ← hb_eq]; exact hfb
      have hbi : G.Incident (G.otherEnd y g) f := by dsimp [y]; rw [← ha, ← hb_eq]; exact hb
      have : f ∈ N2 y := Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga', hbf⟩, Finset.mem_filter.mpr ⟨hf, hbi⟩⟩
      exact Finset.mem_union_right _ this

/-- For a vertex `v ∈ U`, `N1 v = ∅` (no edge wholly outside `U` is incident to `v`). -/
lemma N1_eq_empty_of_mem [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) {v : V} (hv : v ∈ U) :
    (Finset.univ.filter (fun f : E => G.OutsideSet U f)).filter (fun f => G.Incident v f) = ∅ := by
  ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  intro hO hinc
  rcases hinc with rfl | rfl; exact hO.1 hv; exact hO.2 hv

/-- Bound on `N1 w` for `w ∉ U` (with at least one edge `g₀` joining `w` to `U`): at most `Δ - 1`. -/
lemma card_N1_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ)
    {w : V} {g₀ : E} (hg₀w : G.Incident w g₀) (hg₀U : ¬ G.OutsideSet U g₀) :
    ((Finset.univ.filter (fun f : E => G.OutsideSet U f)).filter (fun f => G.Incident w f)).card ≤
      Δ - 1 := by
  let Einc := Finset.univ.filter (fun f : E => G.Incident w f)
  have hsub : (Finset.univ.filter (fun f : E => G.OutsideSet U f)).filter (fun f => G.Incident w f) ⊆
      Einc.erase g₀ := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfO, hfw⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw⟩⟩
    intro heq; exact hg₀U (heq ▸ (Finset.mem_filter.mp hfO).2)
  have hmem : g₀ ∈ Einc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀w⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hle
  have hd : Einc.card ≤ Δ := hΔ w
  omega

/-- Bound on `N2 v` for `v ∈ U`: if `v` has at most `m` edges to `Uᶜ`, then `|N2 v| ≤ m * (Δ - 1)`. -/
lemma card_N2_in_U_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ)
    {v : V} (hv : v ∈ U) :
    let OutE := Finset.univ.filter (fun f : E => G.OutsideSet U f)
    let toOut := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
    (toOut.biUnion (fun g => OutE.filter (fun f => G.Incident (G.otherEnd v g) f))).card ≤
      toOut.card * (Δ - 1) := by
  intro OutE toOut
  calc (toOut.biUnion (fun g => OutE.filter (fun f => G.Incident (G.otherEnd v g) f))).card
      ≤ ∑ g ∈ toOut, (OutE.filter (fun f => G.Incident (G.otherEnd v g) f)).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ toOut, (Δ - 1) := by
        apply Finset.sum_le_sum
        intro g hg
        have ⟨hgv, _⟩ := (Finset.mem_filter.mp hg).2
        have hgnotO : ¬ G.OutsideSet U g := by
          intro hO; rcases hgv with h | h; exact hO.1 (h ▸ hv); exact hO.2 (h ▸ hv)
        exact G.card_N1_le U hΔ (G.otherEnd_incident hgv) hgnotO
    _ = toOut.card * (Δ - 1) := by simp

/-- Bound on `N1 w ∪ N2 w` for `w ∉ U` (incident to `e` with other endpoint in `U`):
    every edge in `N1 w` is incident to `w` (`≤ Δ - 1` edges), and `N2 w` contains `N1 w` plus at
    most `(Δ - 1) * (Δ - 1)` other edges (actually `N1 w ∪ N2 w` has size `≤ (Δ - 1) * Δ`)!
    Wait: for each `g ∈ N1 w`, the other endpoint `z = otherEnd w g ∉ U` has `g ∈ OutE` already
    counted in `N1 w`, and at most `Δ - 1` OTHER edges in `OutE`, so `|N1 w ∪ N2 w| ≤ (Δ - 1) * Δ`! -/
lemma card_N1_union_N2_out_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (U : Finset V) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ)
    {w : V} (hw : w ∉ U) {e : E} (hew : G.Incident w e) (heU : ¬ G.OutsideSet U e) :
    let OutE := Finset.univ.filter (fun f : E => G.OutsideSet U f)
    let N1 := OutE.filter (fun f => G.Incident w f)
    let N2 := (Finset.univ.filter (fun g : E => G.Incident w g ∧ G.otherEnd w g ∉ U)).biUnion
        (fun g => OutE.filter (fun f => G.Incident (G.otherEnd w g) f))
    (N1 ∪ N2).card ≤ (Δ - 1) * Δ := by
  intro OutE N1 N2
  have h1 : N1 ∪ N2 ⊆ N1 ∪ N1.biUnion (fun g =>
      (OutE.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g) := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · exact Finset.mem_union_left _ hf1
    · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hf2
      have ⟨hgw, hgo⟩ := (Finset.mem_filter.mp hg).2
      have hgo_inc := G.otherEnd_incident hgw
      have hgo_ne := G.otherEnd_ne hgw
      have hgO : G.OutsideSet U g := by
        rcases hgw with h | h
        · refine ⟨h ▸ hw, ?_⟩
          rcases hgo_inc with h2 | h2
          · exact absurd (h2.trans h.symm) hgo_ne
          · exact h2 ▸ hgo
        · refine ⟨?_, h ▸ hw⟩
          rcases hgo_inc with h2 | h2
          · exact h2 ▸ hgo
          · exact absurd (h2.trans h.symm) hgo_ne
      have hgN1 : g ∈ N1 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, hgw⟩
      by_cases hfg_eq : f = g
      · subst hfg_eq; exact Finset.mem_union_left _ hgN1
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hgN1, Finset.mem_erase.mpr ⟨hfg_eq, hfg⟩⟩)
  have hN1_le : N1.card ≤ Δ - 1 := G.card_N1_le U hΔ hew heU
  have hbi_le : (N1.biUnion (fun g =>
      (OutE.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g)).card ≤ N1.card * (Δ - 1) := by
    calc _ ≤ ∑ g ∈ N1, ((OutE.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ N1, (Δ - 1) := by
            apply Finset.sum_le_sum; intro g hg
            have hgw := (Finset.mem_filter.mp hg).2
            have hgO := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
            have hg_in : g ∈ OutE.filter (fun f => G.Incident (G.otherEnd w g) f) :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩, G.otherEnd_incident hgw⟩
            rw [Finset.card_erase_of_mem hg_in]
            have hle_deg : (OutE.filter (fun f => G.Incident (G.otherEnd w g) f)).card ≤
                G.degree (G.otherEnd w g) :=
              Finset.card_le_card (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
            have hd := hΔ (G.otherEnd w g); omega
      _ = N1.card * (Δ - 1) := by simp
  calc (N1 ∪ N2).card
      ≤ (N1 ∪ N1.biUnion (fun g => (OutE.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g)).card :=
        Finset.card_le_card h1
    _ ≤ N1.card + (N1.biUnion (fun g => (OutE.filter (fun f => G.Incident (G.otherEnd w g) f)).erase g)).card :=
        Finset.card_union_le _ _
    _ ≤ N1.card + N1.card * (Δ - 1) := by omega
    _ = N1.card * Δ := by
        cases Δ with
        | zero => simp at hN1_le; simp [hN1_le]
        | succ d => simp [Nat.mul_succ]; ring
    _ ≤ (Δ - 1) * Δ := Nat.mul_le_mul_right Δ hN1_le

end LooplessMultigraph

/-! ### Part 2: Diamond (`K_4^-`) and `K_4` Reductions for all `k ≥ 19` -/

/-- Helper: in a simple graph, two distinct vertices `u, v` with `G.Adj u v` have an edge
    joining them, which is incident to both `u` and `v`. -/
lemma exists_edge_between {V E : Type*} [DecidableEq V] (G : LooplessMultigraph V E) {u v : V}
    (h : G.Adj u v) : ∃ e : E, G.Incident u e ∧ G.Incident v e ∧ G.otherEnd u e = v := by
  obtain ⟨e, he | he⟩ := h
  · have hne := G.loopless e; rw [he] at hne
    refine ⟨e, Or.inl (congrArg Prod.fst he).symm, Or.inr (congrArg Prod.snd he).symm, ?_⟩
    unfold otherEnd; rw [he]; simp
  · have hne := G.loopless e; rw [he] at hne
    refine ⟨e, Or.inr (congrArg Prod.snd he).symm, Or.inl (congrArg Prod.fst he).symm, ?_⟩
    unfold otherEnd; rw [he]; simp [hne]

/-- Helper: bound on the number of edges incident to `v ∈ U` whose other endpoint is outside `U`,
    when `v` already has at least `m` distinct neighbors inside `U`. -/
lemma card_edges_to_outside_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ)
    (U : Finset V) (v : V) (N_in : Finset V)
    (hN_sub : N_in ⊆ U) (hN_adj : ∀ w ∈ N_in, G.Adj v w) :
    (Finset.univ.filter (fun e : E => G.Incident v e ∧ G.otherEnd v e ∉ U)).card ≤
      Δ - N_in.card := by
  let E_all := Finset.univ.filter (fun e : E => G.Incident v e)
  let E_out := Finset.univ.filter (fun e : E => G.Incident v e ∧ G.otherEnd v e ∉ U)
  let E_in := Finset.univ.filter (fun e : E => G.Incident v e ∧ G.otherEnd v e ∈ U)
  have hdisj : Disjoint E_out E_in := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hunion : E_out ∪ E_in ⊆ E_all := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
  have hN_le_in : N_in.card ≤ E_in.card := by
    have hsub : N_in ⊆ E_in.image (fun e => G.otherEnd v e) := by
      intro w hw
      obtain ⟨e, hev, _, hew⟩ := exists_edge_between G (hN_adj w hw)
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev, hew ▸ hN_sub hw⟩, hew⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hsum : E_out.card + E_in.card ≤ E_all.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  have hd : E_all.card ≤ Δ := hΔ v
  change E_out.card ≤ Δ - N_in.card
  omega

/-- Helper: bound on the number of edges in `D_out` conflicting with a boundary edge `e`
    (joining `v ∈ U` to `w ∉ U`), given `m` = number of edges from `v` to `Uᶜ`:
    at most `(Δ - 1) * Δ + (m - 1) * (Δ - 1)` edges! -/
lemma card_conflicts_boundary_edge_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ)
    (U : Finset V) {e : E} {v w : V}
    (hvU : v ∈ U) (hwU : w ∉ U) (hev : G.Incident v e) (hew : G.Incident w e) :
    let OutE := Finset.univ.filter (fun f : E => G.OutsideSet U f)
    let toOut := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
    (OutE.filter (fun f => G.Conflict e f)).card ≤ (Δ - 1) * Δ + (toOut.card - 1) * (Δ - 1) := by
  intro OutE toOut
  let N1 (z : V) : Finset E := OutE.filter (fun f => G.Incident z f)
  let N2 (z : V) : Finset E :=
    (Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∉ U)).biUnion
      (fun g => OutE.filter (fun f => G.Incident (G.otherEnd z g) f))
  have hv_ne_w : v ≠ w := fun h => hwU (h ▸ hvU)
  have he_other : G.otherEnd v e = w := (G.incident_otherEnd_of_ne hev hew hv_ne_w.symm).symm
  have he_in_toOut : e ∈ toOut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev, he_other ▸ hwU⟩
  have he_notO : ¬ G.OutsideSet U e := by
    intro hO; rcases hev with h | h; exact hO.1 (h ▸ hvU); exact hO.2 (h ▸ hvU)
  have hN1v_emp : N1 v = ∅ := G.N1_eq_empty_of_mem U hvU
  have hcover : OutE.filter (fun f => G.Conflict e f) ⊆
      (N1 w ∪ N2 w) ∪ (toOut.erase e).biUnion (fun g => OutE.filter (fun f => G.Incident (G.otherEnd v g) f)) := by
    intro f hf
    have ⟨hfO, hconf⟩ := Finset.mem_filter.mp hf
    have hmem := G.conflict_outside_cover U (e := e) f hfO hconf
    -- Match ends of e with {v, w}
    have hends : ((G.ends e).1 = v ∧ (G.ends e).2 = w) ∨ ((G.ends e).1 = w ∧ (G.ends e).2 = v) := by
      rcases hev with h1 | h1 <;> rcases hew with h2 | h2
      · exact absurd (h1.trans h2.symm) hv_ne_w
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
      · exact absurd (h1.trans h2.symm) hv_ne_w
    have hmem' : f ∈ N1 w ∪ N2 w ∪ N2 v := by
      change f ∈ N1 (G.ends e).1 ∪ N1 (G.ends e).2 ∪ N2 (G.ends e).1 ∪ N2 (G.ends e).2 at hmem
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hN1v_emp, Finset.empty_union] at hmem
        rcases Finset.mem_union.mp hmem with hA | hB
        · rcases Finset.mem_union.mp hA with hA1 | hA2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hA1)
          · exact Finset.mem_union_right _ hA2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
      · rw [h1, h2, hN1v_emp, Finset.union_empty] at hmem
        exact hmem
    rcases Finset.mem_union.mp hmem' with hw' | hv2
    · exact Finset.mem_union_left _ hw'
    · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hv2
      by_cases hge : g = e
      · subst hge; rw [he_other] at hfg; exact Finset.mem_union_left _ (Finset.mem_union_left _ hfg)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hge, hg⟩, hfg⟩)
  have h1 : (N1 w ∪ N2 w).card ≤ (Δ - 1) * Δ := G.card_N1_union_N2_out_le U hΔ hwU hew he_notO
  have h2 : ((toOut.erase e).biUnion (fun g => OutE.filter (fun f => G.Incident (G.otherEnd v g) f))).card ≤
      (toOut.card - 1) * (Δ - 1) := by
    calc _ ≤ ∑ g ∈ toOut.erase e, (OutE.filter (fun f => G.Incident (G.otherEnd v g) f)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ toOut.erase e, (Δ - 1) := by
            apply Finset.sum_le_sum; intro g hg
            have ⟨hgv, _⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).2
            have hgnotO : ¬ G.OutsideSet U g := by
              intro hO; rcases hgv with h | h; exact hO.1 (h ▸ hvU); exact hO.2 (h ▸ hvU)
            exact G.card_N1_le U hΔ (G.otherEnd_incident hgv) hgnotO
      _ = (toOut.erase e).card * (Δ - 1) := by simp
      _ = (toOut.card - 1) * (Δ - 1) := by rw [Finset.card_erase_of_mem he_in_toOut]
  calc (OutE.filter (fun f => G.Conflict e f)).card
      ≤ ((N1 w ∪ N2 w) ∪ (toOut.erase e).biUnion (fun g => OutE.filter (fun f => G.Incident (G.otherEnd v g) f))).card :=
        Finset.card_le_card hcover
    _ ≤ (N1 w ∪ N2 w).card + ((toOut.erase e).biUnion (fun g => OutE.filter (fun f => G.Incident (G.otherEnd v g) f))).card :=
        Finset.card_union_le _ _
    _ ≤ (Δ - 1) * Δ + (toOut.card - 1) * (Δ - 1) := Nat.add_le_add h1 h2

/-- Helper: bound on the number of edges in `D_out` conflicting with an internal edge `e`
    (joining `x ∈ U` and `y ∈ U`): at most `(toOut x).card * (Δ - 1) + (toOut y).card * (Δ - 1)`. -/
lemma card_conflicts_internal_edge_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {Δ : ℕ} (hΔ : G.MaxDegreeLe Δ)
    (U : Finset V) {e : E} (hxU : (G.ends e).1 ∈ U) (hyU : (G.ends e).2 ∈ U) :
    let OutE := Finset.univ.filter (fun f : E => G.OutsideSet U f)
    let toOut (v : V) := Finset.univ.filter (fun g : E => G.Incident v g ∧ G.otherEnd v g ∉ U)
    (OutE.filter (fun f => G.Conflict e f)).card ≤
      (toOut (G.ends e).1).card * (Δ - 1) + (toOut (G.ends e).2).card * (Δ - 1) := by
  intro OutE toOut
  let x := (G.ends e).1
  let y := (G.ends e).2
  let N1 (z : V) : Finset E := OutE.filter (fun f => G.Incident z f)
  let N2 (z : V) : Finset E :=
    (toOut z).biUnion (fun g => OutE.filter (fun f => G.Incident (G.otherEnd z g) f))
  have hcover : OutE.filter (fun f => G.Conflict e f) ⊆ N2 x ∪ N2 y := by
    intro f hf
    have ⟨hfO, hconf⟩ := Finset.mem_filter.mp hf
    have hmem := G.conflict_outside_cover U (e := e) f hfO hconf
    have h1 : N1 x = ∅ := G.N1_eq_empty_of_mem U hxU
    have h2 : N1 y = ∅ := G.N1_eq_empty_of_mem U hyU
    change f ∈ N1 x ∪ N1 y ∪ N2 x ∪ N2 y at hmem
    rw [h1, h2, Finset.empty_union, Finset.empty_union] at hmem
    exact hmem
  calc (OutE.filter (fun f => G.Conflict e f)).card
      ≤ (N2 x ∪ N2 y).card := Finset.card_le_card hcover
    _ ≤ (N2 x).card + (N2 y).card := Finset.card_union_le _ _
    _ ≤ (toOut x).card * (Δ - 1) + (toOut y).card * (Δ - 1) :=
        Nat.add_le_add (G.card_N2_in_U_le U hΔ hxU) (G.card_N2_in_U_le U hΔ hyU)

/-- Helper: lower bound on `(G.avail D φ e).card` from an upper bound on conflicts in `D`. -/
lemma card_avail_ge_of_conflicts_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ} (D : Finset E) (φ : E → Fin k) (e : E) {m : ℕ}
    (h : (D.filter (fun f => G.Conflict e f)).card ≤ m) :
    k - m ≤ (G.avail D φ e).card := by
  unfold avail
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have h1 : ((D.filter (fun f => G.Conflict e f)).image φ).card ≤
      (D.filter (fun f => G.Conflict e f)).card := Finset.card_image_le
  omega

/-- Helper: adding a finite set of edges `A` to `D` increases conflicts by at most `A.card`. -/
private lemma card_conflicts_union_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (D A : Finset E) (e : E) :
    ((D ∪ A).filter (fun f => G.Conflict e f)).card ≤
      (D.filter (fun f => G.Conflict e f)).card + A.card := by
  have hsub : (D ∪ A).filter (fun f => G.Conflict e f) ⊆
      (D.filter (fun f => G.Conflict e f)) ∪ A := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hDA, hc⟩
    rcases Finset.mem_union.mp hDA with hD | hA
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hc⟩)
    · exact Finset.mem_union_right _ hA
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/--
**Diamond (`K_4^-`) Reduction Theorem for all `k ≥ 19` (`Δ ≤ 4`):**
Let `G` be a finite simple graph with `Δ(G) ≤ 4` containing four distinct vertices `u₁, u₂, v₁, v₂`
forming a diamond (`u₁ ~ u₂`, `u₁ ~ v₁`, `u₁ ~ v₂`, `u₂ ~ v₁`, `u₂ ~ v₂`; whether or not `v₁ ~ v₂`).
If `k ≥ 19` and `G - {u₁, u₂, v₁, v₂}` admits a strong `k`-edge-coloring, then `G` admits a
strong `k`-edge-coloring.
-/
theorem diamond_reduction_19
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4) (hk : 19 ≤ k)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (h_u1u2 : G.Adj u₁ u₂) (h_u1v1 : G.Adj u₁ v₁) (h_u1v2 : G.Adj u₁ v₂)
    (h_u2v1 : G.Adj u₂ v₁) (h_u2v2 : G.Adj u₂ v₂)
    (hcol : (G.deleteVertices ({u₁, u₂, v₁, v₂} : Finset V)).HasStrongColoring k) :
    G.HasStrongColoring k := by
  let U : Finset V := {u₁, u₂, v₁, v₂}
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  obtain ⟨φ₀, hφ₀⟩ := G.partialColoring_of_deleteVertices U (by omega : 0 < k) hcol
  -- Outer edge counts from each vertex of U
  let toOut (z : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∉ U)
  have hto_u1 : (toOut u₁).card ≤ 1 := by
    have h := card_edges_to_outside_le G hΔ U u₁ {u₂, v₁, v₂}
      (by intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exact h_u1u2; exact h_u1v1; exact h_u1v2)
    have hc : ({u₂, v₁, v₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu2v1, hu2v2]),
          Finset.card_insert_of_notMem (by simp [hv12]), Finset.card_singleton]
    dsimp only [toOut]; omega
  have hto_u2 : (toOut u₂).card ≤ 1 := by
    have h := card_edges_to_outside_le G hΔ U u₂ {u₁, v₁, v₂}
      (by intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exact G.adj_symm h_u1u2; exact h_u2v1; exact h_u2v2)
    have hc : ({u₁, v₁, v₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu1v1, hu1v2]),
          Finset.card_insert_of_notMem (by simp [hv12]), Finset.card_singleton]
    dsimp only [toOut]; omega
  have hto_v1 : (toOut v₁).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U v₁ {u₁, u₂}
      (by intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact G.adj_symm h_u1v1; exact G.adj_symm h_u2v1)
    have hc : ({u₁, u₂} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12]), Finset.card_singleton]
    dsimp only [toOut]; omega
  have hto_v2 : (toOut v₂).card ≤ 2 := by
    have h := card_edges_to_outside_le G hΔ U v₂ {u₁, u₂}
      (by intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact G.adj_symm h_u1v2; exact G.adj_symm h_u2v2)
    have hc : ({u₁, u₂} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12]), Finset.card_singleton]
    dsimp only [toOut]; omega
  -- If v₁ ~ v₂ (K_4 case), v₁ and v₂ also have ≤ 1 outer edge each!
  have hto_v1_k4 : G.Adj v₁ v₂ → (toOut v₁).card ≤ 1 := by
    intro hv12_adj
    have h := card_edges_to_outside_le G hΔ U v₁ {u₁, u₂, v₂}
      (by intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exact G.adj_symm h_u1v1; exact G.adj_symm h_u2v1; exact hv12_adj)
    have hc : ({u₁, u₂, v₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12, hu1v2]),
          Finset.card_insert_of_notMem (by simp [hu2v2]), Finset.card_singleton]
    dsimp only [toOut]; omega
  have hto_v2_k4 : G.Adj v₁ v₂ → (toOut v₂).card ≤ 1 := by
    intro hv12_adj
    have h := card_edges_to_outside_le G hΔ U v₂ {u₁, u₂, v₁}
      (by intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exact G.adj_symm h_u1v2; exact G.adj_symm h_u2v2; exact G.adj_symm hv12_adj)
    have hc : ({u₁, u₂, v₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12, hu1v1]),
          Finset.card_insert_of_notMem (by simp [hu2v1]), Finset.card_singleton]
    dsimp only [toOut]; omega
  -- Partition the remaining edges E \ D₀ into 4 greedy tiers:
  let W₁ : Finset E := toOut v₁ ∪ toOut v₂
  let W₂ : Finset E := toOut u₁ ∪ toOut u₂
  let E_in : Finset E := Finset.univ.filter (fun e => (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U)
  let W₄ : Finset E := E_in.filter (fun e => G.Incident u₁ e ∧ G.Incident u₂ e)
  let W₃ : Finset E := E_in \ W₄
  -- Simplicity: at most 1 edge between any two distinct vertices
  have hpair_card : ∀ a b : V, a ≠ b →
      (Finset.univ.filter (fun e : E => G.Incident a e ∧ G.Incident b e)).card ≤ 1 := by
    intro a b hab
    rw [Finset.card_le_one]
    intro e₁ h1 e₂ h2
    by_contra hne
    have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp h1).2
    have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp h2).2
    have he1 : G.ends e₁ = (a, b) ∨ G.ends e₁ = (b, a) := by
      rcases h1a with h1a | h1a <;> rcases h1b with h1b | h1b
      · exact absurd (h1a.trans h1b.symm) hab
      · exact Or.inl (Prod.ext h1a.symm h1b.symm)
      · exact Or.inr (Prod.ext h1b.symm h1a.symm)
      · exact absurd (h1a.trans h1b.symm) hab
    have he2 : G.ends e₂ = (a, b) ∨ G.ends e₂ = (b, a) := by
      rcases h2a with h2a | h2a <;> rcases h2b with h2b | h2b
      · exact absurd (h2a.trans h2b.symm) hab
      · exact Or.inl (Prod.ext h2a.symm h2b.symm)
      · exact Or.inr (Prod.ext h2b.symm h2a.symm)
      · exact absurd (h2a.trans h2b.symm) hab
    apply hsimp e₁ e₂
    refine ⟨hne, ?_⟩
    rcases he1 with h1' | h1' <;> rcases he2 with h2' | h2'
    · left; exact h1'.trans h2'.symm
    · right; rw [h1', h2']
    · right; rw [h1', h2']
    · left; exact h1'.trans h2'.symm
  -- Helper: any edge in toOut z has one endpoint z ∈ U and other endpoint outside U (so toOut z disjoint for distinct z ∈ U)
  have hto_disj : ∀ z₁ z₂ : V, z₁ ∈ U → z₂ ∈ U → z₁ ≠ z₂ → Disjoint (toOut z₁) (toOut z₂) := by
    intro z₁ z₂ hz₁ hz₂ hne
    rw [Finset.disjoint_left]
    intro e h1 h2
    have ⟨hi1, ho1⟩ := (Finset.mem_filter.mp h1).2
    have ⟨hi2, _⟩ := (Finset.mem_filter.mp h2).2
    have hother : z₂ = G.otherEnd z₁ e := G.incident_otherEnd_of_ne hi1 hi2 hne.symm
    exact ho1 (hother ▸ hz₂)
  have hto_not_D0 : ∀ z ∈ U, Disjoint D₀ (toOut z) := by
    intro z hz
    rw [Finset.disjoint_left]
    intro e hD hT
    have hO := (Finset.mem_filter.mp hD).2
    have hi := (Finset.mem_filter.mp hT).2.1
    rcases hi with rfl | rfl; exact hO.1 hz; exact hO.2 hz
  have hto_not_Ein : ∀ z ∈ U, Disjoint E_in (toOut z) := by
    intro z _
    rw [Finset.disjoint_left]
    intro e hE hT
    have hEin := (Finset.mem_filter.mp hE).2
    have ⟨hi, ho⟩ := (Finset.mem_filter.mp hT).2
    have hinc_o := G.otherEnd_incident hi
    rcases hinc_o with h | h; exact ho (h ▸ hEin.1); exact ho (h ▸ hEin.2)
  have hu1U : u₁ ∈ U := by simp [U]
  have hu2U : u₂ ∈ U := by simp [U]
  have hv1U : v₁ ∈ U := by simp [U]
  have hv2U : v₂ ∈ U := by simp [U]
  have hW1_card : W₁.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by omega)
  have hW2_card : W₂.card ≤ 2 := le_trans (Finset.card_union_le _ _) (by omega)
  have hW4_card : W₄.card ≤ 1 := by
    have hsub : W₄ ⊆ Finset.univ.filter (fun e : E => G.Incident u₁ e ∧ G.Incident u₂ e) := by
      intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    exact le_trans (Finset.card_le_card hsub) (hpair_card u₁ u₂ hu12)
  -- Tier 1: Greedily color W₁ (each e ∈ W₁ has ≤ 15 conflicts in D₀, so ≥ 4 avail > W₁.card - 1 ≤ 3)
  have hdisj_D0_W1 : Disjoint D₀ W₁ := Finset.disjoint_union_right.mpr ⟨hto_not_D0 v₁ hv1U, hto_not_D0 v₂ hv2U⟩
  obtain ⟨φ₁, hφ₁, _hagree1, _⟩ := G.extend_greedy_deg W₁.card D₀ W₁ φ₀ rfl hφ₀ hdisj_D0_W1 (by
    intro e he
    have hdeg_lt : (W₁.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ W₁.card - 1 := by
      have hsub : W₁.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆ W₁.erase e := by
        intro f hf; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).1⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem he])
    have hconf_le : (D₀.filter (fun f => G.Conflict e f)).card ≤ 15 := by
      rcases Finset.mem_union.mp he with h1 | h2
      · have ⟨hi, ho⟩ := (Finset.mem_filter.mp h1).2
        have h := card_conflicts_boundary_edge_le G hΔ U hv1U ho hi (G.otherEnd_incident hi)
        change (D₀.filter (fun f => G.Conflict e f)).card ≤ 3 * 4 + ((toOut v₁).card - 1) * 3 at h
        omega
      · have ⟨hi, ho⟩ := (Finset.mem_filter.mp h2).2
        have h := card_conflicts_boundary_edge_le G hΔ U hv2U ho hi (G.otherEnd_incident hi)
        change (D₀.filter (fun f => G.Conflict e f)).card ≤ 3 * 4 + ((toOut v₂).card - 1) * 3 at h
        omega
    have hav := card_avail_ge_of_conflicts_le G D₀ φ₀ e hconf_le
    omega)
  -- Tier 2: Greedily color W₂ (each e ∈ W₂ has ≤ 12 conflicts in D₀ + ≤ 4 in W₁ = 16, so ≥ 3 avail > 1)
  have hdisj_W1_W2 : Disjoint W₁ W₂ := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hto_disj v₁ u₁ hv1U hu1U hu1v1.symm, hto_disj v₁ u₂ hv1U hu2U hu2v1.symm⟩,
           ⟨hto_disj v₂ u₁ hv2U hu1U hu1v2.symm, hto_disj v₂ u₂ hv2U hu2U hu2v2.symm⟩⟩
  have hdisj_D1_W2 : Disjoint (D₀ ∪ W₁) W₂ :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hto_not_D0 u₁ hu1U, hto_not_D0 u₂ hu2U⟩, hdisj_W1_W2⟩
  obtain ⟨φ₂, hφ₂, _hagree2, _⟩ := G.extend_greedy_deg W₂.card (D₀ ∪ W₁) W₂ φ₁ rfl hφ₁ hdisj_D1_W2 (by
    intro e he
    have hdeg_lt : (W₂.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ W₂.card - 1 := by
      have hsub : W₂.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆ W₂.erase e := by
        intro f hf; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).1⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem he])
    have hconf_D0 : (D₀.filter (fun f => G.Conflict e f)).card ≤ 12 := by
      rcases Finset.mem_union.mp he with h1 | h2
      · have ⟨hi, ho⟩ := (Finset.mem_filter.mp h1).2
        have h := card_conflicts_boundary_edge_le G hΔ U hu1U ho hi (G.otherEnd_incident hi)
        change (D₀.filter (fun f => G.Conflict e f)).card ≤ 3 * 4 + ((toOut u₁).card - 1) * 3 at h
        omega
      · have ⟨hi, ho⟩ := (Finset.mem_filter.mp h2).2
        have h := card_conflicts_boundary_edge_le G hΔ U hu2U ho hi (G.otherEnd_incident hi)
        change (D₀.filter (fun f => G.Conflict e f)).card ≤ 3 * 4 + ((toOut u₂).card - 1) * 3 at h
        omega
    have hconf_D1 := le_trans (card_conflicts_union_le G D₀ W₁ e) (by omega : (D₀.filter (fun f => G.Conflict e f)).card + W₁.card ≤ 16)
    have hav := card_avail_ge_of_conflicts_le G (D₀ ∪ W₁) φ₁ e hconf_D1
    omega)
  -- Tier 3: Greedily color W₃ (handle v₁ ~ v₂ and v₁ ≁ v₂ cleanly)
  have hdisj_D0_Ein : Disjoint D₀ E_in := by
    rw [Finset.disjoint_left]; intro e hD hE
    exact (Finset.mem_filter.mp hD).2.1 (Finset.mem_filter.mp hE).2.1
  have hdisj_W1_Ein : Disjoint W₁ E_in :=
    (Finset.disjoint_union_right.mpr ⟨hto_not_Ein v₁ hv1U, hto_not_Ein v₂ hv2U⟩).symm
  have hdisj_W2_Ein : Disjoint W₂ E_in :=
    (Finset.disjoint_union_right.mpr ⟨hto_not_Ein u₁ hu1U, hto_not_Ein u₂ hu2U⟩).symm
  have hdisj_D2_W3 : Disjoint (D₀ ∪ W₁ ∪ W₂) W₃ := by
    refine Finset.disjoint_of_subset_right Finset.sdiff_subset ?_
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_D0_Ein, hdisj_W1_Ein⟩, hdisj_W2_Ein⟩
  -- Bound W₃.card and D₀-conflicts for W₃ (and W₁+W₂+W₃ total for W₄)
  let pairF (a b : V) : Finset E := Finset.univ.filter (fun e : E => G.Incident a e ∧ G.Incident b e)
  have hW3_sub_5 : W₃ ⊆ pairF u₁ v₁ ∪ pairF u₁ v₂ ∪ pairF u₂ v₁ ∪ pairF u₂ v₂ ∪ pairF v₁ v₂ := by
    intro e he
    have ⟨hEin, hnotW4⟩ := Finset.mem_sdiff.mp he
    have ⟨h1U, h2U⟩ := (Finset.mem_filter.mp hEin).2
    have hne := G.loopless e
    have hnot12 : ¬(G.Incident u₁ e ∧ G.Incident u₂ e) := fun h =>
      hnotW4 (Finset.mem_filter.mpr ⟨hEin, h⟩)
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1U h2U
    rcases h1U with h1 | h1 | h1 | h1 <;> rcases h2U with h2 | h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact absurd ⟨Or.inl h1.symm, Or.inr h2.symm⟩ hnot12
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm, Or.inr h2.symm⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm, Or.inr h2.symm⟩))))
    · exact absurd ⟨Or.inr h2.symm, Or.inl h1.symm⟩ hnot12
    · exact absurd (h1.trans h2.symm) hne
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm, Or.inr h2.symm⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm, Or.inr h2.symm⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2.symm, Or.inl h1.symm⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2.symm, Or.inl h1.symm⟩)))
    · exact absurd (h1.trans h2.symm) hne
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm, Or.inr h2.symm⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2.symm, Or.inl h1.symm⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2.symm, Or.inl h1.symm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2.symm, Or.inl h1.symm⟩)
    · exact absurd (h1.trans h2.symm) hne
  have hW3_card_5 : W₃.card ≤ 5 := by
    have h1 : (pairF u₁ v₁).card ≤ 1 := hpair_card u₁ v₁ hu1v1
    have h2 : (pairF u₁ v₂).card ≤ 1 := hpair_card u₁ v₂ hu1v2
    have h3 : (pairF u₂ v₁).card ≤ 1 := hpair_card u₂ v₁ hu2v1
    have h4 : (pairF u₂ v₂).card ≤ 1 := hpair_card u₂ v₂ hu2v2
    have h5 : (pairF v₁ v₂).card ≤ 1 := hpair_card v₁ v₂ hv12
    calc W₃.card
        ≤ (pairF u₁ v₁ ∪ pairF u₁ v₂ ∪ pairF u₂ v₁ ∪ pairF u₂ v₂ ∪ pairF v₁ v₂).card := Finset.card_le_card hW3_sub_5
      _ ≤ (pairF u₁ v₁ ∪ pairF u₁ v₂ ∪ pairF u₂ v₁ ∪ pairF u₂ v₂).card + (pairF v₁ v₂).card := Finset.card_union_le _ _
      _ ≤ (pairF u₁ v₁ ∪ pairF u₁ v₂ ∪ pairF u₂ v₁).card + (pairF u₂ v₂).card + (pairF v₁ v₂).card := by
            linarith [Finset.card_union_le (pairF u₁ v₁ ∪ pairF u₁ v₂ ∪ pairF u₂ v₁) (pairF u₂ v₂)]
      _ ≤ (pairF u₁ v₁ ∪ pairF u₁ v₂).card + (pairF u₂ v₁).card + (pairF u₂ v₂).card + (pairF v₁ v₂).card := by
            linarith [Finset.card_union_le (pairF u₁ v₁ ∪ pairF u₁ v₂) (pairF u₂ v₁)]
      _ ≤ (pairF u₁ v₁).card + (pairF u₁ v₂).card + (pairF u₂ v₁).card + (pairF u₂ v₂).card + (pairF v₁ v₂).card := by
            linarith [Finset.card_union_le (pairF u₁ v₁) (pairF u₁ v₂)]
      _ ≤ 5 := by omega
  have hW3_ok : ∀ e ∈ W₃, (W₃.filter (fun f => f ≠ e ∧ G.Conflict e f)).card < (G.avail (D₀ ∪ W₁ ∪ W₂) φ₂ e).card := by
    intro e he
    have hdeg_lt : (W₃.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ W₃.card - 1 := by
      have hsub : W₃.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆ W₃.erase e := by
        intro f hf; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).1⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem he])
    have ⟨hEin, hnotW4⟩ := Finset.mem_sdiff.mp he
    have ⟨h1U, h2U⟩ := (Finset.mem_filter.mp hEin).2
    have hconf_base := card_conflicts_internal_edge_le G hΔ U h1U h2U
    by_cases hv12_adj : G.Adj v₁ v₂
    · -- K_4 case: every vertex in U has ≤ 1 outer edge!
      have hv1' := hto_v1_k4 hv12_adj; have hv2' := hto_v2_k4 hv12_adj
      have hW1' : W₁.card ≤ 2 := le_trans (Finset.card_union_le _ _) (by omega)
      have hall_le1 : ∀ x ∈ U, (toOut x).card ≤ 1 := by
        intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      have hD0_le : (D₀.filter (fun f => G.Conflict e f)).card ≤ 6 := by
        have ha := hall_le1 _ h1U; have hb := hall_le1 _ h2U
        change (D₀.filter (fun f => G.Conflict e f)).card ≤ (toOut (G.ends e).1).card * 3 + (toOut (G.ends e).2).card * 3 at hconf_base
        omega
      have hD1_le := card_conflicts_union_le G D₀ W₁ e
      have hD2_le := card_conflicts_union_le G (D₀ ∪ W₁) W₂ e
      have hav := card_avail_ge_of_conflicts_le G (D₀ ∪ W₁ ∪ W₂) φ₂ e (by omega : ((D₀ ∪ W₁ ∪ W₂).filter (fun f => G.Conflict e f)).card ≤ 10)
      omega
    · -- Strict K_4^- case (v₁ ≁ v₂): pairF v₁ v₂ = ∅, so W₃.card ≤ 4 and every e ∈ W₃ joins {u₁, u₂} to {v₁, v₂}!
      have hpair_emp : pairF v₁ v₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf; have ⟨hf1, hf2⟩ := (Finset.mem_filter.mp hf).2
        exact hv12_adj ((G.adj_iff_exists_incident_ne).mpr ⟨hv12, f, hf1, hf2⟩)
      have hW3_card_4 : W₃.card ≤ 4 := by
        have hsub4 : W₃ ⊆ pairF u₁ v₁ ∪ pairF u₁ v₂ ∪ pairF u₂ v₁ ∪ pairF u₂ v₂ := by
          simpa [hpair_emp] using hW3_sub_5
        have h1 : (pairF u₁ v₁).card ≤ 1 := hpair_card u₁ v₁ hu1v1
        have h2 : (pairF u₁ v₂).card ≤ 1 := hpair_card u₁ v₂ hu1v2
        have h3 : (pairF u₂ v₁).card ≤ 1 := hpair_card u₂ v₁ hu2v1
        have h4 : (pairF u₂ v₂).card ≤ 1 := hpair_card u₂ v₂ hu2v2
        calc W₃.card
            ≤ (pairF u₁ v₁ ∪ pairF u₁ v₂ ∪ pairF u₂ v₁ ∪ pairF u₂ v₂).card := Finset.card_le_card hsub4
          _ ≤ (pairF u₁ v₁ ∪ pairF u₁ v₂ ∪ pairF u₂ v₁).card + (pairF u₂ v₂).card := Finset.card_union_le _ _
          _ ≤ (pairF u₁ v₁ ∪ pairF u₁ v₂).card + (pairF u₂ v₁).card + (pairF u₂ v₂).card := by
                linarith [Finset.card_union_le (pairF u₁ v₁ ∪ pairF u₁ v₂) (pairF u₂ v₁)]
          _ ≤ (pairF u₁ v₁).card + (pairF u₁ v₂).card + (pairF u₂ v₁).card + (pairF u₂ v₂).card := by
                linarith [Finset.card_union_le (pairF u₁ v₁) (pairF u₁ v₂)]
          _ ≤ 4 := by omega
      have hD0_le : (D₀.filter (fun f => G.Conflict e f)).card ≤ 9 := by
        have hsum3 : (toOut (G.ends e).1).card + (toOut (G.ends e).2).card ≤ 3 := by
          have hnotv12 : ¬(G.Incident v₁ e ∧ G.Incident v₂ e) := fun h =>
            hv12_adj ((G.adj_iff_exists_incident_ne).mpr ⟨hv12, e, h.1, h.2⟩)
          have hne := G.loopless e
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1U h2U
          rcases h1U with h1 | h1 | h1 | h1 <;> rcases h2U with h2 | h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
          · exact absurd (h1.trans h2.symm) hne
          · exact absurd ⟨Or.inl h1.symm, Or.inr h2.symm⟩ hnotv12
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
          · exact absurd ⟨Or.inr h2.symm, Or.inl h1.symm⟩ hnotv12
          · exact absurd (h1.trans h2.symm) hne
        change (D₀.filter (fun f => G.Conflict e f)).card ≤ (toOut (G.ends e).1).card * 3 + (toOut (G.ends e).2).card * 3 at hconf_base
        omega
      have hD1_le := card_conflicts_union_le G D₀ W₁ e
      have hD2_le := card_conflicts_union_le G (D₀ ∪ W₁) W₂ e
      have hav := card_avail_ge_of_conflicts_le G (D₀ ∪ W₁ ∪ W₂) φ₂ e (by omega : ((D₀ ∪ W₁ ∪ W₂).filter (fun f => G.Conflict e f)).card ≤ 15)
      omega
  obtain ⟨φ₃, hφ₃, _hagree3, _⟩ := G.extend_greedy_deg W₃.card (D₀ ∪ W₁ ∪ W₂) W₃ φ₂ rfl hφ₂ hdisj_D2_W3 hW3_ok
  -- Tier 4: Greedily color W₄ (at most 1 edge u₁u₂; ≤ 6 conflicts in D₀ + ≤ 11 in W₁∪W₂∪W₃ = 17 < 19!)
  have hdisj_D3_W4 : Disjoint (D₀ ∪ W₁ ∪ W₂ ∪ W₃) W₄ := by
    have hW4_sub_Ein : W₄ ⊆ E_in := Finset.filter_subset _ _
    refine Finset.disjoint_union_left.mpr ⟨?_, Finset.sdiff_disjoint⟩
    exact Finset.disjoint_of_subset_right hW4_sub_Ein
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_D0_Ein, hdisj_W1_Ein⟩, hdisj_W2_Ein⟩)
  obtain ⟨φ₄, hφ₄, _, _⟩ := G.extend_greedy_deg W₄.card (D₀ ∪ W₁ ∪ W₂ ∪ W₃) W₄ φ₃ rfl hφ₃ hdisj_D3_W4 (by
    intro e he
    have hdeg_lt : (W₄.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ W₄.card - 1 := by
      have hsub : W₄.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆ W₄.erase e := by
        intro f hf; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).1⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem he])
    have ⟨hEin, ⟨hu1e, hu2e⟩⟩ := Finset.mem_filter.mp he
    have ⟨h1U, h2U⟩ := (Finset.mem_filter.mp hEin).2
    have hconf_base := card_conflicts_internal_edge_le G hΔ U h1U h2U
    have hD0_le : (D₀.filter (fun f => G.Conflict e f)).card ≤ 6 := by
      have hends : ((G.ends e).1 = u₁ ∧ (G.ends e).2 = u₂) ∨ ((G.ends e).1 = u₂ ∧ (G.ends e).2 = u₁) := by
        rcases hu1e with h1 | h1 <;> rcases hu2e with h2 | h2
        · exact absurd (h1.trans h2.symm) hu12
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact absurd (h1.trans h2.symm) hu12
      change (D₀.filter (fun f => G.Conflict e f)).card ≤ (toOut (G.ends e).1).card * 3 + (toOut (G.ends e).2).card * 3 at hconf_base
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hconf_base; omega)
    have hD1_le := card_conflicts_union_le G D₀ W₁ e
    have hD2_le := card_conflicts_union_le G (D₀ ∪ W₁) W₂ e
    have hD3_le := card_conflicts_union_le G (D₀ ∪ W₁ ∪ W₂) W₃ e
    have hav := card_avail_ge_of_conflicts_le G (D₀ ∪ W₁ ∪ W₂ ∪ W₃) φ₃ e
      (by omega : ((D₀ ∪ W₁ ∪ W₂ ∪ W₃).filter (fun f => G.Conflict e f)).card ≤ 17)
    omega)
  -- Finally show D₀ ∪ W₁ ∪ W₂ ∪ W₃ ∪ W₄ = Finset.univ!
  have hall_univ : D₀ ∪ W₁ ∪ W₂ ∪ W₃ ∪ W₄ = Finset.univ := by
    ext e
    simp only [Finset.mem_univ, iff_true]
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · have hEin : e ∈ E_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      by_cases h4 : e ∈ W₄
      · exact Finset.mem_union_right _ h4
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hEin, h4⟩))
    · have hother : G.otherEnd (G.ends e).1 e = (G.ends e).2 := by unfold otherEnd; simp
      have hmem : e ∈ toOut (G.ends e).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hother ▸ h2⟩
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1 | h1 | h1
      · rw [h1] at hmem; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))
      · rw [h1] at hmem; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))
      · rw [h1] at hmem; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))))
      · rw [h1] at hmem; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))))
    · have hother : G.otherEnd (G.ends e).2 e = (G.ends e).1 := by
        unfold otherEnd; simp [G.loopless e]
      have hmem : e ∈ toOut (G.ends e).2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, hother ▸ h1⟩
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 | h2 | h2
      · rw [h2] at hmem; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem)))
      · rw [h2] at hmem; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem)))
      · rw [h2] at hmem; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))))
      · rw [h2] at hmem; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))))
    · have hD0 : e ∈ D₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hD0)))
  exact ⟨φ₄, G.isStrongColoring_of_partial_univ (hall_univ ▸ hφ₄)⟩

/-- **`K_4` Reduction Theorem for all `k ≥ 19` (`Δ ≤ 4`):** Immediate corollary of `diamond_reduction_19`. -/
theorem k4_reduction_19
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ}
    (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4) (hk : 19 ≤ k)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (h_u1u2 : G.Adj u₁ u₂) (h_u1v1 : G.Adj u₁ v₁) (h_u1v2 : G.Adj u₁ v₂)
    (h_u2v1 : G.Adj u₂ v₁) (h_u2v2 : G.Adj u₂ v₂) (_h_v1v2 : G.Adj v₁ v₂)
    (hcol : (G.deleteVertices ({u₁, u₂, v₁, v₂} : Finset V)).HasStrongColoring k) :
    G.HasStrongColoring k :=
  diamond_reduction_19 G hsimp hΔ hk u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
    h_u1u2 h_u1v1 h_u1v2 h_u2v1 h_u2v2 hcol

/-! ### Part 3: Unconditional Induced `K_{3,3}` Reduction at `k = 20` -/

/-- Helper: in a simple graph, two distinct edges cannot join the same pair of distinct vertices. -/
lemma card_edges_between_le_one {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) {a b : V} (hab : a ≠ b) :
    (Finset.univ.filter (fun e : E => G.Incident a e ∧ G.Incident b e)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e₁ h1 e₂ h2
  by_contra hne
  have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp h1).2
  have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp h2).2
  have he1 : G.ends e₁ = (a, b) ∨ G.ends e₁ = (b, a) := by
    rcases h1a with h1a | h1a <;> rcases h1b with h1b | h1b
    · exact absurd (h1a.trans h1b.symm) hab
    · exact Or.inl (Prod.ext h1a.symm h1b.symm)
    · exact Or.inr (Prod.ext h1b.symm h1a.symm)
    · exact absurd (h1a.trans h1b.symm) hab
  have he2 : G.ends e₂ = (a, b) ∨ G.ends e₂ = (b, a) := by
    rcases h2a with h2a | h2a <;> rcases h2b with h2b | h2b
    · exact absurd (h2a.trans h2b.symm) hab
    · exact Or.inl (Prod.ext h2a.symm h2b.symm)
    · exact Or.inr (Prod.ext h2b.symm h2a.symm)
    · exact absurd (h2a.trans h2b.symm) hab
  apply hsimp e₁ e₂
  refine ⟨hne, ?_⟩
  rcases he1 with h1' | h1' <;> rcases he2 with h2' | h2'
  · left; exact h1'.trans h2'.symm
  · right; rw [h1', h2']
  · right; rw [h1', h2']
  · left; exact h1'.trans h2'.symm

/-- Helper: in a simple graph with a partial strong coloring `φ` on `D₀ = G - U`, if two vertices
    `x₁, x₂ ∉ U` are adjacent in `G` and their color sets in `D₀` both have size `≥ 2`, then
    those two color sets CANNOT be equal (they share only `φ(x₁x₂)`). -/
lemma adj_outer_color_sets_ne {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) {k : ℕ} {U : Finset V} {φ : E → Fin k}
    (hsimp : G.IsSimple)
    (hφ : G.IsPartialStrongColoring (Finset.univ.filter (fun e => G.OutsideSet U e)) φ)
    {x₁ x₂ : V} (hx1U : x₁ ∉ U) (hx2U : x₂ ∉ U) (hadj : G.Adj x₁ x₂)
    (hcard : 2 ≤ ((Finset.univ.filter (fun e => G.OutsideSet U e ∧ G.Incident x₁ e)).image φ).card) :
    ((Finset.univ.filter (fun e => G.OutsideSet U e ∧ G.Incident x₁ e)).image φ) ≠
    ((Finset.univ.filter (fun e => G.OutsideSet U e ∧ G.Incident x₂ e)).image φ) := by
  intro heq
  let D₀ := Finset.univ.filter (fun e => G.OutsideSet U e)
  let U1 := (Finset.univ.filter (fun e => G.OutsideSet U e ∧ G.Incident x₁ e)).image φ
  let U2 := (Finset.univ.filter (fun e => G.OutsideSet U e ∧ G.Incident x₂ e)).image φ
  obtain ⟨h, hh1, hh2, hho⟩ := exists_edge_between G hadj
  have hx12 : x₁ ≠ x₂ := fun heq12 => G.otherEnd_ne hh1 (hho.trans heq12.symm)
  have hhO : G.OutsideSet U h := by
    rcases hh1 with h1 | h1
    · refine ⟨h1 ▸ hx1U, ?_⟩
      rcases hh2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hx12
      · exact h2 ▸ hx2U
    · refine ⟨?_, h1 ▸ hx1U⟩
      rcases hh2 with h2 | h2
      · exact h2 ▸ hx2U
      · exact absurd (h1.trans h2.symm) hx12
  have hhD0 : h ∈ D₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhO⟩
  have hcard_er : 1 ≤ (U1.erase (φ h)).card := by
    change 2 ≤ U1.card at hcard
    by_cases hm : φ h ∈ U1
    · rw [Finset.card_erase_of_mem hm]; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  obtain ⟨c, hc_er⟩ := Finset.card_pos.mp (by omega : 0 < (U1.erase (φ h)).card)
  have hc_ne : c ≠ φ h := (Finset.mem_erase.mp hc_er).1
  have hc1 : c ∈ U1 := (Finset.mem_erase.mp hc_er).2
  have hc2 : c ∈ U2 := by dsimp only [U2]; rwa [← heq]
  obtain ⟨g₁, hg₁, hφ1⟩ := Finset.mem_image.mp hc1
  obtain ⟨g₂, hg₂, hφ2⟩ := Finset.mem_image.mp hc2
  have ⟨hg₁O, hg₁i⟩ := (Finset.mem_filter.mp hg₁).2
  have ⟨hg₂O, hg₂i⟩ := (Finset.mem_filter.mp hg₂).2
  have hg1_ne_h : g₁ ≠ h := fun he => hc_ne (by rw [← hφ1, he])
  have hg1_ne_g2 : g₁ ≠ g₂ := by
    intro heq12
    have hg1_x2 : G.Incident x₂ g₁ := heq12 ▸ hg₂i
    have hle := card_edges_between_le_one G hsimp hx12
    have h1m : g₁ ∈ Finset.univ.filter (fun e : E => G.Incident x₁ e ∧ G.Incident x₂ e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁i, hg1_x2⟩
    have h2m : h ∈ Finset.univ.filter (fun e : E => G.Incident x₁ e ∧ G.Incident x₂ e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh1, hh2⟩
    exact hg1_ne_h (Finset.card_le_one.mp hle g₁ h1m h h2m)
  have hconf : G.Conflict g₁ g₂ := ⟨x₁, x₂, hg₁i, hg₂i, Or.inr hadj⟩
  exact hφ g₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁O⟩)
    g₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂O⟩) hg1_ne_g2 hconf (hφ1.trans hφ2.symm)

/--
**Unconditional Induced `K_{3,3}` Reduction at `k = 20` (`Δ ≤ 4`):**
Let `G` be a finite simple graph with `Δ(G) ≤ 4` containing an induced `K_{3,3}` on
`U = {u 0, u 1, u 2, v 0, v 1, v 2}`. (Note: any extra edge inside `{u_i}` or `{v_j}` yields a
`K_4^-`, already reduced for `k ≥ 19` by `diamond_reduction_19`.)
If `G - U` admits a strong `20`-edge-coloring, then `G` admits a strong `20`-edge-coloring.
-/
theorem k33_reduction_20
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E)
    (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (u v : Fin 3 → V)
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (huv_disj : ∀ i j : Fin 3, u i ≠ v j)
    (hadj : ∀ i j : Fin 3, G.Adj (u i) (v j))
    (hno_u : ∀ i j : Fin 3, ¬ G.Adj (u i) (u j))
    (hno_v : ∀ i j : Fin 3, ¬ G.Adj (v i) (v j))
    (hcol : (G.deleteVertices ((Finset.univ.image u) ∪ (Finset.univ.image v))).HasStrongColoring 20) :
    G.HasStrongColoring 20 := by
  let U : Finset V := Finset.univ.image u ∪ Finset.univ.image v
  let D₀ : Finset E := Finset.univ.filter (fun e => G.OutsideSet U e)
  obtain ⟨φ₀, hφ₀⟩ := G.partialColoring_of_deleteVertices U (by omega : 0 < 20) hcol
  let toOut (z : V) : Finset E := Finset.univ.filter (fun g : E => G.Incident z g ∧ G.otherEnd z g ∉ U)
  have huU : ∀ i : Fin 3, u i ∈ U := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
  have hvU : ∀ j : Fin 3, v j ∈ U := fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
  have hU_card : U.card = 6 := by
    have hdisj : Disjoint (Finset.univ.image u) (Finset.univ.image v) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp hx2
      exact huv_disj i j h.symm
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hu_inj, Finset.card_image_of_injective _ hv_inj]
    simp
  have hto_le1 : ∀ z ∈ U, (toOut z).card ≤ 1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
      have h := card_edges_to_outside_le G hΔ U (u i) (Finset.univ.image v)
        Finset.subset_union_right
        (fun w hw => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hadj i j)
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin] at h
      dsimp only [toOut]; omega
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz2
      have h := card_edges_to_outside_le G hΔ U (v j) (Finset.univ.image u)
        Finset.subset_union_left
        (fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact G.adj_symm (hadj i j))
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at h
      dsimp only [toOut]; omega
  let X : Finset E := U.biUnion toOut
  let Y : Finset E := Finset.univ.filter (fun e => (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U)
  have hX_card : X.card ≤ 6 := by
    calc X.card ≤ ∑ z ∈ U, (toOut z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ U, 1 := Finset.sum_le_sum (fun z hz => hto_le1 z hz)
      _ = U.card := by simp
      _ = 6 := hU_card
  have hY_card : Y.card ≤ 9 := by
    let pairF (p : Fin 3 × Fin 3) : Finset E :=
      Finset.univ.filter (fun e : E => G.Incident (u p.1) e ∧ G.Incident (v p.2) e)
    have hsub : Y ⊆ (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion pairF := by
      intro e he
      have ⟨h1U, h2U⟩ := (Finset.mem_filter.mp he).2
      rcases Finset.mem_union.mp h1U with h1u | h1v <;> rcases Finset.mem_union.mp h2U with h2u | h2v
      · obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp h1u
        obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp h2u
        exact absurd ⟨e, Or.inl (Prod.ext hi1.symm hi2.symm)⟩ (hno_u i1 i2)
      · obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp h1u
        obtain ⟨j2, _, hj2⟩ := Finset.mem_image.mp h2v
        exact Finset.mem_biUnion.mpr ⟨(i1, j2), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi1, Or.inr hj2⟩⟩
      · obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp h1v
        obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp h2u
        exact Finset.mem_biUnion.mpr ⟨(i2, j1), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi2, Or.inl hj1⟩⟩
      · obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp h1v
        obtain ⟨j2, _, hj2⟩ := Finset.mem_image.mp h2v
        exact absurd ⟨e, Or.inl (Prod.ext hj1.symm hj2.symm)⟩ (hno_v j1 j2)
    calc Y.card
        ≤ ((Finset.univ : Finset (Fin 3 × Fin 3)).biUnion pairF).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Fin 3 × Fin 3, (pairF p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin 3 × Fin 3, 1 := Finset.sum_le_sum (fun p _ => card_edges_between_le_one G hsimp (huv_disj p.1 p.2))
      _ = 9 := by simp
  have hdisj_D0_XY : Disjoint D₀ (X ∪ Y) := by
    rw [Finset.disjoint_union_right]; constructor
    · rw [Finset.disjoint_left]; intro e hD hX
      obtain ⟨z, hzU, hzt⟩ := Finset.mem_biUnion.mp hX
      have hO := (Finset.mem_filter.mp hD).2
      have hinc := (Finset.mem_filter.mp hzt).2.1
      rcases hinc with rfl | rfl; exact hO.1 hzU; exact hO.2 hzU
    · rw [Finset.disjoint_left]; intro e hD hY
      exact (Finset.mem_filter.mp hD).2.1 (Finset.mem_filter.mp hY).2.1
  have hdisj_X_Y : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro e hX hY
    obtain ⟨z, _, hzt⟩ := Finset.mem_biUnion.mp hX
    have ⟨hi, ho⟩ := (Finset.mem_filter.mp hzt).2
    have hEin := (Finset.mem_filter.mp hY).2
    rcases G.otherEnd_incident hi with h | h; exact ho (h ▸ hEin.1); exact ho (h ▸ hEin.2)
  have hall_univ : D₀ ∪ (X ∪ Y) = Finset.univ := by
    ext e; simp only [Finset.mem_univ, iff_true]
    by_cases h1 : (G.ends e).1 ∈ U <;> by_cases h2 : (G.ends e).2 ∈ U
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
    · have ho : G.otherEnd (G.ends e).1 e = (G.ends e).2 := by unfold otherEnd; simp
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(G.ends e).1, h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ho ▸ h2⟩⟩))
    · have ho : G.otherEnd (G.ends e).2 e = (G.ends e).1 := by unfold otherEnd; simp [G.loopless e]
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(G.ends e).2, h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ho ▸ h1⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  -- Available color lower bounds on X (≥ 8) and Y (≥ 14)
  have hX_conf : ∀ e ∈ X, (D₀.filter (fun f => G.Conflict e f)).card ≤ 12 := by
    intro e he
    obtain ⟨z, hzU, hzt⟩ := Finset.mem_biUnion.mp he
    have ⟨hi, ho⟩ := (Finset.mem_filter.mp hzt).2
    have h := card_conflicts_boundary_edge_le G hΔ U hzU ho hi (G.otherEnd_incident hi)
    have h1 := hto_le1 z hzU
    change (D₀.filter (fun f => G.Conflict e f)).card ≤ 3 * 4 + ((toOut z).card - 1) * 3 at h
    omega
  have hY_conf : ∀ e ∈ Y, (D₀.filter (fun f => G.Conflict e f)).card ≤ 6 := by
    intro e he
    have ⟨h1U, h2U⟩ := (Finset.mem_filter.mp he).2
    have h := card_conflicts_internal_edge_le G hΔ U h1U h2U
    have h1 := hto_le1 _ h1U; have h2 := hto_le1 _ h2U
    change (D₀.filter (fun f => G.Conflict e f)).card ≤ (toOut (G.ends e).1).card * 3 + (toOut (G.ends e).2).card * 3 at h
    omega
  have hX_av : ∀ e ∈ X, 8 ≤ (G.avail D₀ φ₀ e).card := fun e he =>
    card_avail_ge_of_conflicts_le G D₀ φ₀ e (hX_conf e he)
  have hY_av : ∀ e ∈ Y, 14 ≤ (G.avail D₀ φ₀ e).card := fun e he =>
    card_avail_ge_of_conflicts_le G D₀ φ₀ e (hY_conf e he)
  -- Case 1: SDR works directly whenever |X ∪ Y| ≤ |⋃_{e ∈ X ∪ Y} avail(e)|!
  by_cases hSDR : (X ∪ Y).card ≤ ((X ∪ Y).biUnion (G.avail D₀ φ₀)).card
  · obtain ⟨φ', hφ', _⟩ := G.extend_by_sdr hφ₀ hdisj_D0_XY (by
      intro S hS
      by_cases h0 : S.card = 0
      · omega
      by_cases hle8 : S.card ≤ 8
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hav : 8 ≤ (G.avail D₀ φ₀ e).card := by
          rcases Finset.mem_union.mp (hS he) with hX | hY
          · exact hX_av e hX
          · have := hY_av e hY; omega
        exact le_trans (by omega) (Finset.card_le_card (Finset.subset_biUnion_of_mem (G.avail D₀ φ₀) he))
      by_cases hle14 : S.card ≤ 14
      · have hnotX : ¬ S ⊆ X := fun hSX => by have := Finset.card_le_card hSX; omega
        rw [Finset.not_subset] at hnotX
        obtain ⟨e, heS, henotX⟩ := hnotX
        have heY : e ∈ Y := by rcases Finset.mem_union.mp (hS heS) with h | h; exact absurd h henotX; exact h
        have hav := hY_av e heY
        exact le_trans (by omega) (Finset.card_le_card (Finset.subset_biUnion_of_mem (G.avail D₀ φ₀) heS))
      · have hXY_le : (X ∪ Y).card ≤ 15 := le_trans (Finset.card_union_le X Y) (by omega)
        have hSeq : S = X ∪ Y := Finset.eq_of_subset_of_card_le hS (by omega)
        rw [hSeq]; exact hSDR)
    exact ⟨φ', G.isStrongColoring_of_partial_univ (hall_univ ▸ hφ')⟩
  -- Case 2: |(X ∪ Y).biUnion avail| ≤ 14 AND |X ∪ Y| = 15 (so X.card = 6, Y.card = 9)!
  push Not at hSDR
  let L₀ := (X ∪ Y).biUnion (G.avail D₀ φ₀)
  have hXY_card : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hdisj_X_Y
  -- Also L₀.card ≥ 14 (since Y is nonempty: u 0 ~ v 0!)
  obtain ⟨f₁, hf1_u0, hf1_v0, _⟩ := exists_edge_between G (hadj 0 0)
  obtain ⟨f₂, hf2_u1, hf2_v0, _⟩ := exists_edge_between G (hadj 1 0)
  have hf1Y : f₁ ∈ Y := by
    have h12 : (G.ends f₁).1 ∈ U ∧ (G.ends f₁).2 ∈ U := by
      rcases hf1_u0 with h1 | h1 <;> rcases hf1_v0 with h2 | h2
      · exact absurd (h1.trans h2.symm) (huv_disj 0 0)
      · exact ⟨h1 ▸ huU 0, h2 ▸ hvU 0⟩
      · exact ⟨h2 ▸ hvU 0, h1 ▸ huU 0⟩
      · exact absurd (h1.trans h2.symm) (huv_disj 0 0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩
  have hf2Y : f₂ ∈ Y := by
    have h12 : (G.ends f₂).1 ∈ U ∧ (G.ends f₂).2 ∈ U := by
      rcases hf2_u1 with h1 | h1 <;> rcases hf2_v0 with h2 | h2
      · exact absurd (h1.trans h2.symm) (huv_disj 1 0)
      · exact ⟨h1 ▸ huU 1, h2 ▸ hvU 0⟩
      · exact ⟨h2 ▸ hvU 0, h1 ▸ huU 1⟩
      · exact absurd (h1.trans h2.symm) (huv_disj 1 0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩
  have hL0_ge14 : 14 ≤ L₀.card :=
    le_trans (hY_av f₁ hf1Y) (Finset.card_le_card (Finset.subset_biUnion_of_mem (G.avail D₀ φ₀) (Finset.mem_union_right _ hf1Y)))
  have hSDR' : L₀.card < (X ∪ Y).card := hSDR
  have hL0_eq14 : L₀.card = 14 := by omega
  have hX_eq6 : X.card = 6 := by omega
  have hY_eq9 : Y.card = 9 := by omega
  -- Every z ∈ U has (toOut z).card = 1!
  have hto_eq1 : ∀ z ∈ U, (toOut z).card = 1 := by
    intro z hz
    by_contra hne
    have hlt : (toOut z).card < 1 := lt_of_le_of_ne (hto_le1 z hz) hne
    have hsum_lt : (∑ w ∈ U, (toOut w).card) < ∑ _w ∈ U, 1 := by
      apply Finset.sum_lt_sum (fun w hw => hto_le1 w hw) ⟨z, hz, hlt⟩
    simp [hU_card] at hsum_lt
    have hle : X.card ≤ ∑ w ∈ U, (toOut w).card := Finset.card_biUnion_le
    omega
  -- Extract the unique outer edges e₁ at u 0, e₂ at u 1, y₀ at v 0
  obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp (hto_eq1 (u 0) (huU 0))
  obtain ⟨e₂, he₂_eq⟩ := Finset.card_eq_one.mp (hto_eq1 (u 1) (huU 1))
  obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp (hto_eq1 (v 0) (hvU 0))
  have he₁_mem : e₁ ∈ toOut (u 0) := he₁_eq ▸ Finset.mem_singleton_self e₁
  have he₂_mem : e₂ ∈ toOut (u 1) := he₂_eq ▸ Finset.mem_singleton_self e₂
  have hy₀_mem : y₀ ∈ toOut (v 0) := hy₀_eq ▸ Finset.mem_singleton_self y₀
  have ⟨he1_u0, he1_oU⟩ := (Finset.mem_filter.mp he₁_mem).2
  have ⟨he2_u1, he2_oU⟩ := (Finset.mem_filter.mp he₂_mem).2
  have ⟨hy0_v0, hy0_oU⟩ := (Finset.mem_filter.mp hy₀_mem).2
  let x₁ := G.otherEnd (u 0) e₁
  let x₂ := G.otherEnd (u 1) e₂
  let z₀ := G.otherEnd (v 0) y₀
  have hx1_inc : G.Incident x₁ e₁ := G.otherEnd_incident he1_u0
  have hx2_inc : G.Incident x₂ e₂ := G.otherEnd_incident he2_u1
  have hz0_inc : G.Incident z₀ y₀ := G.otherEnd_incident hy0_v0
  -- Color sets in D₀ at x₁, x₂, z₀
  let colAt (w : V) : Finset (Fin 20) :=
    (Finset.univ.filter (fun g : E => G.OutsideSet U g ∧ G.Incident w g)).image φ₀
  -- Show avail D₀ φ₀ f₁ = Finset.univ \ (colAt x₁ ∪ colAt z₀) and similarly for f₂
  have hav_f_eq : ∀ (f : E) (ui vj : V) (e_u e_v : E),
      ui ∈ U → vj ∈ U → G.Incident ui f → G.Incident vj f → ui ≠ vj →
      toOut ui = {e_u} → toOut vj = {e_v} →
      G.avail D₀ φ₀ f = Finset.univ \ (colAt (G.otherEnd ui e_u) ∪ colAt (G.otherEnd vj e_v)) := by
    intro f ui vj e_u e_v huiU hvjU hfi hfj huv htu htv
    have heu_m : e_u ∈ toOut ui := htu ▸ Finset.mem_singleton_self e_u
    have hev_m : e_v ∈ toOut vj := htv ▸ Finset.mem_singleton_self e_v
    have ⟨heu_i, heu_o⟩ := (Finset.mem_filter.mp heu_m).2
    have ⟨hev_i, hev_o⟩ := (Finset.mem_filter.mp hev_m).2
    have hflt_eq : D₀.filter (fun g => G.Conflict f g) =
        Finset.univ.filter (fun g => G.OutsideSet U g ∧ G.Incident (G.otherEnd ui e_u) g) ∪
        Finset.univ.filter (fun g => G.OutsideSet U g ∧ G.Incident (G.otherEnd vj e_v) g) := by
      ext g
      simp only [D₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hgO, hconf⟩
        have hcov := G.conflict_outside_cover U (e := f) g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgO⟩) hconf
        have hends : ((G.ends f).1 = ui ∧ (G.ends f).2 = vj) ∨ ((G.ends f).1 = vj ∧ (G.ends f).2 = ui) := by
          rcases hfi with h1 | h1 <;> rcases hfj with h2 | h2
          · exact absurd (h1.trans h2.symm) huv
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
          · exact absurd (h1.trans h2.symm) huv
        have hN1u := G.N1_eq_empty_of_mem U huiU
        have hN1v := G.N1_eq_empty_of_mem U hvjU
        have hmem_bi : g ∈ (toOut ui).biUnion (fun h => D₀.filter (fun f' => G.Incident (G.otherEnd ui h) f')) ∪
            (toOut vj).biUnion (fun h => D₀.filter (fun f' => G.Incident (G.otherEnd vj h) f')) := by
          rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [h1, h2] at hcov
            rw [hN1u, hN1v, Finset.empty_union, Finset.empty_union] at hcov
            exact hcov
          · simp only [h1, h2] at hcov
            rw [hN1u, hN1v, Finset.empty_union, Finset.empty_union] at hcov
            exact Finset.mem_union.mpr (Finset.mem_union.mp hcov).symm
        rw [htu, htv] at hmem_bi
        rcases Finset.mem_union.mp hmem_bi with hL | hR
        · obtain ⟨h', hh', hflt⟩ := Finset.mem_biUnion.mp hL
          rw [Finset.mem_singleton.mp hh'] at hflt
          left; exact ⟨hgO, (Finset.mem_filter.mp hflt).2⟩
        · obtain ⟨h', hh', hflt⟩ := Finset.mem_biUnion.mp hR
          rw [Finset.mem_singleton.mp hh'] at hflt
          right; exact ⟨hgO, (Finset.mem_filter.mp hflt).2⟩
      · rintro (⟨hgO, hgi⟩ | ⟨hgO, hgi⟩)
        · refine ⟨hgO, ⟨ui, G.otherEnd ui e_u, hfi, hgi, Or.inr ?_⟩⟩
          exact (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne heu_i).symm, e_u, heu_i, G.otherEnd_incident heu_i⟩
        · refine ⟨hgO, ⟨vj, G.otherEnd vj e_v, hfj, hgi, Or.inr ?_⟩⟩
          exact (G.adj_iff_exists_incident_ne).mpr ⟨(G.otherEnd_ne hev_i).symm, e_v, hev_i, G.otherEnd_incident hev_i⟩
    unfold avail
    rw [hflt_eq, Finset.image_union]
  have hf1_av_eq : G.avail D₀ φ₀ f₁ = L₀ :=
    Finset.eq_of_subset_of_card_le
      (Finset.subset_biUnion_of_mem (G.avail D₀ φ₀) (Finset.mem_union_right _ hf1Y))
      (by have := hY_av f₁ hf1Y; omega)
  have hf2_av_eq : G.avail D₀ φ₀ f₂ = L₀ :=
    Finset.eq_of_subset_of_card_le
      (Finset.subset_biUnion_of_mem (G.avail D₀ φ₀) (Finset.mem_union_right _ hf2Y))
      (by have := hY_av f₂ hf2Y; omega)
  have hf1_cols := hav_f_eq f₁ (u 0) (v 0) e₁ y₀ (huU 0) (hvU 0) hf1_u0 hf1_v0 (huv_disj 0 0) he₁_eq hy₀_eq
  have hf2_cols := hav_f_eq f₂ (u 1) (v 0) e₂ y₀ (huU 1) (hvU 0) hf2_u1 hf2_v0 (huv_disj 1 0) he₂_eq hy₀_eq
  -- Therefore colAt x₁ ∪ colAt z₀ = Finset.univ \ L₀ = colAt x₂ ∪ colAt z₀ (size 6)!
  have hcol_le3 : ∀ (w : V) (e_w : E), G.Incident w e_w → ¬ G.OutsideSet U e_w → (colAt w).card ≤ 3 := by
    intro w ew hiw hnotO
    calc (colAt w).card
        ≤ (Finset.univ.filter (fun g : E => G.OutsideSet U g ∧ G.Incident w g)).card := Finset.card_image_le
      _ = (D₀.filter (fun g : E => G.Incident w g)).card := by congr 1; ext g; simp [D₀]
      _ ≤ 4 - 1 := G.card_N1_le U hΔ hiw hnotO
  have he1_notO : ¬ G.OutsideSet U e₁ := fun h => by rcases he1_u0 with h1 | h1; exact h.1 (h1 ▸ huU 0); exact h.2 (h1 ▸ huU 0)
  have he2_notO : ¬ G.OutsideSet U e₂ := fun h => by rcases he2_u1 with h1 | h1; exact h.1 (h1 ▸ huU 1); exact h.2 (h1 ▸ huU 1)
  have hy0_notO : ¬ G.OutsideSet U y₀ := fun h => by rcases hy0_v0 with h1 | h1; exact h.1 (h1 ▸ hvU 0); exact h.2 (h1 ▸ hvU 0)
  have hcx1_le : (colAt x₁).card ≤ 3 := hcol_le3 x₁ e₁ hx1_inc he1_notO
  have hcx2_le : (colAt x₂).card ≤ 3 := hcol_le3 x₂ e₂ hx2_inc he2_notO
  have hcz0_le : (colAt z₀).card ≤ 3 := hcol_le3 z₀ y₀ hz0_inc hy0_notO
  have hunion1 : colAt x₁ ∪ colAt z₀ = Finset.univ \ L₀ := by
    ext c
    have hmem : c ∉ colAt x₁ ∪ colAt z₀ ↔ c ∈ L₀ := by
      have h := Finset.ext_iff.mp (hf1_cols.symm.trans hf1_av_eq) c
      simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using h
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro h hm; exact (hmem.mpr hm) h
    · intro h; by_contra hnot; exact h (hmem.mp hnot)
  have hunion2 : colAt x₂ ∪ colAt z₀ = Finset.univ \ L₀ := by
    ext c
    have hmem : c ∉ colAt x₂ ∪ colAt z₀ ↔ c ∈ L₀ := by
      have h := Finset.ext_iff.mp (hf2_cols.symm.trans hf2_av_eq) c
      simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using h
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro h hm; exact (hmem.mpr hm) h
    · intro h; by_contra hnot; exact h (hmem.mp hnot)
  have hcomp_card : (Finset.univ \ L₀).card = 6 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  have hu1_inter : (colAt x₁ ∩ colAt z₀).card = 0 := by
    have := Finset.card_union_add_card_inter (colAt x₁) (colAt z₀); rw [hunion1, hcomp_card] at this; omega
  have hu2_inter : (colAt x₂ ∩ colAt z₀).card = 0 := by
    have := Finset.card_union_add_card_inter (colAt x₂) (colAt z₀); rw [hunion2, hcomp_card] at this; omega
  have hcx1_eq3 : (colAt x₁).card = 3 := by
    have := Finset.card_union_add_card_inter (colAt x₁) (colAt z₀); rw [hunion1, hcomp_card, hu1_inter] at this; omega
  have hcol_eq : colAt x₁ = colAt x₂ := by
    ext c
    have h1 := Finset.ext_iff.mp (hunion1.trans hunion2.symm) c
    simp only [Finset.mem_union] at h1
    have hnot1 : c ∈ colAt x₁ → c ∉ colAt z₀ := fun hx hz => by
      have : c ∈ colAt x₁ ∩ colAt z₀ := Finset.mem_inter.mpr ⟨hx, hz⟩
      rw [Finset.card_eq_zero.mp hu1_inter] at this; exact absurd this (Finset.notMem_empty _)
    have hnot2 : c ∈ colAt x₂ → c ∉ colAt z₀ := fun hx hz => by
      have : c ∈ colAt x₂ ∩ colAt z₀ := Finset.mem_inter.mpr ⟨hx, hz⟩
      rw [Finset.card_eq_zero.mp hu2_inter] at this; exact absurd this (Finset.notMem_empty _)
    constructor
    · intro hx; rcases h1.mp (Or.inl hx) with h | h; exact h; exact absurd h (hnot1 hx)
    · intro hx; rcases h1.mpr (Or.inl hx) with h | h; exact h; exact absurd h (hnot2 hx)
  -- Hence x₁ ≠ x₂ and ¬ G.Adj x₁ x₂!
  have he1_ne_e2 : e₁ ≠ e₂ := by
    intro h
    have h2 : G.Incident (u 1) e₁ := h ▸ he2_u1
    have hu01 : u 0 ≠ u 1 := fun he => by have := hu_inj he; cases this
    have hother : u 1 = G.otherEnd (u 0) e₁ := G.incident_otherEnd_of_ne he1_u0 h2 hu01.symm
    exact he1_oU (hother ▸ huU 1)
  have hx1_ne_x2 : x₁ ≠ x₂ := by
    intro hx_eq
    let Einc := Finset.univ.filter (fun g : E => G.Incident x₁ g)
    have h1m : e₁ ∈ Einc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_inc⟩
    have h2m : e₂ ∈ Einc.erase e₁ :=
      Finset.mem_erase.mpr ⟨he1_ne_e2.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq ▸ hx2_inc⟩⟩
    have hsub : Finset.univ.filter (fun g : E => G.OutsideSet U g ∧ G.Incident x₁ g) ⊆
        (Einc.erase e₁).erase e₂ := by
      intro g hg
      have ⟨hgO, hgi⟩ := (Finset.mem_filter.mp hg).2
      refine Finset.mem_erase.mpr ⟨fun h => he2_notO (h ▸ hgO),
        Finset.mem_erase.mpr ⟨fun h => he1_notO (h ▸ hgO), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h2m, Finset.card_erase_of_mem h1m] at hle
    have hdeg : Einc.card ≤ 4 := hΔ x₁
    have hci : (colAt x₁).card ≤ (Finset.univ.filter (fun g : E => G.OutsideSet U g ∧ G.Incident x₁ g)).card :=
      Finset.card_image_le
    omega
  have hno_adj_x12 : ¬ G.Adj x₁ x₂ := fun hadj12 =>
    adj_outer_color_sets_ne G hsimp hφ₀ he1_oU he2_oU hadj12
      (by dsimp only [colAt, x₁] at hcx1_eq3; omega) hcol_eq
  -- Hence e₁ and e₂ DO NOT CONFLICT in G!
  have hnconf_e12 : ¬ G.Conflict e₁ e₂ := by
    rintro ⟨a, b, ha, hb, hab⟩
    have hu01 : u 0 ≠ u 1 := fun he => by have := hu_inj he; cases this
    have ha_cases : a = u 0 ∨ a = x₁ := by
      by_cases h : a = u 0; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne he1_u0 ha h)
    have hb_cases : b = u 1 ∨ b = x₂ := by
      by_cases h : b = u 1; exact Or.inl h; exact Or.inr (G.incident_otherEnd_of_ne he2_u1 hb h)
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · rcases hab with h | h; exact hu01 h; exact hno_u 0 1 h
    · rcases hab with h | h
      · exact he2_oU (by dsimp only [x₂] at h; rw [← h]; exact huU 0)
      · obtain ⟨g, hg1, _, hgo⟩ := exists_edge_between G h
        have hg_to : g ∈ toOut (u 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1, hgo ▸ he2_oU⟩
        have hge1 : g = e₁ := Finset.mem_singleton.mp (he₁_eq ▸ hg_to)
        exact hx1_ne_x2 (by dsimp only [x₁]; rw [← hge1, hgo])
    · rcases hab with h | h
      · exact he1_oU (by dsimp only [x₁] at h; rw [h]; exact huU 1)
      · obtain ⟨g, hg1, _, hgo⟩ := exists_edge_between G (G.adj_symm h)
        have hg_to : g ∈ toOut (u 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1, hgo ▸ he1_oU⟩
        have hge2 : g = e₂ := Finset.mem_singleton.mp (he₂_eq ▸ hg_to)
        exact hx1_ne_x2 (Eq.symm (by dsimp only [x₂]; rw [← hge2, hgo]))
    · rcases hab with h | h; exact hx1_ne_x2 h; exact hno_adj_x12 h
  -- Pigeonhole in L₀ (size 14): |avail(e₁)| ≥ 8, |avail(e₂)| ≥ 8 => ∃ c ∈ avail(e₁) ∩ avail(e₂)!
  have he1X : e₁ ∈ X := Finset.mem_biUnion.mpr ⟨u 0, huU 0, he₁_mem⟩
  have he2X : e₂ ∈ X := Finset.mem_biUnion.mpr ⟨u 1, huU 1, he₂_mem⟩
  have hsub1 : G.avail D₀ φ₀ e₁ ⊆ L₀ := Finset.subset_biUnion_of_mem (G.avail D₀ φ₀) (Finset.mem_union_left _ he1X)
  have hsub2 : G.avail D₀ φ₀ e₂ ⊆ L₀ := Finset.subset_biUnion_of_mem (G.avail D₀ φ₀) (Finset.mem_union_left _ he2X)
  have hinter_pos : 0 < (G.avail D₀ φ₀ e₁ ∩ G.avail D₀ φ₀ e₂).card := by
    have hu_le : (G.avail D₀ φ₀ e₁ ∪ G.avail D₀ φ₀ e₂).card ≤ L₀.card :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    have hadd := Finset.card_union_add_card_inter (G.avail D₀ φ₀ e₁) (G.avail D₀ φ₀ e₂)
    have ha1 := hX_av e₁ he1X; have ha2 := hX_av e₂ he2X
    omega
  obtain ⟨c_sh, hc_sh⟩ := Finset.card_pos.mp hinter_pos
  have hc1 := (Finset.mem_inter.mp hc_sh).1
  have hc2 := (Finset.mem_inter.mp hc_sh).2
  -- Color e₁ and e₂ with the SAME color c_sh!
  have he1_notD0 : e₁ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_XY (Finset.mem_union_left _ he1X)
  have he2_notD0 : e₂ ∉ D₀ := Finset.disjoint_right.mp hdisj_D0_XY (Finset.mem_union_left _ he2X)
  have hpair := G.extend_pair_same_color hφ₀ he1_notD0 he2_notD0 he1_ne_e2 hnconf_e12 hc1 hc2
  let φ₁ := Function.update (Function.update φ₀ e₁ c_sh) e₂ c_sh
  let D₁ := insert e₂ (insert e₁ D₀)
  have hφ₁ : G.IsPartialStrongColoring D₁ φ₁ := hpair.1
  -- Color remaining 4 edges X' = (X.erase e₁).erase e₂ greedily!
  let X' := (X.erase e₁).erase e₂
  have he2_er : e₂ ∈ X.erase e₁ := Finset.mem_erase.mpr ⟨he1_ne_e2.symm, he2X⟩
  have hX'_card : X'.card = 4 := by
    dsimp only [X']; rw [Finset.card_erase_of_mem he2_er, Finset.card_erase_of_mem he1X]; omega
  have hdisj_D1_X' : Disjoint D₁ X' := by
    rw [Finset.disjoint_left]; intro f hf1 hfX'
    have hfne2 := (Finset.mem_erase.mp hfX').1
    have hfne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hfX').2).1
    have hfX := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hfX')
    rcases Finset.mem_insert.mp hf1 with rfl | h1'
    · exact hfne2 rfl
    · rcases Finset.mem_insert.mp h1' with rfl | hfD0
      · exact hfne1 rfl
      · exact Finset.disjoint_left.mp hdisj_D0_XY hfD0 (Finset.mem_union_left _ hfX)
  obtain ⟨φ₂, hφ₂, hagree2, _⟩ := G.extend_greedy_deg X'.card D₁ X' φ₁ rfl hφ₁ hdisj_D1_X' (by
    intro e he
    have heX : e ∈ X := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
    have hdeg_lt : (X'.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ 3 := by
      have hsub : X'.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆ X'.erase e :=
        fun f hf => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).1⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem he]; omega)
    have hD1_conf : (D₁.filter (fun f => G.Conflict e f)).card ≤ 14 := by
      have hsub : D₁.filter (fun f => G.Conflict e f) ⊆ (D₀.filter (fun f => G.Conflict e f)) ∪ {e₁, e₂} := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hf1, hcf⟩
        rcases Finset.mem_insert.mp hf1 with rfl | h1'
        · exact Finset.mem_union_right _ (by simp)
        · rcases Finset.mem_insert.mp h1' with rfl | hfD0
          · exact Finset.mem_union_right _ (by simp)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfD0, hcf⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (D₀.filter (fun f => G.Conflict e f)) {e₁, e₂}
      have h3 : ({e₁, e₂} : Finset E).card ≤ 2 := Finset.card_le_two
      have h4 := hX_conf e heX
      omega
    have hav := card_avail_ge_of_conflicts_le G D₁ φ₁ e hD1_conf
    omega)
  have hD1X'_eq : D₁ ∪ X' = D₀ ∪ X := by
    ext f; simp only [D₁, X', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hf2 : f = e₂
    · subst hf2; simp [he2X]
    · by_cases hf1 : f = e₁
      · subst hf1; simp [he1X]
      · simp [hf1, hf2]
  have hφ₂' : G.IsPartialStrongColoring (D₀ ∪ X) φ₂ := hD1X'_eq ▸ hφ₂
  -- Now (X.image φ₂).card ≤ 5 because φ₂ e₁ = φ₂ e₂ = c_sh!
  have hX_img_le5 : (X.image φ₂).card ≤ 5 := by
    have hφ2_e1 : φ₂ e₁ = c_sh := by
      rw [hagree2 e₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self e₁ D₀))]; exact hpair.2.2.1
    have hφ2_e2 : φ₂ e₂ = c_sh := by
      rw [hagree2 e₂ (Finset.mem_insert_self e₂ _)]; exact hpair.2.2.2
    have hsub : X.image φ₂ ⊆ (X.erase e₂).image φ₂ := by
      intro c hc
      obtain ⟨f, hfX, rfl⟩ := Finset.mem_image.mp hc
      by_cases hf2 : f = e₂
      · subst hf2
        exact Finset.mem_image.mpr ⟨e₁, Finset.mem_erase.mpr ⟨he1_ne_e2, he1X⟩, hφ2_e1.trans hφ2_e2.symm⟩
      · exact Finset.mem_image.mpr ⟨f, Finset.mem_erase.mpr ⟨hf2, hfX⟩, rfl⟩
    calc (X.image φ₂).card ≤ ((X.erase e₂).image φ₂).card := Finset.card_le_card hsub
      _ ≤ (X.erase e₂).card := Finset.card_image_le
      _ = 5 := by rw [Finset.card_erase_of_mem he2X]; omega
  -- Color all 9 edges of Y greedily: each e ∈ Y has ≥ 20 - 6 - 5 = 9 > 8 = Y.card - 1 available colors!
  have hdisj_D2_Y : Disjoint (D₀ ∪ X) Y :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right Finset.subset_union_right hdisj_D0_XY, hdisj_X_Y⟩
  obtain ⟨φ₃, hφ₃, _, _⟩ := G.extend_greedy_deg Y.card (D₀ ∪ X) Y φ₂ rfl hφ₂' hdisj_D2_Y (by
    intro e he
    have hdeg_lt : (Y.filter (fun f => f ≠ e ∧ G.Conflict e f)).card ≤ 8 := by
      have hsub : Y.filter (fun f => f ≠ e ∧ G.Conflict e f) ⊆ Y.erase e :=
        fun f hf => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).1⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem he]; omega)
    have hused_le11 : (((D₀ ∪ X).filter (fun f => G.Conflict e f)).image φ₂).card ≤ 11 := by
      have hsub : ((D₀ ∪ X).filter (fun f => G.Conflict e f)).image φ₂ ⊆
          (D₀.filter (fun f => G.Conflict e f)).image φ₂ ∪ X.image φ₂ := by
        intro c hc
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
        rcases Finset.mem_filter.mp hf with ⟨hDX, hcf⟩
        rcases Finset.mem_union.mp hDX with hD0 | hX
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ₂ (Finset.mem_filter.mpr ⟨hD0, hcf⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂ hX)
      calc _ ≤ ((D₀.filter (fun f => G.Conflict e f)).image φ₂ ∪ X.image φ₂).card := Finset.card_le_card hsub
        _ ≤ ((D₀.filter (fun f => G.Conflict e f)).image φ₂).card + (X.image φ₂).card := Finset.card_union_le _ _
        _ ≤ (D₀.filter (fun f => G.Conflict e f)).card + (X.image φ₂).card :=
            Nat.add_le_add Finset.card_image_le (le_refl _)
        _ ≤ 6 + 5 := Nat.add_le_add (hY_conf e he) hX_img_le5
    have hav_ge9 : 9 ≤ (G.avail (D₀ ∪ X) φ₂ e).card := by
      unfold avail
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    omega)
  have hfinal_univ : D₀ ∪ X ∪ Y = Finset.univ := by rw [Finset.union_assoc]; exact hall_univ
  exact ⟨φ₃, G.isStrongColoring_of_partial_univ (hfinal_univ ▸ hφ₃)⟩

end ErdosProof
