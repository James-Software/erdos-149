/-
  Formally Verified Local Sparsity, Conflict-Degree, Matching-Clique, and Minimum-Order Bounds
  for Minimal Counterexamples to Erdős Problem #149 (`Δ(G) ≤ 4, k = 20`):

  1. `closed_tri_edge_nbhd_edges_le_seven` & `closed_edge_nbhd_edges_le_ten`:
     In any simple graph `G` with `Δ(G) ≤ 4` that is diamond-free, `K_{2,3}`-free, bowtie-free,
     and house-free, every edge `e = (u, v)` satisfies
       `|E(G[N_G[u] ∪ N_G[v]])| ≤ 10` (and `≤ 7` if `e` lies in a triangle).
     Both bounds are tight (`10` on `C₁₂(2, 3)` and minimal-counterexample candidates; `7` on
     any triangle edge in a 4-regular candidate).
  2. `minimal_counterexample_closed_edge_nbhd_le_ten` &
     `minimal_counterexample_closed_tri_edge_nbhd_le_seven`:
     Unconditional minimal-counterexample wrappers at `Δ ≤ 4, k = 20`.
  3. `triangle_edge_conflict_deg_le_twenty`:
     Every edge lying in a triangle of a `Δ(G) ≤ 4` graph has at most `20` conflicting edges
     (compared to `24` for a general edge — sharp to within `1` of the `k = 20` greedy threshold).
  4. `minimal_counterexample_triangle_card_ge_15`:
     Every minimal counterexample to `χ'_s(G) ≤ 20` (`Δ(G) ≤ 4`, WITHOUT assuming 4-regularity)
     that contains a triangle satisfies `|V(G)| ≥ 15`.
  5. `strong_clique_matching_le_seven`:
     Every strong clique `K ⊆ E(G)` forming a matching (`d_K(v) ≤ 1` for all `v`) in a `Δ ≤ 4`
     graph satisfies `|K| ≤ 7`.
-/

import ErdosProof.HouseDumbbellC3C4

open Finset BigOperators

namespace ErdosProof

open LooplessMultigraph

/-! ### Part 1: Closed Edge-Neighborhood Sparsity (`|E(G[N[u] ∪ N[v]])| ≤ 10`, `≤ 7` on Triangles) -/

section EdgeNbhdSparsity

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- In a simple graph, the number of neighbors of `u` equals `G.degree u`. -/
lemma card_adj_le_degree (G : LooplessMultigraph V E) (u : V) :
    (Finset.univ.filter (fun x : V => G.Adj u x)).card ≤ G.degree u := by
  unfold degree
  -- Map each edge `f` incident to `u` to `G.otherEnd u f`; this surjects onto `{x | G.Adj u x}`!
  have hsub : Finset.univ.filter (fun x : V => G.Adj u x) ⊆
      (Finset.univ.filter (fun f : E => G.Incident u f)).image (fun f => G.otherEnd u f) := by
    intro x hx
    have hadj : G.Adj u x := (Finset.mem_filter.mp hx).2
    obtain ⟨f, hfu, _, hfo⟩ := exists_edge_between G hadj
    exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩, hfo⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Helper: adjacent vertices in a loopless multigraph are distinct. -/
lemma adj_ne_of_adj (G : LooplessMultigraph V E) {x y : V} (h : G.Adj x y) : x ≠ y := by
  rcases h with ⟨e, he | he⟩
  · have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he
    have hl := G.loopless e; rw [h1, h2] at hl; exact hl
  · have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he
    have hl := G.loopless e; rw [h1, h2] at hl; exact hl.symm

/-- Helper: `Incident` characterization in terms of `ends`. -/
lemma incident_iff_ends_mem (G : LooplessMultigraph V E) (x : V) (f : E) :
    G.Incident x f ↔ x = (G.ends f).1 ∨ x = (G.ends f).2 := by
  unfold Incident; rfl

/--
**Closed Triangle-Edge Neighborhood Sparsity (`Δ ≤ 4`, Tight):**
If `G` is a simple graph with `Δ(G) ≤ 4` that is diamond-free, bowtie-free, and house-free,
and `e₀ = (u, v)` lies in a triangle `u - v - w`, then at most `7` edges of `G` have both
endpoints in `N_G[u] ∪ N_G[v]`.
-/
theorem closed_tri_edge_nbhd_edges_le_seven
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hNoDiam : ∀ a b c d : V,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → False)
    (hNoBowtie : ∀ v u₁ u₂ w₁ w₂ : V,
      v ≠ u₁ → v ≠ u₂ → v ≠ w₁ → v ≠ w₂ →
      u₁ ≠ u₂ → u₁ ≠ w₁ → u₁ ≠ w₂ → u₂ ≠ w₁ → u₂ ≠ w₂ → w₁ ≠ w₂ →
      G.Adj v u₁ → G.Adj v u₂ → G.Adj u₁ u₂ → G.Adj v w₁ → G.Adj v w₂ → G.Adj w₁ w₂ → False)
    (hNoHouse : ∀ u₁ u₂ u₃ w₁ w₂ : V,
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₁ ≠ w₁ → u₁ ≠ w₂ →
      u₂ ≠ u₃ → u₂ ≠ w₁ → u₂ ≠ w₂ → u₃ ≠ w₁ → u₃ ≠ w₂ → w₁ ≠ w₂ →
      G.Adj u₁ u₂ → G.Adj u₁ u₃ → G.Adj u₂ u₃ → G.Adj u₂ w₁ → G.Adj u₃ w₂ → G.Adj w₁ w₂ → False)
    (e₀ : E) (w : V)
    (huw : G.Adj (G.ends e₀).1 w) (hvw : G.Adj (G.ends e₀).2 w) :
    let u := (G.ends e₀).1
    let v := (G.ends e₀).2
    let C : Finset V := {u, v} ∪ Finset.univ.filter (fun x => G.Adj u x) ∪ Finset.univ.filter (fun x => G.Adj v x)
    (Finset.univ.filter (fun f : E => (G.ends f).1 ∈ C ∧ (G.ends f).2 ∈ C)).card ≤ 7 := by
  intro u v C
  have huv : u ≠ v := G.loopless e₀
  have h_uv : G.Adj u v := ⟨e₀, Or.inl rfl⟩
  have hwu : w ≠ u := (adj_ne_of_adj G huw).symm
  have hwv : w ≠ v := (adj_ne_of_adj G hvw).symm
  -- Show EVERY edge `f` with both endpoints in `C` must be incident to `u` or `v`!
  have hsub : Finset.univ.filter (fun f : E => (G.ends f).1 ∈ C ∧ (G.ends f).2 ∈ C) ⊆
      Finset.univ.filter (fun f : E => G.Incident u f) ∪ Finset.univ.filter (fun f : E => G.Incident v f) := by
    intro f hf
    have ⟨hxC, hyC⟩ := (Finset.mem_filter.mp hf).2
    set x := (G.ends f).1
    set y := (G.ends f).2
    have hxy : x ≠ y := G.loopless f
    have h_xy : G.Adj x y := ⟨f, Or.inl rfl⟩
    by_cases hxu : x = u
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hxu.symm⟩)
    by_cases hxv : x = v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hxv.symm⟩)
    by_cases hyu : y = u
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hyu.symm⟩)
    by_cases hyv : y = v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hyv.symm⟩)
    -- Neither x nor y is u or v, so both x, y ∈ N(u) ∪ N(v)
    have hxN : G.Adj u x ∨ G.Adj v x := by
      simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hxC
      rcases hxC with ((h | h) | h) | h
      · exact absurd h hxu
      · exact absurd h hxv
      · exact Or.inl h
      · exact Or.inr h
    have hyN : G.Adj u y ∨ G.Adj v y := by
      simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hyC
      rcases hyC with ((h | h) | h) | h
      · exact absurd h hyu
      · exact absurd h hyv
      · exact Or.inl h
      · exact Or.inr h
    exfalso
    -- Case split on whether x = w or y = w
    by_cases hxw : x = w
    · rcases hyN with huy | hvy
      · exact hNoDiam u w v y hwu.symm huv (Ne.symm hyu) hwv (hxw ▸ hxy) (Ne.symm hyv) huw h_uv huy (G.adj_symm hvw) (hxw ▸ h_xy)
      · exact hNoDiam v w u y hwv.symm huv.symm (Ne.symm hyv) hwu (hxw ▸ hxy) (Ne.symm hyu) hvw (G.adj_symm h_uv) hvy (G.adj_symm huw) (hxw ▸ h_xy)
    by_cases hyw : y = w
    · rcases hxN with hux | hvx
      · exact hNoDiam u w v x hwu.symm huv (Ne.symm hxu) hwv (hyw ▸ hxy.symm) (Ne.symm hxv) huw h_uv hux (G.adj_symm hvw) (hyw ▸ G.adj_symm h_xy)
      · exact hNoDiam v w u x hwv.symm huv.symm (Ne.symm hxv) hwu (hyw ▸ hxy.symm) (Ne.symm hxu) hvw (G.adj_symm h_uv) hvx (G.adj_symm huw) (hyw ▸ G.adj_symm h_xy)
    -- Now x, y, u, v, w are 5 pairwise distinct vertices!
    rcases hxN with hux | hvx <;> rcases hyN with huy | hvy
    · exact hNoBowtie u v w x y huv hwu.symm (Ne.symm hxu) (Ne.symm hyu) hwv.symm (Ne.symm hxv) (Ne.symm hyv) (Ne.symm hxw) (Ne.symm hyw) hxy
        h_uv huw hvw hux huy h_xy
    · exact hNoHouse w u v x y hwu hwv (Ne.symm hxw) (Ne.symm hyw) huv (Ne.symm hxu) (Ne.symm hyu) (Ne.symm hxv) (Ne.symm hyv) hxy
        (G.adj_symm huw) (G.adj_symm hvw) h_uv hux hvy h_xy
    · exact hNoHouse w v u x y hwv hwu (Ne.symm hxw) (Ne.symm hyw) huv.symm (Ne.symm hxv) (Ne.symm hyv) (Ne.symm hxu) (Ne.symm hyu) hxy
        (G.adj_symm hvw) (G.adj_symm huw) (G.adj_symm h_uv) hvx huy h_xy
    · exact hNoBowtie v u w x y huv.symm hwv.symm (Ne.symm hxv) (Ne.symm hyv) hwu.symm (Ne.symm hxu) (Ne.symm hyu) (Ne.symm hxw) (Ne.symm hyw) hxy
        (G.adj_symm h_uv) hvw huw hvx hvy h_xy
  -- Bound `|(Inc u) ∪ (Inc v)| ≤ deg(u) + deg(v) - 1 ≤ 7` since `e₀ ∈ Inc u ∩ Inc v`!
  have he0_u : e₀ ∈ Finset.univ.filter (fun f : E => G.Incident u f) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have he0_v : e₀ ∈ Finset.univ.filter (fun f : E => G.Incident v f) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
  have hinter : 1 ≤ (Finset.univ.filter (fun f : E => G.Incident u f) ∩
      Finset.univ.filter (fun f : E => G.Incident v f)).card :=
    Finset.card_pos.mpr ⟨e₀, Finset.mem_inter.mpr ⟨he0_u, he0_v⟩⟩
  have hcu := Finset.card_union_add_card_inter
    (Finset.univ.filter (fun f : E => G.Incident u f))
    (Finset.univ.filter (fun f : E => G.Incident v f))
  have h1 := Finset.card_le_card hsub
  have hdu : (Finset.univ.filter (fun f : E => G.Incident u f)).card ≤ 4 := hΔ u
  have hdv : (Finset.univ.filter (fun f : E => G.Incident v f)).card ≤ 4 := hΔ v
  omega

/--
**Closed Edge-Neighborhood Sparsity (`Δ ≤ 4`, Tight):**
In any simple graph `G` with `Δ(G) ≤ 4` that is diamond-free, `K_{2,3}`-free, bowtie-free,
and house-free, for EVERY edge `e₀ = (u, v)`, at most `10` edges of `G` have both endpoints
in `N_G[u] ∪ N_G[v]`.
-/
theorem closed_edge_nbhd_edges_le_ten
    (G : LooplessMultigraph V E) (hsimp : G.IsSimple) (hΔ : G.MaxDegreeLe 4)
    (hNoDiam : ∀ a b c d : V,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → False)
    (hNoK23 : ∀ a₁ a₂ b₁ b₂ b₃ : V,
      a₁ ≠ a₂ → a₁ ≠ b₁ → a₁ ≠ b₂ → a₁ ≠ b₃ →
      a₂ ≠ b₁ → a₂ ≠ b₂ → a₂ ≠ b₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      G.Adj a₁ b₁ → G.Adj a₁ b₂ → G.Adj a₁ b₃ →
      G.Adj a₂ b₁ → G.Adj a₂ b₂ → G.Adj a₂ b₃ → False)
    (hNoBowtie : ∀ v u₁ u₂ w₁ w₂ : V,
      v ≠ u₁ → v ≠ u₂ → v ≠ w₁ → v ≠ w₂ →
      u₁ ≠ u₂ → u₁ ≠ w₁ → u₁ ≠ w₂ → u₂ ≠ w₁ → u₂ ≠ w₂ → w₁ ≠ w₂ →
      G.Adj v u₁ → G.Adj v u₂ → G.Adj u₁ u₂ → G.Adj v w₁ → G.Adj v w₂ → G.Adj w₁ w₂ → False)
    (hNoHouse : ∀ u₁ u₂ u₃ w₁ w₂ : V,
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₁ ≠ w₁ → u₁ ≠ w₂ →
      u₂ ≠ u₃ → u₂ ≠ w₁ → u₂ ≠ w₂ → u₃ ≠ w₁ → u₃ ≠ w₂ → w₁ ≠ w₂ →
      G.Adj u₁ u₂ → G.Adj u₁ u₃ → G.Adj u₂ u₃ → G.Adj u₂ w₁ → G.Adj u₃ w₂ → G.Adj w₁ w₂ → False)
    (e₀ : E) :
    let u := (G.ends e₀).1
    let v := (G.ends e₀).2
    let C : Finset V := {u, v} ∪ Finset.univ.filter (fun x => G.Adj u x) ∪ Finset.univ.filter (fun x => G.Adj v x)
    (Finset.univ.filter (fun f : E => (G.ends f).1 ∈ C ∧ (G.ends f).2 ∈ C)).card ≤ 10 := by
  intro u v C
  have huv : u ≠ v := G.loopless e₀
  have h_uv : G.Adj u v := ⟨e₀, Or.inl rfl⟩
  -- Case 1: `u, v` have a common neighbor `w` => bound `≤ 7 ≤ 10`!
  by_cases htri : ∃ w : V, G.Adj u w ∧ G.Adj v w
  · obtain ⟨w, huw, hvw⟩ := htri
    exact le_trans (closed_tri_edge_nbhd_edges_le_seven G hΔ hNoDiam hNoBowtie hNoHouse e₀ w huw hvw) (by omega)
  -- Case 2: `u, v` have NO common neighbor!
  push Not at htri
  let A : Finset V := (Finset.univ.filter (fun x => G.Adj u x)).erase v
  let B : Finset V := (Finset.univ.filter (fun x => G.Adj v x)).erase u
  have hv_Nu : v ∈ Finset.univ.filter (fun x => G.Adj u x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_uv⟩
  have hu_Nv : u ∈ Finset.univ.filter (fun x => G.Adj v x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm h_uv⟩
  have hA_card : A.card ≤ 3 := by
    dsimp [A]; rw [Finset.card_erase_of_mem hv_Nu]
    have := card_adj_le_degree G u; have := hΔ u; omega
  have hB_card : B.card ≤ 3 := by
    dsimp [B]; rw [Finset.card_erase_of_mem hu_Nv]
    have := card_adj_le_degree G v; have := hΔ v; omega
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    exact htri x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxA)).2
                 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxB)).2
  have hA_ne : ∀ a ∈ A, a ≠ u ∧ a ≠ v := fun a ha => by
    have ⟨hne, hf⟩ := Finset.mem_erase.mp ha
    exact ⟨(adj_ne_of_adj G (Finset.mem_filter.mp hf).2).symm, hne⟩
  have hB_ne : ∀ b ∈ B, b ≠ u ∧ b ≠ v := fun b hb => by
    have ⟨hne, hf⟩ := Finset.mem_erase.mp hb
    exact ⟨hne, (adj_ne_of_adj G (Finset.mem_filter.mp hf).2).symm⟩
  let EC := Finset.univ.filter (fun f : E => (G.ends f).1 ∈ C ∧ (G.ends f).2 ∈ C)
  let E_uv := Finset.univ.filter (fun f : E => G.Incident u f) ∪ Finset.univ.filter (fun f : E => G.Incident v f)
  let E_AA := Finset.univ.filter (fun f : E => (G.ends f).1 ∈ A ∧ (G.ends f).2 ∈ A)
  let E_BB := Finset.univ.filter (fun f : E => (G.ends f).1 ∈ B ∧ (G.ends f).2 ∈ B)
  let E_AB := Finset.univ.filter (fun f : E => ((G.ends f).1 ∈ A ∧ (G.ends f).2 ∈ B) ∨ ((G.ends f).1 ∈ B ∧ (G.ends f).2 ∈ A))
  have hEC_sub : EC ⊆ E_uv ∪ (E_AA ∪ E_BB ∪ E_AB) := by
    intro f hf
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2
    by_cases hu1 : (G.ends f).1 = u
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu1.symm⟩))
    by_cases hv1 : (G.ends f).1 = v
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv1.symm⟩))
    by_cases hu2 : (G.ends f).2 = u
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hu2.symm⟩))
    by_cases hv2 : (G.ends f).2 = v
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv2.symm⟩))
    have h1AB : (G.ends f).1 ∈ A ∨ (G.ends f).1 ∈ B := by
      simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      rcases h1 with ((h | h) | h) | h
      · exact absurd h hu1
      · exact absurd h hv1
      · exact Or.inl (Finset.mem_erase.mpr ⟨hv1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
      · exact Or.inr (Finset.mem_erase.mpr ⟨hu1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    have h2AB : (G.ends f).2 ∈ A ∨ (G.ends f).2 ∈ B := by
      simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ((h | h) | h) | h
      · exact absurd h hu2
      · exact absurd h hv2
      · exact Or.inl (Finset.mem_erase.mpr ⟨hv2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
      · exact Or.inr (Finset.mem_erase.mpr ⟨hu2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    refine Finset.mem_union_right _ ?_
    rcases h1AB with h1A | h1B <;> rcases h2AB with h2A | h2B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1A, h2A⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h1A, h2B⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h1B, h2A⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1B, h2B⟩))
  -- Bound 1: `|E_uv| ≤ 7`
  have hEuv_le : E_uv.card ≤ 7 := by
    have he0_u : e₀ ∈ Finset.univ.filter (fun f : E => G.Incident u f) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have he0_v : e₀ ∈ Finset.univ.filter (fun f : E => G.Incident v f) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
    have hinter : 1 ≤ (Finset.univ.filter (fun f : E => G.Incident u f) ∩
        Finset.univ.filter (fun f : E => G.Incident v f)).card :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_inter.mpr ⟨he0_u, he0_v⟩⟩
    have hcu := Finset.card_union_add_card_inter
      (Finset.univ.filter (fun f : E => G.Incident u f))
      (Finset.univ.filter (fun f : E => G.Incident v f))
    have hdu : (Finset.univ.filter (fun f : E => G.Incident u f)).card ≤ 4 := hΔ u
    have hdv : (Finset.univ.filter (fun f : E => G.Incident v f)).card ≤ 4 := hΔ v
    dsimp only [E_uv]; omega
  -- Bound 2: `|E_AA| ≤ 1` and `|E_BB| ≤ 1` (since `|A|, |B| ≤ 3` and diamond-free!)
  have hEAA_le : E_AA.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro f₁ hf₁ f₂ hf₂
    by_contra hne
    have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hf₁).2
    have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hf₂).2
    set x₁ := (G.ends f₁).1; set y₁ := (G.ends f₁).2
    set x₂ := (G.ends f₂).1; set y₂ := (G.ends f₂).2
    have hxy1 : x₁ ≠ y₁ := G.loopless f₁
    have hxy2 : x₂ ≠ y₂ := G.loopless f₂
    have h_f1 : G.Adj x₁ y₁ := ⟨f₁, Or.inl rfl⟩
    have h_f2 : G.Adj x₂ y₂ := ⟨f₂, Or.inl rfl⟩
    -- Since `f₁ ≠ f₂` and `G` is simple, `{x₁, y₁} ≠ {x₂, y₂}`. Since `|A| ≤ 3`, they must share exactly one vertex!
    have hshare : x₁ = x₂ ∨ x₁ = y₂ ∨ y₁ = x₂ ∨ y₁ = y₂ := by
      by_contra hdisj
      push Not at hdisj
      have hsub4 : ({x₁, y₁, x₂, y₂} : Finset V) ⊆ A := by
        intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({x₁, y₁, x₂, y₂} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy2]
        · simp [hdisj.2.2.1, hdisj.2.2.2]
        · simp [hxy1, hdisj.1, hdisj.2.1]
      have := Finset.card_le_card hsub4; omega
    -- In all 4 sharing cases, we get a diamond `{u, shared, other1, other2}`!
    have kill_diam : ∀ c a b : V, c ∈ A → a ∈ A → b ∈ A → c ≠ a → c ≠ b → a ≠ b →
        G.Adj c a → G.Adj c b → False := fun c a b hc ha hb hca hcb hab h_ca h_cb =>
      hNoDiam u c a b (hA_ne c hc).1.symm (hA_ne a ha).1.symm (hA_ne b hb).1.symm hca hcb hab
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2 h_ca h_cb
    rcases hshare with heq | heq | heq | heq
    · have hny : y₁ ≠ y₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hxy1 (Or.inl rfl) (Or.inr rfl) (Or.inl heq) (Or.inr h))
      exact kill_diam x₁ y₁ y₂ h1a h1b h2b hxy1 (heq ▸ hxy2) hny h_f1 (heq ▸ h_f2)
    · have hny : y₁ ≠ x₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hxy1 (Or.inl rfl) (Or.inr rfl) (Or.inr heq) (Or.inl h))
      exact kill_diam x₁ y₁ x₂ h1a h1b h2a hxy1 (heq ▸ hxy2.symm) hny h_f1 (heq ▸ G.adj_symm h_f2)
    · have hnx : x₁ ≠ y₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hxy1 (Or.inl rfl) (Or.inr rfl) (Or.inr h) (Or.inl heq))
      exact kill_diam y₁ x₁ y₂ h1b h1a h2b hxy1.symm (heq ▸ hxy2) hnx (G.adj_symm h_f1) (heq ▸ h_f2)
    · have hnx : x₁ ≠ x₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hxy1 (Or.inl rfl) (Or.inr rfl) (Or.inl h) (Or.inr heq))
      exact kill_diam y₁ x₁ x₂ h1b h1a h2a hxy1.symm (heq ▸ hxy2.symm) hnx (G.adj_symm h_f1) (heq ▸ G.adj_symm h_f2)
  have hEBB_le : E_BB.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro f₁ hf₁ f₂ hf₂
    by_contra hne
    have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hf₁).2
    have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hf₂).2
    set x₁ := (G.ends f₁).1; set y₁ := (G.ends f₁).2
    set x₂ := (G.ends f₂).1; set y₂ := (G.ends f₂).2
    have hxy1 : x₁ ≠ y₁ := G.loopless f₁
    have hxy2 : x₂ ≠ y₂ := G.loopless f₂
    have h_f1 : G.Adj x₁ y₁ := ⟨f₁, Or.inl rfl⟩
    have h_f2 : G.Adj x₂ y₂ := ⟨f₂, Or.inl rfl⟩
    have hshare : x₁ = x₂ ∨ x₁ = y₂ ∨ y₁ = x₂ ∨ y₁ = y₂ := by
      by_contra hdisj; push Not at hdisj
      have hsub4 : ({x₁, y₁, x₂, y₂} : Finset V) ⊆ B := by
        intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({x₁, y₁, x₂, y₂} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy2]
        · simp [hdisj.2.2.1, hdisj.2.2.2]
        · simp [hxy1, hdisj.1, hdisj.2.1]
      have := Finset.card_le_card hsub4; omega
    have kill_diam : ∀ c a b : V, c ∈ B → a ∈ B → b ∈ B → c ≠ a → c ≠ b → a ≠ b →
        G.Adj c a → G.Adj c b → False := fun c a b hc ha hb hca hcb hab h_ca h_cb =>
      hNoDiam v c a b (hB_ne c hc).2.symm (hB_ne a ha).2.symm (hB_ne b hb).2.symm hca hcb hab
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2 h_ca h_cb
    rcases hshare with heq | heq | heq | heq
    · have hny : y₁ ≠ y₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hxy1 (Or.inl rfl) (Or.inr rfl) (Or.inl heq) (Or.inr h))
      exact kill_diam x₁ y₁ y₂ h1a h1b h2b hxy1 (heq ▸ hxy2) hny h_f1 (heq ▸ h_f2)
    · have hny : y₁ ≠ x₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hxy1 (Or.inl rfl) (Or.inr rfl) (Or.inr heq) (Or.inl h))
      exact kill_diam x₁ y₁ x₂ h1a h1b h2a hxy1 (heq ▸ hxy2.symm) hny h_f1 (heq ▸ G.adj_symm h_f2)
    · have hnx : x₁ ≠ y₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hxy1 (Or.inl rfl) (Or.inr rfl) (Or.inr h) (Or.inl heq))
      exact kill_diam y₁ x₁ y₂ h1b h1a h2b hxy1.symm (heq ▸ hxy2) hnx (G.adj_symm h_f1) (heq ▸ h_f2)
    · have hnx : x₁ ≠ x₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hxy1 (Or.inl rfl) (Or.inr rfl) (Or.inl h) (Or.inr heq))
      exact kill_diam y₁ x₁ x₂ h1b h1a h2a hxy1.symm (heq ▸ hxy2.symm) hnx (G.adj_symm h_f1) (heq ▸ G.adj_symm h_f2)
  -- Bound 3: `E_AB` is a matching between `A` and `B` (by `K_{2,3}`-free)!
  let endA (f : E) : V := if (G.ends f).1 ∈ A then (G.ends f).1 else (G.ends f).2
  let endB (f : E) : V := if (G.ends f).1 ∈ B then (G.ends f).1 else (G.ends f).2
  have hendA_mem : ∀ f ∈ E_AB, endA f ∈ A ∧ endB f ∈ B ∧ G.Adj (endA f) (endB f) ∧
      G.Incident (endA f) f ∧ G.Incident (endB f) f := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨h1A, h2B⟩ | ⟨h1B, h2A⟩
    · have h1nB : (G.ends f).1 ∉ B := Finset.disjoint_left.mp hAB_disj h1A
      simp only [endA, endB, h1A, h1nB, ↓reduceIte]
      exact ⟨trivial, h2B, ⟨f, Or.inl rfl⟩, Or.inl rfl, Or.inr rfl⟩
    · have h1nA : (G.ends f).1 ∉ A := Finset.disjoint_right.mp hAB_disj h1B
      simp only [endA, endB, h1B, h1nA, ↓reduceIte]
      exact ⟨h2A, trivial, ⟨f, Or.inr rfl⟩, Or.inr rfl, Or.inl rfl⟩
  have hendA_inj : Set.InjOn endA E_AB := by
    intro f₁ hf₁ f₂ hf₂ heq
    by_contra hne
    obtain ⟨ha1, hb1, hadj1, hinc1a, hinc1b⟩ := hendA_mem f₁ hf₁
    obtain ⟨ha2, hb2, hadj2, hinc2a, hinc2b⟩ := hendA_mem f₂ hf₂
    set a := endA f₁; set b₁ := endB f₁; set b₂ := endB f₂
    have hab1 : a ≠ b₁ := fun h => Finset.disjoint_left.mp hAB_disj ha1 (h ▸ hb1)
    have hb12 : b₁ ≠ b₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hab1 hinc1a hinc1b (heq ▸ hinc2a) (h ▸ hinc2b))
    -- `K_{2,3}` with `{a, v}` on one side and `{u, b₁, b₂}` on the other!
    exact hNoK23 a v u b₁ b₂ (hA_ne a ha1).2 (hA_ne a ha1).1 hab1 (fun h => Finset.disjoint_left.mp hAB_disj ha1 (h ▸ hb2))
      huv.symm (hB_ne b₁ hb1).2.symm (hB_ne b₂ hb2).2.symm (hB_ne b₁ hb1).1.symm (hB_ne b₂ hb2).1.symm hb12
      (G.adj_symm (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1)).2) hadj1 (heq ▸ hadj2)
      (G.adj_symm h_uv) (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb1)).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2)).2
  have hendB_inj : Set.InjOn endB E_AB := by
    intro f₁ hf₁ f₂ hf₂ heq
    by_contra hne
    obtain ⟨ha1, hb1, hadj1, hinc1a, hinc1b⟩ := hendA_mem f₁ hf₁
    obtain ⟨ha2, hb2, hadj2, hinc2a, hinc2b⟩ := hendA_mem f₂ hf₂
    set b := endB f₁; set a₁ := endA f₁; set a₂ := endA f₂
    have hab1 : a₁ ≠ b := fun h => Finset.disjoint_left.mp hAB_disj ha1 (h ▸ hb1)
    have ha12 : a₁ ≠ a₂ := fun h => hne (simple_eq_of_incident_both' G hsimp hab1 hinc1a hinc1b (h ▸ hinc2a) (heq ▸ hinc2b))
    -- `K_{2,3}` with `{b, u}` on one side and `{v, a₁, a₂}` on the other!
    exact hNoK23 b u v a₁ a₂ (hB_ne b hb1).1 (hB_ne b hb1).2 hab1.symm (fun h => Finset.disjoint_left.mp hAB_disj ha2 (h ▸ hb1))
      huv (hA_ne a₁ ha1).1.symm (hA_ne a₂ ha2).1.symm (hA_ne a₁ ha1).2.symm (hA_ne a₂ ha2).2.symm ha12
      (G.adj_symm (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb1)).2) (G.adj_symm hadj1) (G.adj_symm (heq ▸ hadj2))
      h_uv (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1)).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2)).2
  have hEAB_le_3 : E_AB.card ≤ 3 := by
    have hsub : E_AB.image endA ⊆ A := by
      intro x hx; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx; exact (hendA_mem f hf).1
    rw [← Finset.card_image_of_injOn hendA_inj]
    exact le_trans (Finset.card_le_card hsub) hA_card
  -- Bound 4: If `E_AA` is nonempty, `|E_AB| ≤ 1` (by house-free); symmetrically for `E_BB`!
  have hEAB_of_EAA : 1 ≤ E_AA.card → E_AB.card ≤ 1 := by
    intro hpos
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    have ⟨hfa1, hfa2⟩ := (Finset.mem_filter.mp hf).2
    set a₁ := (G.ends f).1; set a₂ := (G.ends f).2
    have ha12 : a₁ ≠ a₂ := G.loopless f
    have h_a12 : G.Adj a₁ a₂ := ⟨f, Or.inl rfl⟩
    have hsub : E_AB.image endA ⊆ (A.erase a₁).erase a₂ := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hga, hgb, hgab, _, _⟩ := hendA_mem g hg
      have hne1 : endA g ≠ a₁ := fun heq => by
        -- House: triangle `a₂ - u - a₁`, 4-cycle `u - a₁ - endB g - v - u`!
        have hba2 : endB g ≠ a₂ := fun h => Finset.disjoint_left.mp hAB_disj hfa2 (h ▸ hgb)
        have hba1 : endB g ≠ a₁ := fun h => Finset.disjoint_left.mp hAB_disj hfa1 (h ▸ hgb)
        exact hNoHouse a₂ u a₁ v (endB g) (hA_ne a₂ hfa2).1 ha12.symm (hA_ne a₂ hfa2).2 hba2.symm
          (hA_ne a₁ hfa1).1.symm huv (hB_ne _ hgb).1.symm (hA_ne a₁ hfa1).2 hba1.symm (hB_ne _ hgb).2.symm
          (G.adj_symm (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfa2)).2) (G.adj_symm h_a12)
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfa1)).2 h_uv (heq ▸ hgab)
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hgb)).2
      have hne2 : endA g ≠ a₂ := fun heq => by
        have hba1 : endB g ≠ a₁ := fun h => Finset.disjoint_left.mp hAB_disj hfa1 (h ▸ hgb)
        have hba2 : endB g ≠ a₂ := fun h => Finset.disjoint_left.mp hAB_disj hfa2 (h ▸ hgb)
        exact hNoHouse a₁ u a₂ v (endB g) (hA_ne a₁ hfa1).1 ha12 (hA_ne a₁ hfa1).2 hba1.symm
          (hA_ne a₂ hfa2).1.symm huv (hB_ne _ hgb).1.symm (hA_ne a₂ hfa2).2 hba2.symm (hB_ne _ hgb).2.symm
          (G.adj_symm (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfa1)).2) h_a12
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfa2)).2 h_uv (heq ▸ hgab)
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hgb)).2
      exact Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hga⟩⟩
    rw [← Finset.card_image_of_injOn hendA_inj]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, hfa2⟩), Finset.card_erase_of_mem hfa1] at hle
    omega
  have hEAB_of_EBB : 1 ≤ E_BB.card → E_AB.card ≤ 1 := by
    intro hpos
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    have ⟨hfb1, hfb2⟩ := (Finset.mem_filter.mp hf).2
    set b₁ := (G.ends f).1; set b₂ := (G.ends f).2
    have hb12 : b₁ ≠ b₂ := G.loopless f
    have h_b12 : G.Adj b₁ b₂ := ⟨f, Or.inl rfl⟩
    have hsub : E_AB.image endB ⊆ (B.erase b₁).erase b₂ := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hga, hgb, hgab, _, _⟩ := hendA_mem g hg
      have hne1 : endB g ≠ b₁ := fun heq => by
        have hab2 : endA g ≠ b₂ := fun h => Finset.disjoint_left.mp hAB_disj hga (h ▸ hfb2)
        have hab1 : endA g ≠ b₁ := fun h => Finset.disjoint_left.mp hAB_disj hga (h ▸ hfb1)
        exact hNoHouse b₂ v b₁ u (endA g) (hB_ne b₂ hfb2).2 hb12.symm (hB_ne b₂ hfb2).1 hab2.symm
          (hB_ne b₁ hfb1).2.symm huv.symm (hA_ne _ hga).2.symm (hB_ne b₁ hfb1).1 hab1.symm (hA_ne _ hga).1.symm
          (G.adj_symm (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfb2)).2) (G.adj_symm h_b12)
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfb1)).2 (G.adj_symm h_uv) (G.adj_symm (heq ▸ hgab))
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hga)).2
      have hne2 : endB g ≠ b₂ := fun heq => by
        have hab1 : endA g ≠ b₁ := fun h => Finset.disjoint_left.mp hAB_disj hga (h ▸ hfb1)
        have hab2 : endA g ≠ b₂ := fun h => Finset.disjoint_left.mp hAB_disj hga (h ▸ hfb2)
        exact hNoHouse b₁ v b₂ u (endA g) (hB_ne b₁ hfb1).2 hb12 (hB_ne b₁ hfb1).1 hab1.symm
          (hB_ne b₂ hfb2).2.symm huv.symm (hA_ne _ hga).2.symm (hB_ne b₂ hfb2).1 hab2.symm (hA_ne _ hga).1.symm
          (G.adj_symm (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfb1)).2) h_b12
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hfb2)).2 (G.adj_symm h_uv) (G.adj_symm (heq ▸ hgab))
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hga)).2
      exact Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hgb⟩⟩
    rw [← Finset.card_image_of_injOn hendB_inj]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, hfb2⟩), Finset.card_erase_of_mem hfb1] at hle
    omega
  -- Combine all bounds: `|E_AA| + |E_BB| + |E_AB| ≤ 3`, so `|EC| ≤ 7 + 3 = 10`!
  have hrem_le : E_AA.card + E_BB.card + E_AB.card ≤ 3 := by
    by_cases hA0 : E_AA.card = 0
    · by_cases hB0 : E_BB.card = 0
      · omega
      · have := hEAB_of_EBB (by omega); omega
    · have := hEAB_of_EAA (by omega); omega
  have h1 := Finset.card_le_card hEC_sub
  have h2 := Finset.card_union_le E_uv (E_AA ∪ E_BB ∪ E_AB)
  have h3 := Finset.card_union_le (E_AA ∪ E_BB) E_AB
  have h4 := Finset.card_union_le E_AA E_BB
  change EC.card ≤ 10
  omega

end EdgeNbhdSparsity

/-! ### Part 2: Minimal-Counterexample Edge-Neighborhood Sparsity Wrappers (`k = 20`) -/

/-- **Unconditional Closed Edge-Neighborhood Sparsity in Minimal Counterexamples (`Δ ≤ 4, k = 20`):**
    Every edge `e₀ = (u, v)` of a minimal counterexample satisfies `|E(G[N_G[u] ∪ N_G[v]])| ≤ 10`. -/
theorem minimal_counterexample_closed_edge_nbhd_le_ten
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (e₀ : E) :
    let u := (G.ends e₀).1
    let v := (G.ends e₀).2
    let C : Finset V := {u, v} ∪ Finset.univ.filter (fun x => G.Adj u x) ∪ Finset.univ.filter (fun x => G.Adj v x)
    (Finset.univ.filter (fun f : E => (G.ends f).1 ∈ C ∧ (G.ends f).2 ∈ C)).card ≤ 10 := by
  have hsimp := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  have hNoDiam := fun a b c d => minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin a b c d
  have hNoK23_sub : ∀ a₁ a₂ b₁ b₂ b₃ : V,
      a₁ ≠ a₂ → a₁ ≠ b₁ → a₁ ≠ b₂ → a₁ ≠ b₃ →
      a₂ ≠ b₁ → a₂ ≠ b₂ → a₂ ≠ b₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      G.Adj a₁ b₁ → G.Adj a₁ b₂ → G.Adj a₁ b₃ →
      G.Adj a₂ b₁ → G.Adj a₂ b₂ → G.Adj a₂ b₃ → False := by
    intro a₁ a₂ b₁ b₂ b₃ ha12 ha1b1 ha1b2 ha1b3 ha2b1 ha2b2 ha2b3 hb12 hb13 hb23
      h11 h12 h13 h21 h22 h23
    have hno_a : ¬ G.Adj a₁ a₂ := fun h => hNoDiam a₁ a₂ b₁ b₂ ha12 ha1b1 ha1b2 ha2b1 ha2b2 hb12 h h11 h12 h21 h22
    have hno_b12 : ¬ G.Adj b₁ b₂ := fun h => hNoDiam b₁ b₂ a₁ a₂ hb12 ha1b1.symm ha2b1.symm ha1b2.symm ha2b2.symm ha12 h (G.adj_symm h11) (G.adj_symm h21) (G.adj_symm h12) (G.adj_symm h22)
    have hno_b13 : ¬ G.Adj b₁ b₃ := fun h => hNoDiam b₁ b₃ a₁ a₂ hb13 ha1b1.symm ha2b1.symm ha1b3.symm ha2b3.symm ha12 h (G.adj_symm h11) (G.adj_symm h21) (G.adj_symm h13) (G.adj_symm h23)
    have hno_b23 : ¬ G.Adj b₂ b₃ := fun h => hNoDiam b₂ b₃ a₁ a₂ hb23 ha1b2.symm ha2b2.symm ha1b3.symm ha2b3.symm ha12 h (G.adj_symm h12) (G.adj_symm h22) (G.adj_symm h13) (G.adj_symm h23)
    let u : Fin 3 → V := ![b₁, b₂, b₃]
    have hu_inj : Function.Injective u := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;>
        first | exact absurd hij hb12 | exact absurd hij hb13 | exact absurd hij hb23 |
                exact absurd hij hb12.symm | exact absurd hij hb13.symm | exact absurd hij hb23.symm
    have hau : ∀ i, a₁ ≠ u i ∧ a₂ ≠ u i := fun i => by fin_cases i <;> simp [u, ha1b1, ha1b2, ha1b3, ha2b1, ha2b2, ha2b3]
    have ha1u : ∀ i, G.Adj a₁ (u i) := fun i => by fin_cases i <;> simp [u, h11, h12, h13]
    have ha2u : ∀ i, G.Adj a₂ (u i) := fun i => by fin_cases i <;> simp [u, h21, h22, h23]
    have hno_u : ∀ i j, ¬ G.Adj (u i) (u j) := fun i j h => by
      fin_cases i <;> fin_cases j <;> simp [u] at h
      all_goals first | exact adj_ne_of_adj G h rfl | exact hno_b12 h | exact hno_b13 h | exact hno_b23 h |
                        exact hno_b12 (G.adj_symm h) | exact hno_b13 (G.adj_symm h) | exact hno_b23 (G.adj_symm h)
    exact minimal_counterexample_no_k23_20 G hΔ hcounter hmin a₁ a₂ u ha12 hu_inj hau ha1u ha2u hno_a hno_u
  exact closed_edge_nbhd_edges_le_ten G hsimp hΔ hNoDiam hNoK23_sub
    (fun v u₁ u₂ w₁ w₂ => minimal_counterexample_no_bowtie_20 G hΔ hcounter hmin v u₁ u₂ w₁ w₂)
    (fun u₁ u₂ u₃ w₁ w₂ => minimal_counterexample_no_house_20 G hΔ hcounter hmin u₁ u₂ u₃ w₁ w₂)
    e₀

/-- **Unconditional Closed Triangle-Edge Neighborhood Sparsity in Minimal Counterexamples (`Δ ≤ 4, k = 20`):**
    Every triangle edge `e₀ = (u, v)` of a minimal counterexample satisfies `|E(G[N_G[u] ∪ N_G[v]])| ≤ 7`. -/
theorem minimal_counterexample_closed_tri_edge_nbhd_le_seven
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (e₀ : E) (w : V) (huw : G.Adj (G.ends e₀).1 w) (hvw : G.Adj (G.ends e₀).2 w) :
    let u := (G.ends e₀).1
    let v := (G.ends e₀).2
    let C : Finset V := {u, v} ∪ Finset.univ.filter (fun x => G.Adj u x) ∪ Finset.univ.filter (fun x => G.Adj v x)
    (Finset.univ.filter (fun f : E => (G.ends f).1 ∈ C ∧ (G.ends f).2 ∈ C)).card ≤ 7 := by
  exact closed_tri_edge_nbhd_edges_le_seven G hΔ
    (fun a b c d => minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin a b c d)
    (fun v u₁ u₂ w₁ w₂ => minimal_counterexample_no_bowtie_20 G hΔ hcounter hmin v u₁ u₂ w₁ w₂)
    (fun u₁ u₂ u₃ w₁ w₂ => minimal_counterexample_no_house_20 G hΔ hcounter hmin u₁ u₂ u₃ w₁ w₂)
    e₀ w huw hvw

/-! ### Part 3: Triangle-Edge Conflict-Degree Bound (`deg_{L(G)^2}(e) ≤ 20`) -/

/--
**Triangle-Edge Conflict-Degree Bound (`Δ ≤ 4`):**
In any loopless multigraph with `Δ(G) ≤ 4`, if an edge `e₀ = (u, v)` lies in a triangle
`u - v - w` (with edges `e_uw` and `e_vw`), then `e₀` conflicts with at most `20` other edges
(down from `24` for a general edge — only `1` above the `k = 20` greedy threshold!).
-/
theorem triangle_edge_conflict_deg_le_twenty
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (e₀ e_uw e_vw : E) (w : V)
    (h_uw_u : G.Incident (G.ends e₀).1 e_uw) (h_uw_w : G.Incident w e_uw)
    (h_vw_v : G.Incident (G.ends e₀).2 e_vw) (h_vw_w : G.Incident w e_vw)
    (hwu : w ≠ (G.ends e₀).1) (hwv : w ≠ (G.ends e₀).2) :
    ((Finset.univ.erase e₀).filter (fun f => G.Conflict e₀ f)).card ≤ 20 := by
  set u := (G.ends e₀).1
  set v := (G.ends e₀).2
  have huv : u ≠ v := G.loopless e₀
  let D := Finset.univ.erase e₀
  have hcov := conflict_cover_general G D huv (Or.inl rfl) (Or.inr rfl)
  have heuw_ne : e_uw ≠ e₀ := fun h => hwv ((G.incident_otherEnd_of_ne h_uw_u h_uw_w hwu).trans (by
    rw [h]; unfold otherEnd; exact ite_eq_left_iff.mpr (fun hn => absurd rfl hn)))
  have hevw_ne : e_vw ≠ e₀ := fun h => hwu ((G.incident_otherEnd_of_ne h_vw_v h_vw_w hwv).trans (by
    rw [h]; unfold otherEnd; exact ite_eq_right_iff.mpr (fun heq => absurd heq huv)))
  have heuw_o : G.otherEnd u e_uw = w := (G.incident_otherEnd_of_ne h_uw_u h_uw_w hwu).symm
  have hevw_o : G.otherEnd v e_vw = w := (G.incident_otherEnd_of_ne h_vw_v h_vw_w hwv).symm
  have heuw_ne_vw : e_uw ≠ e_vw := fun h => huv ((G.incident_otherEnd_of_ne h_uw_w h_uw_u hwu.symm).trans
    ((G.incident_otherEnd_of_ne (h ▸ h_uw_w) (h ▸ h_vw_v) hwv.symm).symm))
  -- Cover `D.filter (Conflict e₀)` by:
  -- `IncD u` (≤3), `IncD v` (≤3), `IncD w \ {e_uw, e_vw}` (≤2),
  -- `N2(u, erase e₀ & e_uw)` (≤ 2*3 = 6), `N2(v, erase e₀ & e_vw)` (≤ 2*3 = 6) => total ≤ 20!
  let Iu := D.filter (fun f => G.Incident u f)
  let Iv := D.filter (fun f => G.Incident v f)
  let Iw := ((D.filter (fun f => G.Incident w f)).erase e_uw).erase e_vw
  let Su := ((Finset.univ.filter (fun g : E => G.Incident u g)).erase e₀).erase e_uw
  let Sv := ((Finset.univ.filter (fun g : E => G.Incident v g)).erase e₀).erase e_vw
  let Nu := Su.biUnion (fun g => (D.filter (fun f => G.Incident (G.otherEnd u g) f)).erase g)
  let Nv := Sv.biUnion (fun g => (D.filter (fun f => G.Incident (G.otherEnd v g) f)).erase g)
  have hsub : D.filter (fun f => G.Conflict e₀ f) ⊆ Iu ∪ Iv ∪ Iw ∪ Nu ∪ Nv := by
    intro f hf
    have hmem := hcov hf
    rcases Finset.mem_union.mp hmem with hL | hNv'
    · rcases Finset.mem_union.mp hL with hInc | hNu'
      · rcases Finset.mem_union.mp hInc with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2)))
      · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hNu'
        by_cases hgu : g = e_uw
        · subst hgu
          have ⟨hfg_ne, hfd⟩ := Finset.mem_erase.mp hfg
          have ⟨hfD, hfw⟩ := Finset.mem_filter.mp hfd
          rw [heuw_o] at hfw
          by_cases hfvw : f = e_vw
          · subst hfvw
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hfD, h_vw_v⟩))))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_erase.mpr ⟨hfvw, Finset.mem_erase.mpr ⟨hfg_ne, Finset.mem_filter.mpr ⟨hfD, hfw⟩⟩⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hgu, hg⟩, hfg⟩))
    · obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hNv'
      by_cases hgv : g = e_vw
      · subst hgv
        have ⟨hfg_ne, hfd⟩ := Finset.mem_erase.mp hfg
        have ⟨hfD, hfw⟩ := Finset.mem_filter.mp hfd
        rw [hevw_o] at hfw
        by_cases hfuw : f = e_uw
        · subst hfuw
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hfD, h_uw_u⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hfg_ne, Finset.mem_erase.mpr ⟨hfuw, Finset.mem_filter.mpr ⟨hfD, hfw⟩⟩⟩)))
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hgv, hg⟩, hfg⟩)
  have hIu : Iu.card ≤ 3 := card_incD_le_sub_one G D hΔ (Or.inl rfl) (Finset.notMem_erase _ _)
  have hIv : Iv.card ≤ 3 := card_incD_le_sub_one G D hΔ (Or.inr rfl) (Finset.notMem_erase _ _)
  have hIw : Iw.card ≤ 2 := by
    have hsubW : Iw ⊆ ((Finset.univ.filter (fun f => G.Incident w f)).erase e_uw).erase e_vw := by
      intro f hf
      have ⟨h1, hf'⟩ := Finset.mem_erase.mp hf
      have ⟨h2, hf''⟩ := Finset.mem_erase.mp hf'
      exact Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf'').2⟩⟩⟩
    have h1 := Finset.card_le_card hsubW
    have hmem1 : e_uw ∈ Finset.univ.filter (fun f => G.Incident w f) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_uw_w⟩
    have hmem2 : e_vw ∈ (Finset.univ.filter (fun f => G.Incident w f)).erase e_uw :=
      Finset.mem_erase.mpr ⟨heuw_ne_vw.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_vw_w⟩⟩
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1] at h1
    have hdw : (Finset.univ.filter (fun f => G.Incident w f)).card ≤ 4 := hΔ w
    omega
  have hSu : Su.card ≤ 2 := by
    dsimp [Su]
    have h1 : e₀ ∈ Finset.univ.filter (fun g : E => G.Incident u g) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have h2 : e_uw ∈ (Finset.univ.filter (fun g : E => G.Incident u g)).erase e₀ :=
      Finset.mem_erase.mpr ⟨heuw_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_uw_u⟩⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
    have hdu : (Finset.univ.filter (fun g : E => G.Incident u g)).card ≤ 4 := hΔ u
    omega
  have hSv : Sv.card ≤ 2 := by
    dsimp [Sv]
    have h1 : e₀ ∈ Finset.univ.filter (fun g : E => G.Incident v g) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
    have h2 : e_vw ∈ (Finset.univ.filter (fun g : E => G.Incident v g)).erase e₀ :=
      Finset.mem_erase.mpr ⟨hevw_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_vw_v⟩⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
    have hdv : (Finset.univ.filter (fun g : E => G.Incident v g)).card ≤ 4 := hΔ v
    omega
  have hNu : Nu.card ≤ 6 :=
    le_trans (card_n2_out_le G D hΔ u Su (fun g hg => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).2)) (by omega)
  have hNv : Nv.card ≤ 6 :=
    le_trans (card_n2_out_le G D hΔ v Sv (fun g hg => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).2)) (by omega)
  have hc := Finset.card_le_card hsub
  have := Finset.card_union_le (Iu ∪ Iv ∪ Iw ∪ Nu) Nv
  have := Finset.card_union_le (Iu ∪ Iv ∪ Iw) Nu
  have := Finset.card_union_le (Iu ∪ Iv) Iw
  have := Finset.card_union_le Iu Iv
  dsimp only [D] at hc
  omega

/-! ### Part 4: Unconditional `|V(G)| ≥ 15` Lower Bound for Triangle-Containing Minimal Counterexamples -/

/--
**Unconditional Minimum-Order Bound for Triangle-Containing Minimal Counterexamples (`Δ ≤ 4, k = 20`):**
Let `G` be ANY minimal counterexample to `χ'_s(G) ≤ 20` with `Δ(G) ≤ 4` (WITHOUT assuming
4-regularity!). If `G` contains a triangle `u₁ - u₂ - u₃`, then `|V(G)| ≥ 15`.

*Proof chain combining 7 Lean-verified structural reductions:*
1. `δ(G) ≥ 3` (`minimal_counterexample_min_deg_three`) and no degree-3 vertex lies in a triangle
   (`deg_three_in_triangle_20`) or has a neighbor in a triangle (`minimal_counterexample_no_tri_at_deg3_neighbor_20`),
   so all 3 vertices of `T` and all 6 outer neighbors of `T` have degree **4**!
2. By diamond-free, the 6 outer neighbors `N₁(T)` are pairwise distinct (`3 + 6 = 9` vertices).
3. By bowtie-free and house-free, `N₁(T)` is an independent set, so the two outer neighbors `x₁, x₂`
   of `u₁` each have **3** neighbors outside `T ∪ N₁(T)`.
4. By `C₃ + C₄` vertex-disjointness (`minimal_counterexample_no_c3_c4_vertex_20`), `x₁` and `x₂`
   share NO common neighbor outside `T`, yielding `3 + 6 + 3 + 3 = 15` distinct vertices!
-/
theorem minimal_counterexample_triangle_card_ge_15
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (hcounter : ¬ G.HasStrongColoring 20)
    (hmin : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : LooplessMultigraph V' E'),
      H.MaxDegreeLe 4 →
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      H.HasStrongColoring 20)
    (u₁ u₂ u₃ : V) (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (h_12 : G.Adj u₁ u₂) (h_13 : G.Adj u₁ u₃) (h_23 : G.Adj u₂ u₃) :
    15 ≤ Fintype.card V := by
  have hsimp := minimal_counterexample_simple_18 G hΔ (by omega) hcounter hmin
  -- Helper: in a simple graph, `|N(x)| = deg(x)`!
  have card_adj_eq_deg : ∀ x : V, (Finset.univ.filter (fun y : V => G.Adj x y)).card = G.degree x := by
    intro x
    apply le_antisymm (card_adj_le_degree G x)
    unfold degree
    have hinj : Set.InjOn (fun f : E => G.otherEnd x f) (Finset.univ.filter (fun f : E => G.Incident x f)) := by
      intro f₁ hf₁ f₂ hf₂ heq
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      change G.otherEnd x f₁ = G.otherEnd x f₂ at heq
      exact simple_eq_of_incident_both' G hsimp (G.otherEnd_ne h1).symm h1 (G.otherEnd_incident h1) h2 (heq.symm ▸ G.otherEnd_incident h2)
    have hsub : (Finset.univ.filter (fun f : E => G.Incident x f)).image (fun f => G.otherEnd x f) ⊆
        Finset.univ.filter (fun y : V => G.Adj x y) := by
      intro y hy; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
      have hfx := (Finset.mem_filter.mp hf).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.adj_iff_exists_incident_ne).mpr
        ⟨(G.otherEnd_ne hfx).symm, f, hfx, G.otherEnd_incident hfx⟩⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  -- Every vertex in G has degree 3 or 4
  have hmindeg : ∀ x : V, 3 ≤ G.degree x :=
    fun x => minimal_counterexample_min_deg_three G hΔ (by omega) hcounter hmin x
  -- No vertex of `{u₁, u₂, u₃}` has degree 3 (by `deg_three_in_triangle_20`)
  have hdeg_tri : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → G.Adj a b → G.Adj a c → G.Adj b c → G.degree a = 4 := by
    intro a b c hab hac hbc h1 h2 h3
    have hd4 : G.degree a ≤ 4 := hΔ a
    have hd3 : 3 ≤ G.degree a := hmindeg a
    by_contra hne4
    have hdeg3 : G.degree a = 3 := by omega
    obtain ⟨e1, he1a, he1b, he1o⟩ := exists_edge_between G h1
    obtain ⟨e2, he2a, he2c, he2o⟩ := exists_edge_between G h2
    obtain ⟨h, hhb, hhc, _⟩ := exists_edge_between G h3
    have he12 : e1 ≠ e2 := fun heq => hbc (he1o.symm.trans ((congrArg (G.otherEnd a) heq).trans he2o))
    have hh1 : h ≠ e1 := fun heq => hac ((G.incident_otherEnd_of_ne (heq ▸ he1b) (heq ▸ he1a) hab).trans
      (G.incident_otherEnd_of_ne hhb hhc hbc.symm).symm)
    have hh2 : h ≠ e2 := fun heq => hab ((G.incident_otherEnd_of_ne (heq ▸ he2c) (heq ▸ he2a) hac).trans
      (G.incident_otherEnd_of_ne hhc hhb hbc).symm)
    have hcol := hmin _ _ (G.deleteVertex a) (G.deleteVertex_maxDegreeLe a hΔ) (G.deleteVertex_size_lt a)
    exact hcounter (deg_three_in_triangle_20 G hΔ a hdeg3 hcol e1 e2 h he1a he2a he12 (he1o ▸ hhb) (he2o ▸ hhc) hh1 hh2)
  have hdeg_u1 : G.degree u₁ = 4 := hdeg_tri u₁ u₂ u₃ hu12 hu13 hu23 h_12 h_13 h_23
  have hdeg_u2 : G.degree u₂ = 4 := hdeg_tri u₂ u₁ u₃ hu12.symm hu23 hu13 (G.adj_symm h_12) h_23 h_13
  have hdeg_u3 : G.degree u₃ = 4 := hdeg_tri u₃ u₁ u₂ hu13.symm hu23.symm hu12 (G.adj_symm h_13) (G.adj_symm h_23) h_12
  -- Define `T = {u₁, u₂, u₃}` and outer neighbor sets `O₁, O₂, O₃`
  let T : Finset V := {u₁, u₂, u₃}
  let O₁ : Finset V := ((Finset.univ.filter (fun y => G.Adj u₁ y)).erase u₂).erase u₃
  let O₂ : Finset V := ((Finset.univ.filter (fun y => G.Adj u₂ y)).erase u₁).erase u₃
  let O₃ : Finset V := ((Finset.univ.filter (fun y => G.Adj u₃ y)).erase u₁).erase u₂
  have hO1_card : O₁.card = 2 := by
    dsimp [O₁]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu23.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_13⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_12⟩), card_adj_eq_deg, hdeg_u1]
  have hO2_card : O₂.card = 2 := by
    dsimp [O₂]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu13.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_23⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm h_12⟩), card_adj_eq_deg, hdeg_u2]
  have hO3_card : O₃.card = 2 := by
    dsimp [O₃]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm h_23⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm h_13⟩), card_adj_eq_deg, hdeg_u3]
  have hT_card : T.card = 3 := by
    dsimp [T]; rw [Finset.card_insert_of_notMem, Finset.card_pair hu23]; simp [hu12, hu13]
  -- Extract the 2 distinct elements `x₁, x₂ ∈ O₁`
  obtain ⟨x₁, x₂, hx12, hO1_eq⟩ := Finset.card_eq_two.mp hO1_card
  have hx1_O1 : x₁ ∈ O₁ := hO1_eq ▸ Finset.mem_insert_self _ _
  have hx2_O1 : x₂ ∈ O₁ := hO1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- Membership helpers for O₁, O₂, O₃
  have hO1_prop : ∀ y ∈ O₁, y ≠ u₁ ∧ y ≠ u₂ ∧ y ≠ u₃ ∧ G.Adj u₁ y := fun y hy => by
    have ⟨h3, hy'⟩ := Finset.mem_erase.mp hy; have ⟨h2, hy''⟩ := Finset.mem_erase.mp hy'
    have hadj := (Finset.mem_filter.mp hy'').2
    exact ⟨(adj_ne_of_adj G hadj).symm, h2, h3, hadj⟩
  have hO2_prop : ∀ y ∈ O₂, y ≠ u₁ ∧ y ≠ u₂ ∧ y ≠ u₃ ∧ G.Adj u₂ y := fun y hy => by
    have ⟨h3, hy'⟩ := Finset.mem_erase.mp hy; have ⟨h1, hy''⟩ := Finset.mem_erase.mp hy'
    have hadj := (Finset.mem_filter.mp hy'').2
    exact ⟨h1, (adj_ne_of_adj G hadj).symm, h3, hadj⟩
  have hO3_prop : ∀ y ∈ O₃, y ≠ u₁ ∧ y ≠ u₂ ∧ y ≠ u₃ ∧ G.Adj u₃ y := fun y hy => by
    have ⟨h2, hy'⟩ := Finset.mem_erase.mp hy; have ⟨h1, hy''⟩ := Finset.mem_erase.mp hy'
    have hadj := (Finset.mem_filter.mp hy'').2
    exact ⟨h1, h2, (adj_ne_of_adj G hadj).symm, hadj⟩
  -- Disjointness of `T`, `O₁`, `O₂`, `O₃` (diamond-free!)
  have hdisj_O12 : Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]; intro y h1 h2
    have ⟨h1u1, h1u2, h1u3, ha1⟩ := hO1_prop y h1
    have ⟨_, _, _, ha2⟩ := hO2_prop y h2
    exact minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₁ u₂ u₃ y
      hu12 hu13 h1u1.symm hu23 h1u2.symm h1u3.symm h_12 h_13 ha1 h_23 ha2
  have hdisj_O13 : Disjoint O₁ O₃ := by
    rw [Finset.disjoint_left]; intro y h1 h3
    have ⟨h1u1, h1u2, h1u3, ha1⟩ := hO1_prop y h1
    have ⟨_, _, _, ha3⟩ := hO3_prop y h3
    exact minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₁ u₃ u₂ y
      hu13 hu12 h1u1.symm hu23.symm h1u3.symm h1u2.symm h_13 h_12 ha1 (G.adj_symm h_23) ha3
  have hdisj_O23 : Disjoint O₂ O₃ := by
    rw [Finset.disjoint_left]; intro y h2 h3
    have ⟨h2u1, h2u2, h2u3, ha2⟩ := hO2_prop y h2
    have ⟨_, _, _, ha3⟩ := hO3_prop y h3
    exact minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₂ u₃ u₁ y
      hu23 hu12.symm h2u2.symm hu13.symm h2u3.symm h2u1.symm h_23 (G.adj_symm h_12) ha2 (G.adj_symm h_13) ha3
  let N1 : Finset V := O₁ ∪ O₂ ∪ O₃
  have hdisj_T_N1 : Disjoint T N1 := by
    rw [Finset.disjoint_left]; intro y hT hN
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases Finset.mem_union.mp hN with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have := hO1_prop y h1; rcases hT with rfl | rfl | rfl <;> tauto
      · have := hO2_prop y h2; rcases hT with rfl | rfl | rfl <;> tauto
    · have := hO3_prop y h3; rcases hT with rfl | rfl | rfl <;> tauto
  -- Both `x₁` and `x₂` have degree 4 (by `minimal_counterexample_no_tri_at_deg3_neighbor_20`)!
  have hdeg_O1 : ∀ x ∈ O₁, G.degree x = 4 := by
    intro x hx
    have ⟨hxu1, hxu2, hxu3, hux⟩ := hO1_prop x hx
    have hd4 : G.degree x ≤ 4 := hΔ x
    have hd3 : 3 ≤ G.degree x := hmindeg x
    by_contra hne4
    exact minimal_counterexample_no_tri_at_deg3_neighbor_20 G hΔ hcounter hmin x u₁ u₂ u₃ (by omega)
      (G.adj_symm hux) h_12 h_13 h_23 hxu2.symm hxu3.symm hu23
  -- Define `B₁ = N(x₁) \ {u₁}` and `B₂ = N(x₂) \ {u₁}`: both have card 3!
  let B₁ : Finset V := (Finset.univ.filter (fun y => G.Adj x₁ y)).erase u₁
  let B₂ : Finset V := (Finset.univ.filter (fun y => G.Adj x₂ y)).erase u₁
  have hB1_card : B₁.card = 3 := by
    dsimp [B₁]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm (hO1_prop x₁ hx1_O1).2.2.2⟩),
        card_adj_eq_deg, hdeg_O1 x₁ hx1_O1]
  have hB2_card : B₂.card = 3 := by
    dsimp [B₂]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm (hO1_prop x₂ hx2_O1).2.2.2⟩),
        card_adj_eq_deg, hdeg_O1 x₂ hx2_O1]
  -- Every `x ∈ O₁` has NO neighbor in `(T ∪ N1) \ {u₁}` (diamond, bowtie, house)!
  have hno_in_TN1 : ∀ x ∈ O₁, ∀ y ∈ T ∪ N1, y ≠ u₁ → ¬ G.Adj x y := by
    intro x hx y hy hyu1 hxy
    have ⟨hxu1, hxu2, hxu3, hux⟩ := hO1_prop x hx
    have hne_xy : x ≠ y := adj_ne_of_adj G hxy
    rcases Finset.mem_union.mp hy with hyT | hyN
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT
      rcases hyT with hyq | hyq | hyq
      · exact hyu1 hyq
      · exact minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₁ u₂ u₃ x
          hu12 hu13 hxu1.symm hu23 hxu2.symm hxu3.symm h_12 h_13 hux h_23 (G.adj_symm (hyq ▸ hxy))
      · exact minimal_counterexample_no_diamond_19 G hΔ (by omega) hcounter hmin u₁ u₃ u₂ x
          hu13 hu12 hxu1.symm hu23.symm hxu3.symm hxu2.symm h_13 h_12 hux (G.adj_symm h_23) (G.adj_symm (hyq ▸ hxy))
    · rcases Finset.mem_union.mp hyN with h12 | h3
      · rcases Finset.mem_union.mp h12 with hy1 | hy2
        · have ⟨hyu1', hyu2, hyu3, huy⟩ := hO1_prop y hy1
          exact minimal_counterexample_no_bowtie_20 G hΔ hcounter hmin u₁ u₂ u₃ x y
            hu12 hu13 hxu1.symm hyu1'.symm hu23 hxu2.symm hyu2.symm hxu3.symm hyu3.symm hne_xy
            h_12 h_13 h_23 hux huy hxy
        · have ⟨hyu1', hyu2, hyu3, hu2y⟩ := hO2_prop y hy2
          exact minimal_counterexample_no_house_20 G hΔ hcounter hmin u₃ u₁ u₂ x y
            hu13.symm hu23.symm hxu3.symm hyu3.symm hu12 hxu1.symm hyu1'.symm hxu2.symm hyu2.symm hne_xy
            (G.adj_symm h_13) (G.adj_symm h_23) h_12 hux hu2y hxy
      · have ⟨hyu1', hyu2, hyu3, hu3y⟩ := hO3_prop y h3
        exact minimal_counterexample_no_house_20 G hΔ hcounter hmin u₂ u₁ u₃ x y
          hu12.symm hu23 hxu2.symm hyu2.symm hu13 hxu1.symm hyu1'.symm hxu3.symm hyu3.symm hne_xy
          (G.adj_symm h_12) h_23 h_13 hux hu3y hxy
  -- Hence `B₁` and `B₂` are both disjoint from `T ∪ N1`!
  have hdisj_B1 : Disjoint (T ∪ N1) B₁ := by
    rw [Finset.disjoint_left]; intro y hyTN hyB
    have ⟨hyu1, hyf⟩ := Finset.mem_erase.mp hyB
    exact hno_in_TN1 x₁ hx1_O1 y hyTN hyu1 (Finset.mem_filter.mp hyf).2
  have hdisj_B2 : Disjoint (T ∪ N1) B₂ := by
    rw [Finset.disjoint_left]; intro y hyTN hyB
    have ⟨hyu1, hyf⟩ := Finset.mem_erase.mp hyB
    exact hno_in_TN1 x₂ hx2_O1 y hyTN hyu1 (Finset.mem_filter.mp hyf).2
  -- And `B₁` and `B₂` are disjoint from each other (by `minimal_counterexample_no_c3_c4_vertex_20`!)
  have hdisj_B12 : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have ⟨hzu1, hf1⟩ := Finset.mem_erase.mp hz1; have hx1z := (Finset.mem_filter.mp hf1).2
    have ⟨_, hf2⟩ := Finset.mem_erase.mp hz2; have hx2z := (Finset.mem_filter.mp hf2).2
    have hz_not_TN : z ∉ T ∪ N1 := Finset.disjoint_right.mp hdisj_B1 hz1
    have ⟨hx1u1, hx1u2, hx1u3, hu1x1⟩ := hO1_prop x₁ hx1_O1
    have ⟨hx2u1, hx2u2, hx2u3, hu1x2⟩ := hO1_prop x₂ hx2_O1
    have hzu2 : z ≠ u₂ := fun h => hz_not_TN (Finset.mem_union_left _ (by simp [T, h]))
    have hzu3 : z ≠ u₃ := fun h => hz_not_TN (Finset.mem_union_left _ (by simp [T, h]))
    have hzx1 : z ≠ x₁ := (adj_ne_of_adj G hx1z).symm
    have hzx2 : z ≠ x₂ := (adj_ne_of_adj G hx2z).symm
    exact minimal_counterexample_no_c3_c4_vertex_20 G hΔ hcounter hmin u₁ u₂ u₃ x₁ x₂ z
      hu12 hu13 hx1u1.symm hx2u1.symm hzu1.symm
      hu23 hx1u2.symm hx2u2.symm hzu2.symm
      hx1u3.symm hx2u3.symm hzu3.symm
      hx12 hzx1.symm hzx2.symm
      h_12 h_13 h_23 hu1x1 hu1x2 hx1z hx2z
  -- Count `|(T ∪ N1) ∪ B₁ ∪ B₂| = 3 + 2 + 2 + 2 + 3 + 3 = 15 ≤ Fintype.card V`!
  have hN1_card : N1.card = 6 := by
    dsimp [N1]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_O13, hdisj_O23⟩),
        Finset.card_union_of_disjoint hdisj_O12, hO1_card, hO2_card, hO3_card]
  have h15 : ((T ∪ N1) ∪ B₁ ∪ B₂).card = 15 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_B2, hdisj_B12⟩),
        Finset.card_union_of_disjoint hdisj_B1,
        Finset.card_union_of_disjoint hdisj_T_N1,
        hT_card, hN1_card, hB1_card, hB2_card]
  calc 15 = ((T ∪ N1) ∪ B₁ ∪ B₂).card := h15.symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

/-! ### Part 5: Matching Strong Clique Bound (`d_K ≤ 1 ⟹ |K| ≤ 7`) -/

/-- A subset of edges `K : Finset E` is a **strong clique** if all distinct edges in `K` conflict. -/
def IsStrongClique {V E : Type*} (G : LooplessMultigraph V E) (K : Finset E) : Prop :=
  ∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → G.Conflict e₁ e₂

/--
**Matching Strong Clique Bound (`Δ ≤ 4`):**
In any loopless multigraph with `Δ(G) ≤ 4`, if `K ⊆ E(G)` is a strong clique whose edges form a
matching (each vertex is incident to at most `1` edge of `K`), then `|K| ≤ 7`.
-/
theorem strong_clique_matching_le_seven
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LooplessMultigraph V E) (hΔ : G.MaxDegreeLe 4)
    (K : Finset E) (hclq : IsStrongClique G K)
    (hmatch : ∀ v : V, (K.filter (fun e => G.Incident v e)).card ≤ 1) :
    K.card ≤ 7 := by
  by_cases hK : K = ∅
  · simp [hK]
  obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hK
  set u := (G.ends e₀).1
  set v := (G.ends e₀).2
  have huv : u ≠ v := G.loopless e₀
  let S : Finset V := ((Finset.univ.filter (fun x => G.Adj u x)).erase v) ∪
                      ((Finset.univ.filter (fun x => G.Adj v x)).erase u)
  have hS_card : S.card ≤ 6 := by
    have hv_in : v ∈ Finset.univ.filter (fun x => G.Adj u x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₀, Or.inl rfl⟩⟩
    have hu_in : u ∈ Finset.univ.filter (fun x => G.Adj v x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₀, Or.inr rfl⟩⟩
    have h1 : ((Finset.univ.filter (fun x => G.Adj u x)).erase v).card ≤ 3 := by
      rw [Finset.card_erase_of_mem hv_in]; have := card_adj_le_degree G u; have := hΔ u; omega
    have h2 : ((Finset.univ.filter (fun x => G.Adj v x)).erase u).card ≤ 3 := by
      rw [Finset.card_erase_of_mem hu_in]; have := card_adj_le_degree G v; have := hΔ v; omega
    exact le_trans (Finset.card_union_le _ _) (by omega)
  -- Every `f ∈ K.erase e₀` cannot be incident to `u` or `v` (since `K` is a matching!), so it must hit `S`!
  have hsub : K.erase e₀ ⊆ S.biUnion (fun x => K.filter (fun f => G.Incident x f)) := by
    intro f hf
    have ⟨hfne, hfK⟩ := Finset.mem_erase.mp hf
    have hf_not_u : ¬ G.Incident u f := fun hinc => by
      have hpair : ({e₀, f} : Finset E) ⊆ K.filter (fun e => G.Incident u e) := by
        intro e he; simp at he; rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨he₀, Or.inl rfl⟩
        · exact Finset.mem_filter.mpr ⟨hfK, hinc⟩
      have hc := Finset.card_le_card hpair; rw [Finset.card_pair hfne.symm] at hc; have := hmatch u; omega
    have hf_not_v : ¬ G.Incident v f := fun hinc => by
      have hpair : ({e₀, f} : Finset E) ⊆ K.filter (fun e => G.Incident v e) := by
        intro e he; simp at he; rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨he₀, Or.inr rfl⟩
        · exact Finset.mem_filter.mpr ⟨hfK, hinc⟩
      have hc := Finset.card_le_card hpair; rw [Finset.card_pair hfne.symm] at hc; have := hmatch v; omega
    obtain ⟨a, b, ha, hb, hab⟩ := hclq e₀ he₀ f hfK hfne.symm
    have ha_uv : a = u ∨ a = v := by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr h]
    have hbu : b ≠ u := fun h => hf_not_u (h ▸ hb)
    have hbv : b ≠ v := fun h => hf_not_v (h ▸ hb)
    have hbS : b ∈ S := by
      rcases ha_uv with rfl | rfl <;> rcases hab with rfl | hadj
      · exact absurd rfl hbu
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
      · exact absurd rfl hbv
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hbu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
    exact Finset.mem_biUnion.mpr ⟨b, hbS, Finset.mem_filter.mpr ⟨hfK, hb⟩⟩
  have herase : (K.erase e₀).card ≤ 6 := by
    calc (K.erase e₀).card
        ≤ (S.biUnion (fun x => K.filter (fun f => G.Incident x f))).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ S, (K.filter (fun f => G.Incident x f)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, 1 := Finset.sum_le_sum (fun x _ => hmatch x)
      _ = S.card := by simp
      _ ≤ 6 := hS_card
  rw [Finset.card_erase_of_mem he₀] at herase
  have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  omega

end ErdosProof
