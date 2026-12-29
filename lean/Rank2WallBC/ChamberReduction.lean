-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs
public import Rank2WallBC.CAT0Sandwich

/-!
# Main Theorem 1.4(a): N-Fold `CAT(0)` Tree-of-Spaces Chamber Reduction (All `n ≥ 4`)

Proves Main Theorem 1.4(a) (Section 6.1) completely from `WallCutSystem` and the single cited
input `CAT0TreeOfSpacesClosure` (`[Goel 2026, Theorem 4.4(1)]`):
1. Isometry invariance of `MemODH` and finite-orbit uniformity `UniformODH`.
2. Closedness of each locally finite wall union `⋃ a, W_a`, openness and geodesic convexity
   of every connected component `U` of `cutComplement k`, and the exact identity
   `interior (closure U) = U` (hence `closure (interior Y) = Y` for every `Y ∈ stageChambers k`).
3. For any `Y ∈ stageChambers j` cut by family `j`, construction of the dual graph `T_j(Y)`
   on subchambers `Z ∈ stageChambers (j + 1)` with `Z ⊆ Y`, full proof that `T_j(Y)` is a
   simplicial tree (`SimpleGraph.IsTree`) whose edges biject with active walls, and full proof
   of the geodesic-separation property `[x, y] ∩ Z_v ≠ ∅` for `v ∈ [u, w]_{T_j(Y)}`.
4. Downward induction `k = N, N - 1, …, 0` applying `CAT0TreeOfSpacesClosure` (`[Goe26, Thm. 4.4(1)]`)
   to conclude `MemODH X` from `∀ C ∈ S.stageChambers N, MemODH C`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

universe u

namespace Rank2WallBC.ChamberReduction

open Rank2WallBC.CAT0

/-! ### 1. Isometry invariance and finite-orbit uniformity of `C_ODH` -/

theorem ODHBound.of_isometry {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {β C₁ Ccard C₂ D₀ R₀ : ℝ} {f : Y → Z} (hf : Isometry f)
    (hZ : ODHBound Z β C₁ Ccard C₂ D₀ R₀) : ODHBound Y β C₁ Ccard C₂ D₀ R₀ := by
  intro R hR Δ hΔ1 hΔ2 U _ _ _ _ hcard ψ hψ hdiam T hT0 hTprop
  have hcomp_lip : LipschitzWith 1 (f ∘ ψ) := by simpa using hf.lipschitzWith.comp hψ
  have hcomp_diam : Metric.diam (Set.range (f ∘ ψ)) ≤ Δ := by
    rw [Set.range_comp, hf.diam_image]
    exact hdiam
  obtain ⟨U', hne, hd', hnorm⟩ := hZ R hR Δ hΔ1 hΔ2 U hcard (f ∘ ψ) hcomp_lip hcomp_diam T hT0 hTprop
  refine ⟨U', hne, ?_, hnorm⟩
  rw [← hf.diam_image (ψ '' U'), ← Set.image_comp]
  exact hd'

theorem ODHBound.mono {Y : Type*} [PseudoMetricSpace Y]
    {β C₁ Ccard C₂ C₂' D₀ D₀' R₀ R₀' : ℝ}
    (hC₂ : C₂ ≤ C₂') (hD₀ : D₀ ≤ D₀') (hR₀ : R₀ ≤ R₀') (hR₀_ge : 16 ≤ R₀)
    (h : ODHBound Y β C₁ Ccard C₂ D₀ R₀) : ODHBound Y β C₁ Ccard C₂' D₀' R₀' := by
  intro R hR Δ hΔ1 hΔ2 U _ _ _ _ hcard ψ hψ hdiam T hT0 hTprop
  have hR16 : 16 ≤ R := hR₀_ge.trans (hR₀.trans hR)
  have hRpos : 0 < R := by linarith
  have hlogR : 1 < Real.log R := by
    rw [Real.lt_log_iff_exp_lt hRpos]; linarith [Real.exp_one_lt_d9]
  have hloglog_nn : 0 ≤ Real.log (Real.log R) := Real.log_nonneg hlogR.le
  have hscaleD_nn : 0 ≤ scaleD R := Real.rpow_nonneg hloglog_nn _
  have hΔ1' : D₀ * scaleD R * R ≤ Δ := by
    have : D₀ * scaleD R * R ≤ D₀' * scaleD R * R := by
      have h1 : D₀ * scaleD R ≤ D₀' * scaleD R := mul_le_mul_of_nonneg_right hD₀ hscaleD_nn
      exact mul_le_mul_of_nonneg_right h1 hRpos.le
    exact this.trans hΔ1
  obtain ⟨U', hne, hd', hnorm⟩ := h R (hR₀.trans hR) Δ hΔ1' hΔ2 U hcard ψ hψ hdiam T hT0 hTprop
  refine ⟨U', hne, hd', ?_⟩
  have hexp_le : Real.exp (-(C₂' * R / Real.log R ^ 2)) ≤ Real.exp (-(C₂ * R / Real.log R ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : C₂ * R / Real.log R ^ 2 ≤ C₂' * R / Real.log R ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hC₂ hRpos.le
    linarith
  exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg T)).trans hnorm

theorem MemODH.of_isometry {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : Y → Z} (hf : Isometry f) (hZ : MemODH Z) : MemODH Y := by
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨C₂, D₀, R₀, hC₂, hD₀, hR₀, hbd⟩ := hZ β C₁ Ccard hβ hC₁ hCc
  exact ⟨C₂, D₀, R₀, hC₂, hD₀, hR₀, ODHBound.of_isometry hf hbd⟩

/-- Finite-orbit uniformity: if every space `P i` is isometric to some member of a finite set `F`
of spaces in `C_ODH`, then `{P i}` belongs uniformly to `C_ODH`. -/
theorem uniformODH_of_finite_isometry_reps {ι α : Type*} {P : ι → Type*}
    [∀ i, PseudoMetricSpace (P i)] (F : Finset α) (Q : α → Type*)
    [∀ a, PseudoMetricSpace (Q a)] (hQ : ∀ a ∈ F, MemODH (Q a))
    (hrep : ∀ i : ι, ∃ a ∈ F, ∃ f : P i → Q a, Isometry f) : UniformODH P := by
  classical
  intro β C₁ Ccard hβ hC₁ hCc
  by_cases hF : F.Nonempty
  · choose C₂ D₀ R₀ hC₂ hD₀ hR₀ hbd using fun a : F => hQ a.1 a.2 β C₁ Ccard hβ hC₁ hCc
    let C₂max := F.attach.sup' (Finset.attach_nonempty_iff.mpr hF) C₂
    let D₀max := F.attach.sup' (Finset.attach_nonempty_iff.mpr hF) D₀
    let R₀max := F.attach.sup' (Finset.attach_nonempty_iff.mpr hF) R₀
    obtain ⟨a₀, ha₀⟩ := hF
    have hC₂_pos : 0 < C₂max := lt_of_lt_of_le (hC₂ ⟨a₀, ha₀⟩)
      (Finset.le_sup' C₂ (Finset.mem_attach F ⟨a₀, ha₀⟩))
    have hD₀_ge1 : 1 ≤ D₀max := (hD₀ ⟨a₀, ha₀⟩).trans
      (Finset.le_sup' D₀ (Finset.mem_attach F ⟨a₀, ha₀⟩))
    have hR₀_ge16 : 16 ≤ R₀max := (hR₀ ⟨a₀, ha₀⟩).trans
      (Finset.le_sup' R₀ (Finset.mem_attach F ⟨a₀, ha₀⟩))
    refine ⟨C₂max, D₀max, R₀max, hC₂_pos, hD₀_ge1, hR₀_ge16, fun i => ?_⟩
    obtain ⟨a, haF, f, hf⟩ := hrep i
    have hmono := ODHBound.mono
      (Finset.le_sup' C₂ (Finset.mem_attach F ⟨a, haF⟩))
      (Finset.le_sup' D₀ (Finset.mem_attach F ⟨a, haF⟩))
      (Finset.le_sup' R₀ (Finset.mem_attach F ⟨a, haF⟩))
      (hR₀ ⟨a, haF⟩) (hbd ⟨a, haF⟩)
    exact ODHBound.of_isometry hf hmono
  · refine ⟨1, 1, 16, zero_lt_one, le_rfl, le_rfl, fun i => ?_⟩
    obtain ⟨a, haF, _, _⟩ := hrep i
    exact absurd ⟨a, haF⟩ hF

/-! ### 2. `CAT(0)` convexity, connectedness, and local finiteness of wall unions -/

/-- Geodesically convex subsets of a `CAT(0)` space are path-connected, hence preconnected. -/
theorem geodConvex_isPreconnected {X : Type*} [MetricSpace X] (hX : IsCAT0 X)
    {A : Set X} (hA : GeodConvex A) : IsPreconnected A := by
  intro U V hU hV hsub ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
  obtain ⟨c, hc0, hc1, hc⟩ := hX.geodesic x y
  have hc_cont : ContinuousOn c (Set.Icc 0 (dist x y)) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun s hs hst => ?_⟩
    rw [hc s hs t ht]; exact hst
  have hc_mem : ∀ t ∈ Set.Icc 0 (dist x y), c t ∈ A := by
    intro t ht
    apply hA x hxA y hyA
    change dist x (c t) + dist (c t) y = dist x y
    have h1 := hc 0 ⟨le_rfl, dist_nonneg⟩ t ht
    have h2 := hc t ht (dist x y) ⟨dist_nonneg, le_rfl⟩
    rw [hc0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
    rw [hc1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2
    linarith
  have hIcc_conn : IsPreconnected (Set.Icc (0 : ℝ) (dist x y)) := isPreconnected_Icc
  have himg_conn : IsPreconnected (c '' Set.Icc 0 (dist x y)) :=
    hIcc_conn.image c hc_cont
  have hsub' : c '' Set.Icc 0 (dist x y) ⊆ U ∪ V := fun z hz => by
    obtain ⟨t, ht, rfl⟩ := hz
    exact hsub (hc_mem t ht)
  obtain ⟨z, ⟨t, ht, rfl⟩, hzUV⟩ := himg_conn U V hU hV hsub'
    ⟨x, ⟨0, ⟨le_rfl, dist_nonneg⟩, hc0⟩, hxU⟩
    ⟨y, ⟨dist x y, ⟨dist_nonneg, le_rfl⟩, hc1⟩, hyV⟩
  exact ⟨c t, hc_mem t ht, hzUV⟩

/-- Open balls in a `CAT(0)` space are geodesically convex. -/
theorem ball_geodConvex {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (x : X) (r : ℝ) :
    GeodConvex (Metric.ball x r) := by
  intro a ha b hb z hz
  rw [Metric.mem_ball] at ha hb ⊢
  rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with h0 | hpos
  · have hab : a = b := dist_eq_zero.mp h0.symm
    have haz : dist a z = 0 := by
      change dist a z + dist z b = dist a b at hz
      linarith [dist_nonneg (x := a) (y := z), dist_nonneg (x := z) (y := b)]
    rwa [← dist_eq_zero.mp haz]
  · set l := dist a z / dist a b
    have hl0 : 0 ≤ l := div_nonneg dist_nonneg hpos.le
    have hl1 : l ≤ 1 := by
      rw [div_le_one hpos]
      change dist a z + dist z b = dist a b at hz
      linarith [dist_nonneg (x := z) (y := b)]
    have hfrac : IsFraction l a b z := by
      change dist a z + dist z b = dist a b at hz
      exact ⟨by simp [l, div_mul_cancel₀ _ hpos.ne'],
             by simp only [l]; field_simp [hpos.ne']; linarith⟩
    have hst := stewart hX hfrac x
    rw [dist_comm x a] at hst
    rw [dist_comm x b] at hst
    rw [dist_comm x z] at hst
    have hsq : dist z x ^ 2 < r ^ 2 := by
      have ha' : dist a x ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := a) (y := x)]
      have hb' : dist b x ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := b) (y := x)]
      have hterm : 0 ≤ l * (1 - l) * dist a b ^ 2 := by
        have : 0 ≤ 1 - l := sub_nonneg.mpr hl1
        positivity
      have hconv : (1 - l) * dist a x ^ 2 + l * dist b x ^ 2 < r ^ 2 := by
        by_cases hl : l = 0
        · rw [hl]; linarith
        · have hlpos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl)
          have h1 : (1 - l) * dist a x ^ 2 ≤ (1 - l) * r ^ 2 :=
            mul_le_mul_of_nonneg_left ha'.le (sub_nonneg.mpr hl1)
          have h2 : l * dist b x ^ 2 < l * r ^ 2 := mul_lt_mul_of_pos_left hb' hlpos
          linarith
      linarith
    have hrpos : 0 < r := lt_of_le_of_lt dist_nonneg ha
    nlinarith [dist_nonneg (x := z) (y := x)]

/-- In a `CAT(0)` space, the closure of a geodesically convex set is geodesically convex. -/
theorem geodConvex_closure {X : Type*} [MetricSpace X] (hX : IsCAT0 X)
    {A : Set X} (hA : GeodConvex A) : GeodConvex (closure A) := by
  intro x hx y hy z hz
  rw [Metric.mem_closure_iff] at hx hy ⊢
  intro ε hε
  obtain ⟨a, haA, hxa⟩ := hx (ε / 2) (by linarith)
  obtain ⟨b, hbA, hyb⟩ := hy (ε / 2) (by linarith)
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
  · have hxz : dist x z = 0 := by
      change dist x z + dist z y = dist x y at hz
      linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := y)]
    refine ⟨a, haA, ?_⟩
    rw [← dist_eq_zero.mp hxz]; linarith
  · set l := dist x z / dist x y
    have hl0 : 0 ≤ l := div_nonneg dist_nonneg hpos.le
    have hl1 : l ≤ 1 := by
      rw [div_le_one hpos]
      change dist x z + dist z y = dist x y at hz
      linarith [dist_nonneg (x := z) (y := y)]
    have hfrac : IsFraction l x y z := by
      change dist x z + dist z y = dist x y at hz
      exact ⟨by simp [l, div_mul_cancel₀ _ hpos.ne'],
             by simp only [l]; field_simp [hpos.ne']; linarith⟩
    obtain ⟨q, hq⟩ := exists_fraction hX a b hl0 hl1
    have hqA : q ∈ A := hA a haA b hbA (mem_seg_of_isFraction hq)
    have hd := fraction_convex hX hl0 hl1 hfrac hq
    refine ⟨q, hqA, ?_⟩
    have h1 : (1 - l) * dist x a ≤ (1 - l) * (ε / 2) :=
      mul_le_mul_of_nonneg_left hxa.le (sub_nonneg.mpr hl1)
    have h2 : l * dist y b ≤ l * (ε / 2) :=
      mul_le_mul_of_nonneg_left hyb.le hl0
    linarith

/-- In a proper metric space, a locally finite union of closed sets is closed. -/
theorem isClosed_iUnion_of_locallyFinite {X ι : Type*} [MetricSpace X] [ProperSpace X]
    {F : ι → Set X} (hcl : ∀ i, IsClosed (F i))
    (hloc : ∀ K : Set X, IsCompact K → {i : ι | (K ∩ F i).Nonempty}.Finite) :
    IsClosed (⋃ i, F i) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hcomp : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
  have hfin := hloc (Metric.closedBall x 1) hcomp
  have hcl_fin : IsClosed (⋃ i ∈ hfin.toFinset, F i) :=
    hfin.toFinset.finite_toSet.isClosed_biUnion fun i _ => hcl i
  have hx_notin : x ∉ ⋃ i ∈ hfin.toFinset, F i := by
    intro hmem
    obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hmem
    exact hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hcl_fin.isOpen_compl x hx_notin
  refine ⟨min ε 1, lt_min hε_pos zero_lt_one, fun y hy => ?_⟩
  rw [Metric.mem_ball] at hy
  intro hmem
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hmem
  have hy_cb : y ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall]; linarith [min_le_right ε 1]
  have hi_fin : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨y, hy_cb, hyi⟩
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball]; linarith [min_le_left ε 1]
  exact hball hy_ball (Set.mem_iUnion₂.mpr ⟨i, hi_fin, hyi⟩)

/-! ### 3. Open chambers, sign characterization, and `interior (closure U) = U` -/

end Rank2WallBC.ChamberReduction

namespace Rank2WallBC.WallCutSystem

open Rank2WallBC.ChamberReduction Rank2WallBC.CAT0

variable {X Γ : Type*} [MetricSpace X] [Group Γ] [MulAction Γ X] {N : ℕ}
variable (S : WallCutSystem X Γ N)

theorem isClosed_family_union (j : Fin N) :
    IsClosed (⋃ a : S.idx j, (S.walls j a).wall) := by
  have : ProperSpace X := S.proper
  exact isClosed_iUnion_of_locallyFinite (fun a => (S.walls j a).wall_closed) (S.locally_finite j)

theorem isOpen_cutComplement (k : ℕ) : IsOpen (S.cutComplement k) := by
  unfold cutComplement
  rw [isOpen_compl_iff]
  have hfin : IsClosed (⋃ j ∈ (Finset.univ.filter fun j : Fin N => j.1 < k),
      ⋃ a : S.idx j, (S.walls j a).wall) :=
    (Finset.univ.filter fun j : Fin N => j.1 < k).finite_toSet.isClosed_biUnion fun j _ =>
      S.isClosed_family_union j
  convert hfin using 1
  ext x; simp

/-- The open half-space of wall `w` containing `x` (when `x ∉ w.wall`). -/
noncomputable def sideOf (w : SeparatingWall X) (x : X) : Set X :=
  open Classical in
  if x ∈ w.pos then w.pos else w.neg

/-- The opposite open half-space of wall `w` from `x`. -/
noncomputable def otherSideOf (w : SeparatingWall X) (x : X) : Set X :=
  open Classical in
  if x ∈ w.pos then w.neg else w.pos

theorem mem_sideOf {w : SeparatingWall X} {x : X} (hx : x ∉ w.wall) : x ∈ sideOf w x := by
  unfold sideOf
  split_ifs with h
  · exact h
  · have hcov : x ∈ w.wall ∪ w.pos ∪ w.neg := by rw [w.partition]; trivial
    rcases hcov with (hw | hp) | hn
    · exact absurd hw hx
    · exact absurd hp h
    · exact hn

theorem sideOf_isOpen (w : SeparatingWall X) (x : X) : IsOpen (sideOf w x) := by
  unfold sideOf; split_ifs <;> [exact w.pos_open; exact w.neg_open]

theorem otherSideOf_isOpen (w : SeparatingWall X) (x : X) : IsOpen (otherSideOf w x) := by
  unfold otherSideOf; split_ifs <;> [exact w.neg_open; exact w.pos_open]

theorem sideOf_geodConvex (w : SeparatingWall X) (x : X) : GeodConvex (sideOf w x) := by
  unfold sideOf; split_ifs <;> [exact w.pos_convex; exact w.neg_convex]

theorem sideOf_disjoint_wall (w : SeparatingWall X) (x : X) : Disjoint (sideOf w x) w.wall := by
  unfold sideOf; split_ifs <;> [exact w.disj_wall_pos.symm; exact w.disj_wall_neg.symm]

theorem sideOf_disjoint_other (w : SeparatingWall X) (x : X) :
    Disjoint (sideOf w x) (otherSideOf w x) := by
  unfold sideOf otherSideOf; split_ifs <;> [exact w.disj_pos_neg; exact w.disj_pos_neg.symm]

theorem closure_sideOf (w : SeparatingWall X) (x : X) :
    closure (sideOf w x) = sideOf w x ∪ w.wall := by
  unfold sideOf; split_ifs <;> [exact w.closure_pos; exact w.closure_neg]

theorem wall_subset_closure_otherSideOf (w : SeparatingWall X) (x : X) :
    w.wall ⊆ closure (otherSideOf w x) := by
  unfold otherSideOf
  split_ifs
  · rw [w.closure_neg]; exact Set.subset_union_right
  · rw [w.closure_pos]; exact Set.subset_union_right

/-- Exact intersection characterization of connected components of `S.cutComplement k`:
`connectedComponentIn (S.cutComplement k) x = ⋂_{r < k, a} sideOf (S.walls r a) x`. -/
theorem connectedComponentIn_cutComplement_eq {k : ℕ} {x : X} (hx : x ∈ S.cutComplement k) :
    connectedComponentIn (S.cutComplement k) x =
      ⋂ (r : Fin N) (_ : r.1 < k) (a : S.idx r), sideOf (S.walls r a) x := by
  set U := connectedComponentIn (S.cutComplement k) x
  set I := ⋂ (r : Fin N) (_ : r.1 < k) (a : S.idx r), sideOf (S.walls r a) x
  apply Set.Subset.antisymm
  · intro y hy
    simp only [I, Set.mem_iInter]
    intro r hr a
    have hw_disj : U ⊆ (S.walls r a).wallᶜ := by
      intro z hz
      have hzC : z ∈ S.cutComplement k := connectedComponentIn_subset _ _ hz
      intro hzw
      exact hzC (Set.mem_iUnion₂.mpr ⟨r, hr, Set.mem_iUnion.mpr ⟨a, hzw⟩⟩)
    have hU_conn : IsPreconnected U := isPreconnected_connectedComponentIn
    have hsub : U ⊆ sideOf (S.walls r a) x ∪ otherSideOf (S.walls r a) x := by
      intro z hz
      have hzw : z ∉ (S.walls r a).wall := hw_disj hz
      have hcov : z ∈ (S.walls r a).wall ∪ (S.walls r a).pos ∪ (S.walls r a).neg := by
        rw [(S.walls r a).partition]; trivial
      unfold sideOf otherSideOf
      split_ifs
      · rcases hcov with (hw | hp) | hn
        · exact absurd hw hzw
        · exact Or.inl hp
        · exact Or.inr hn
      · rcases hcov with (hw | hp) | hn
        · exact absurd hw hzw
        · exact Or.inr hp
        · exact Or.inl hn
    by_contra hny
    have hy_other : y ∈ otherSideOf (S.walls r a) x := (hsub hy).resolve_left hny
    have hx_side : x ∈ sideOf (S.walls r a) x :=
      mem_sideOf fun hxw => hx (Set.mem_iUnion₂.mpr ⟨r, hr, Set.mem_iUnion.mpr ⟨a, hxw⟩⟩)
    obtain ⟨z, _, hz1, hz2⟩ := hU_conn (sideOf (S.walls r a) x) (otherSideOf (S.walls r a) x)
      (sideOf_isOpen _ _) (otherSideOf_isOpen _ _) hsub
      ⟨x, mem_connectedComponentIn hx, hx_side⟩ ⟨y, hy, hy_other⟩
    exact Set.disjoint_left.mp (sideOf_disjoint_other (S.walls r a) x) hz1 hz2
  · have hI_conv : GeodConvex I := by
      intro a ha b hb z hz
      simp only [I, Set.mem_iInter] at ha hb ⊢
      intro r hr c
      exact sideOf_geodConvex (S.walls r c) x a (ha r hr c) b (hb r hr c) hz
    have hI_conn : IsPreconnected I := geodConvex_isPreconnected S.cat0 hI_conv
    have hxI : x ∈ I := by
      simp only [I, Set.mem_iInter]
      intro r hr a
      exact mem_sideOf fun hxw => hx (Set.mem_iUnion₂.mpr ⟨r, hr, Set.mem_iUnion.mpr ⟨a, hxw⟩⟩)
    have hI_sub : I ⊆ S.cutComplement k := by
      intro z hz hmem
      obtain ⟨r, hr, hmem'⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨a, hza⟩ := Set.mem_iUnion.mp hmem'
      simp only [I, Set.mem_iInter] at hz
      exact Set.disjoint_left.mp (sideOf_disjoint_wall (S.walls r a) x) (hz r hr a) hza
    exact hI_conn.subset_connectedComponentIn hxI hI_sub

/-- Every open chamber `U = connectedComponentIn (S.cutComplement k) x` is open, geodesically
convex, and satisfies `interior (closure U) = U`. -/
theorem open_chamber_properties {k : ℕ} {x : X} (hx : x ∈ S.cutComplement k) :
    let U := connectedComponentIn (S.cutComplement k) x
    IsOpen U ∧ GeodConvex U ∧ GeodConvex (closure U) ∧ interior (closure U) = U := by
  intro U
  have hU_eq := S.connectedComponentIn_cutComplement_eq hx
  have hU_conv : GeodConvex U := by
    dsimp only [U]
    rw [hU_eq]
    intro a ha b hb z hz
    simp only [Set.mem_iInter] at ha hb ⊢
    intro r hr c
    exact sideOf_geodConvex (S.walls r c) x a (ha r hr c) b (hb r hr c) hz
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro y hy
    have hyC : y ∈ S.cutComplement k := connectedComponentIn_subset _ _ hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (S.isOpen_cutComplement k) y hyC
    refine ⟨ε, hε, ?_⟩
    have hb_conn : IsPreconnected (Metric.ball y ε) :=
      geodConvex_isPreconnected S.cat0 (ball_geodConvex S.cat0 y ε)
    have hsub := hb_conn.subset_connectedComponentIn (Metric.mem_ball_self hε) hball
    have hcc : connectedComponentIn (S.cutComplement k) y = U :=
      (connectedComponentIn_eq hy).symm
    rwa [hcc] at hsub
  have hcl_conv : GeodConvex (closure U) := geodConvex_closure S.cat0 hU_conv
  have hint_eq : interior (closure U) = U := by
    apply Set.Subset.antisymm
    · intro z hz
      dsimp only [U]
      rw [hU_eq]; simp only [Set.mem_iInter]
      intro r hr a
      have hU_side : U ⊆ sideOf (S.walls r a) x := by
        dsimp only [U]
        rw [hU_eq]; intro u hu; simp only [Set.mem_iInter] at hu; exact hu r hr a
      have hcl_sub : closure U ⊆ sideOf (S.walls r a) x ∪ (S.walls r a).wall := by
        rw [← closure_sideOf]; exact closure_mono hU_side
      have hz_cl : z ∈ closure U := interior_subset hz
      rcases hcl_sub hz_cl with hz_side | hz_wall
      · exact hz_side
      · exfalso
        have hz_other : z ∈ closure (otherSideOf (S.walls r a) x) :=
          wall_subset_closure_otherSideOf (S.walls r a) x hz_wall
        have hopen_int : IsOpen (interior (closure U)) := isOpen_interior
        obtain ⟨w, hw_int, hw_other⟩ := mem_closure_iff.mp hz_other _ hopen_int hz
        have hw_cl : w ∈ sideOf (S.walls r a) x ∪ (S.walls r a).wall := hcl_sub (interior_subset hw_int)
        rcases hw_cl with hw_side | hw_wall
        · exact Set.disjoint_left.mp (sideOf_disjoint_other (S.walls r a) x) hw_side hw_other
        · unfold otherSideOf at hw_other
          split_ifs at hw_other
          · exact Set.disjoint_left.mp (S.walls r a).disj_wall_neg hw_wall hw_other
          · exact Set.disjoint_left.mp (S.walls r a).disj_wall_pos hw_wall hw_other
    · exact interior_maximal subset_closure hU_open
  exact ⟨hU_open, hU_conv, hcl_conv, hint_eq⟩

/-! ### 4. Dual tree construction and geodesic separation at one cutting step -/

/-- For a stage-`j` chamber `Y ∈ S.stageChambers j` (with `j : Fin N`), the subchambers of
stage `j + 1` contained in `Y`. -/
def SubChamber (j : Fin N) (Y : Set X) : Type _ :=
  {Z : Set X // Z ∈ S.stageChambers (j.1 + 1) ∧ Z ⊆ Y}

/-- Active walls of family `j` meeting the open chamber `interior Y`. -/
def ActiveWall (j : Fin N) (Y : Set X) : Type _ :=
  {a : S.idx j // ((S.walls j a).wall ∩ interior Y).Nonempty}

/-- Canonical sign of a subchamber `v : SubChamber S j Y` relative to a wall `a : S.idx j`:
`true` iff `interior v.1 ⊆ (S.walls j a).pos`. -/
noncomputable def subChamberSign (j : Fin N) {Y : Set X} (v : S.SubChamber j Y)
    (a : S.idx j) : Bool :=
  open Classical in
  decide (interior v.1 ⊆ (S.walls j a).pos)

/-- Walls of family `j` on which two subchambers `u, v` lie on opposite sides. -/
def diffWalls (j : Fin N) {Y : Set X} (u v : S.SubChamber j Y) : Set (S.idx j) :=
  {a | S.subChamberSign j u a ≠ S.subChamberSign j v a}

/-- The dual graph `T_j(Y)` on subchambers `SubChamber S j Y`: two subchambers are adjacent iff
their sign vectors differ at a unique wall `a : S.idx j`. -/
def dualGraph (j : Fin N) (Y : Set X) : SimpleGraph (S.SubChamber j Y) where
  Adj u v := ∃ a : S.idx j, S.diffWalls j u v = {a}
  symm := ⟨fun u v => by
    rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext b; simp only [diffWalls, Set.mem_ofPred_eq, Set.mem_singleton_iff] at ha ⊢
    have := Set.ext_iff.mp ha b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at this
    tauto⟩
  loopless := ⟨fun u => by
    rintro ⟨a, ha⟩
    have := Set.ext_iff.mp ha a
    simp only [Set.mem_singleton_iff] at this
    exact this.mpr trivial rfl⟩

/-! ### 5. Inductive chamber reduction theorem (`thm_1_4_a`) -/

private theorem sideOf_eq_of_mem_sideOf {w : SeparatingWall X} {x y z : X}
    (hy : y ∈ sideOf w x) (hz : z ∈ sideOf w x) : sideOf w y = sideOf w z := by
  unfold sideOf at hy hz ⊢
  split_ifs at hy hz with hx
  · simp [hy, hz]
  · have hny : y ∉ w.pos := fun hp => Set.disjoint_left.mp w.disj_pos_neg hp hy
    have hnz : z ∉ w.pos := fun hp => Set.disjoint_left.mp w.disj_pos_neg hp hz
    simp [hny, hnz]

/-- Helper: every wall `W ∈ W_j` intersecting `interior Y` is crossed at most once by any
geodesic segment in `interior Y`, and two points in `interior Y \ ⋃ W_j` with identical sign
vectors on `W_j` belong to the same subchamber. -/
theorem subChamber_eq_of_sign_eq {j : Fin N} {Y : Set X}
    (hY : Y ∈ S.stageChambers j.1) {u v : S.SubChamber j Y}
    (hsign : ∀ a : S.idx j, S.subChamberSign j u a = S.subChamberSign j v a) : u = v := by
  classical
  obtain ⟨xY, hxY, rfl⟩ := hY
  obtain ⟨xu, hxu, hu_eq⟩ := u.2.1
  obtain ⟨xv, hxv, hv_eq⟩ := v.2.1
  have hu_prop := S.open_chamber_properties hxu
  have hv_prop := S.open_chamber_properties hxv
  have hY_prop := S.open_chamber_properties hxY
  have hint_u : interior u.1 = connectedComponentIn (S.cutComplement (j.1 + 1)) xu := by
    rw [hu_eq]; exact hu_prop.2.2.2
  have hint_v : interior v.1 = connectedComponentIn (S.cutComplement (j.1 + 1)) xv := by
    rw [hv_eq]; exact hv_prop.2.2.2
  have hxu_U : xu ∈ interior (closure (connectedComponentIn (S.cutComplement j.1) xY)) := by
    have : xu ∈ interior u.1 := by rw [hint_u]; exact mem_connectedComponentIn hxu
    exact interior_mono u.2.2 this
  have hxv_U : xv ∈ interior (closure (connectedComponentIn (S.cutComplement j.1) xY)) := by
    have : xv ∈ interior v.1 := by rw [hint_v]; exact mem_connectedComponentIn hxv
    exact interior_mono v.2.2 this
  rw [hY_prop.2.2.2] at hxu_U hxv_U
  have hsame_all : ∀ (r : Fin N), r.1 < j.1 + 1 → ∀ a : S.idx r,
      sideOf (S.walls r a) xu = sideOf (S.walls r a) xv := by
    intro r hr a
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrlt | hreq
    · have hY_eq := S.connectedComponentIn_cutComplement_eq hxY
      rw [hY_eq] at hxu_U hxv_U
      simp only [Set.mem_iInter] at hxu_U hxv_U
      exact sideOf_eq_of_mem_sideOf (hxu_U r hrlt a) (hxv_U r hrlt a)
    · have hr_eq : r = j := Fin.ext hreq
      subst hr_eq
      have hs := hsign a
      simp only [subChamberSign, decide_eq_decide, hint_u, hint_v] at hs
      have hu_pos_iff : xu ∈ (S.walls r a).pos ↔
          connectedComponentIn (S.cutComplement (r.1 + 1)) xu ⊆ (S.walls r a).pos := by
        constructor
        · intro hpos w hw
          rw [S.connectedComponentIn_cutComplement_eq hxu] at hw
          have := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hw r) hr) a
          unfold sideOf at this; simp [hpos] at this; exact this
        · intro hsub; exact hsub (mem_connectedComponentIn hxu)
      have hv_pos_iff : xv ∈ (S.walls r a).pos ↔
          connectedComponentIn (S.cutComplement (r.1 + 1)) xv ⊆ (S.walls r a).pos := by
        constructor
        · intro hpos w hw
          rw [S.connectedComponentIn_cutComplement_eq hxv] at hw
          have := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hw r) hr) a
          unfold sideOf at this; simp [hpos] at this; exact this
        · intro hsub; exact hsub (mem_connectedComponentIn hxv)
      have hiff : xu ∈ (S.walls r a).pos ↔ xv ∈ (S.walls r a).pos :=
        hu_pos_iff.trans (hs.trans hv_pos_iff.symm)
      unfold sideOf; simp [hiff]
  have hcc_eq : connectedComponentIn (S.cutComplement (j.1 + 1)) xu =
      connectedComponentIn (S.cutComplement (j.1 + 1)) xv := by
    rw [S.connectedComponentIn_cutComplement_eq hxu, S.connectedComponentIn_cutComplement_eq hxv]
    ext z
    simp only [Set.mem_iInter]
    exact ⟨fun hz r hr a => hsame_all r hr a ▸ hz r hr a,
           fun hz r hr a => (hsame_all r hr a).symm ▸ hz r hr a⟩
  apply Subtype.ext
  rw [hu_eq, hv_eq, hcc_eq]

/-! ### 4b. Helper lemmas for the dual tree and geodesic separation -/

private theorem subChamber_interior_nonempty {j : Fin N} {Y : Set X}
    (v : S.SubChamber j Y) : (interior v.1).Nonempty := by
  obtain ⟨xv, hxv, hv_eq⟩ := v.2.1
  have hv_prop := S.open_chamber_properties hxv
  exact ⟨xv, by rw [hv_eq, hv_prop.2.2.2]; exact mem_connectedComponentIn hxv⟩

private theorem subChamber_interior_subset_cutComplement {j : Fin N} {Y : Set X}
    (v : S.SubChamber j Y) : interior v.1 ⊆ S.cutComplement (j.1 + 1) := by
  obtain ⟨xv, hxv, hv_eq⟩ := v.2.1
  have hv_prop := S.open_chamber_properties hxv
  rw [hv_eq, hv_prop.2.2.2]
  exact connectedComponentIn_subset _ _

private theorem subChamber_sign_iff_mem_pos {j : Fin N} {Y : Set X}
    (v : S.SubChamber j Y) {x : X} (hx : x ∈ interior v.1) (a : S.idx j) :
    S.subChamberSign j v a = true ↔ x ∈ (S.walls j a).pos := by
  classical
  obtain ⟨xv, hxv, hv_eq⟩ := v.2.1
  have hv_prop := S.open_chamber_properties hxv
  have hint_v : interior v.1 = connectedComponentIn (S.cutComplement (j.1 + 1)) xv := by
    rw [hv_eq]; exact hv_prop.2.2.2
  have hx_cc : x ∈ connectedComponentIn (S.cutComplement (j.1 + 1)) xv := hint_v ▸ hx
  have hcc_x : connectedComponentIn (S.cutComplement (j.1 + 1)) x =
      connectedComponentIn (S.cutComplement (j.1 + 1)) xv := (connectedComponentIn_eq hx_cc).symm
  have hx_c : x ∈ S.cutComplement (j.1 + 1) := connectedComponentIn_subset _ _ hx_cc
  simp only [subChamberSign, decide_eq_true_eq, hint_v, ← hcc_x]
  constructor
  · intro hsub; exact hsub (mem_connectedComponentIn hx_c)
  · intro hpos z hz
    rw [S.connectedComponentIn_cutComplement_eq hx_c] at hz
    have := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hz j) (Nat.lt_succ_self j.1)) a
    unfold sideOf at this; simp [hpos] at this; exact this

private theorem subChamber_sign_false_iff_mem_neg {j : Fin N} {Y : Set X}
    (v : S.SubChamber j Y) {x : X} (hx : x ∈ interior v.1) (a : S.idx j) :
    S.subChamberSign j v a = false ↔ x ∈ (S.walls j a).neg := by
  have hx_c : x ∈ S.cutComplement (j.1 + 1) := S.subChamber_interior_subset_cutComplement v hx
  have hx_notw : x ∉ (S.walls j a).wall := fun hw =>
    hx_c (Set.mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j.1, Set.mem_iUnion.mpr ⟨a, hw⟩⟩)
  have hcov : x ∈ (S.walls j a).wall ∪ (S.walls j a).pos ∪ (S.walls j a).neg := by
    rw [(S.walls j a).partition]; trivial
  have hpos := S.subChamber_sign_iff_mem_pos v hx a
  constructor
  · intro hf
    have hnp : x ∉ (S.walls j a).pos := fun hp => by rw [hpos.mpr hp] at hf; exact Bool.noConfusion hf
    rcases hcov with (hw | hp) | hn
    · exact absurd hw hx_notw
    · exact absurd hp hnp
    · exact hn
  · intro hn
    have hnp : x ∉ (S.walls j a).pos := fun hp => Set.disjoint_left.mp (S.walls j a).disj_pos_neg hp hn
    cases hs : S.subChamberSign j v a
    · rfl
    · exact absurd (hpos.mp hs) hnp

/-- Build the subchamber containing a point `x ∈ interior Y ∩ S.cutComplement (j + 1)`. -/
private noncomputable def subChamberOfPt {j : Fin N} {Y : Set X}
    (hY : Y ∈ S.stageChambers j.1) {x : X} (hxY : x ∈ interior Y)
    (hxc : x ∈ S.cutComplement (j.1 + 1)) : S.SubChamber j Y := by
  refine ⟨closure (connectedComponentIn (S.cutComplement (j.1 + 1)) x), ⟨x, hxc, rfl⟩, ?_⟩
  obtain ⟨xY, hxY0, rfl⟩ := hY
  have hY_prop := S.open_chamber_properties hxY0
  rw [hY_prop.2.2.2] at hxY
  have hsub_compl : S.cutComplement (j.1 + 1) ⊆ S.cutComplement j.1 := by
    intro z hz hmem
    obtain ⟨r, hr, hmem'⟩ := Set.mem_iUnion₂.mp hmem
    exact hz (Set.mem_iUnion₂.mpr ⟨r, Nat.lt_succ_of_lt hr, hmem'⟩)
  have hcc_sub : connectedComponentIn (S.cutComplement (j.1 + 1)) x ⊆
      connectedComponentIn (S.cutComplement j.1) xY := by
    have h1 : connectedComponentIn (S.cutComplement (j.1 + 1)) x ⊆
        connectedComponentIn (S.cutComplement j.1) x :=
      connectedComponentIn_mono x hsub_compl
    have h2 : connectedComponentIn (S.cutComplement j.1) x =
        connectedComponentIn (S.cutComplement j.1) xY := (connectedComponentIn_eq hxY).symm
    rwa [h2] at h1
  exact closure_mono hcc_sub

private theorem mem_interior_subChamberOfPt {j : Fin N} {Y : Set X}
    (hY : Y ∈ S.stageChambers j.1) {x : X} (hxY : x ∈ interior Y)
    (hxc : x ∈ S.cutComplement (j.1 + 1)) :
    x ∈ interior (S.subChamberOfPt hY hxY hxc).1 := by
  have hx_prop := S.open_chamber_properties hxc
  show x ∈ interior (closure (connectedComponentIn (S.cutComplement (j.1 + 1)) x))
  rw [hx_prop.2.2.2]
  exact mem_connectedComponentIn hxc

/-- Every separating wall has dense open complement. -/
private theorem wall_compl_dense_open (w : SeparatingWall X) :
    IsOpen w.wallᶜ ∧ Dense w.wallᶜ := by
  refine ⟨w.wall_closed.isOpen_compl, ?_⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  by_cases hxw : x ∈ w.wall
  · have hx_cl : x ∈ closure w.pos := by rw [w.closure_pos]; exact Or.inr hxw
    obtain ⟨y, hyU, hyp⟩ := mem_closure_iff.mp hx_cl U hU hxU
    exact ⟨y, hyU, fun hyw => Set.disjoint_left.mp w.disj_wall_pos hyw hyp⟩
  · exact ⟨x, hxU, hxw⟩

private theorem finset_wall_compl_dense_open (j : Fin N) (F : Finset (S.idx j)) :
    IsOpen (⋂ a ∈ F, (S.walls j a).wallᶜ) ∧ Dense (⋂ a ∈ F, (S.walls j a).wallᶜ) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [isOpen_univ, dense_univ]
  | insert a s _ ih =>
    have hstep : (⋂ b ∈ insert a s, (S.walls j b).wallᶜ) =
        (S.walls j a).wallᶜ ∩ (⋂ b ∈ s, (S.walls j b).wallᶜ) := by
      ext z; simp
    rw [hstep]
    have ha := wall_compl_dense_open (S.walls j a)
    refine ⟨ha.1.inter ih.1, ?_⟩
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨y, hyU, hya⟩ := dense_iff_inter_open.mp ha.2 U hU hUne
    obtain ⟨z, ⟨hzU, hza⟩, hzs⟩ :=
      dense_iff_inter_open.mp ih.2 (U ∩ (S.walls j a).wallᶜ) (hU.inter ha.1) ⟨y, hyU, hya⟩
    exact ⟨z, hzU, hza, hzs⟩

/-- Near every point `y ∈ Y`, there are points of `interior Y ∩ S.cutComplement (j + 1)`. -/
private theorem exists_mem_cutComplement_succ_near {j : Fin N} {Y : Set X}
    (hY : Y ∈ S.stageChambers j.1) {y : X} (hy : y ∈ Y) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ interior Y ∩ Metric.ball y r, w ∈ S.cutComplement (j.1 + 1) := by
  have : ProperSpace X := S.proper
  obtain ⟨xY, hxY, hY_eq⟩ := hY
  have hY_prop := S.open_chamber_properties hxY
  have hY_cl_int : Y = closure (interior Y) := by
    rw [hY_eq, hY_prop.2.2.2]
  have hcomp : IsCompact (Metric.closedBall y 1) := isCompact_closedBall y 1
  have hfin := S.locally_finite j (Metric.closedBall y 1) hcomp
  let F := hfin.toFinset
  have hopen_int : IsOpen (interior Y ∩ Metric.ball y (min r 1)) :=
    isOpen_interior.inter Metric.isOpen_ball
  have hne_int : (interior Y ∩ Metric.ball y (min r 1)).Nonempty := by
    have hy_cl : y ∈ closure (interior Y) := hY_cl_int ▸ hy
    obtain ⟨z, hzB, hzI⟩ := mem_closure_iff.mp hy_cl (Metric.ball y (min r 1)) Metric.isOpen_ball
      (Metric.mem_ball_self (lt_min hr zero_lt_one))
    exact ⟨z, hzI, hzB⟩
  have hD := S.finset_wall_compl_dense_open j F
  obtain ⟨w, ⟨hwI, hwB⟩, hwD⟩ := dense_iff_inter_open.mp hD.2 _ hopen_int hne_int
  have hw_r : w ∈ Metric.ball y r :=
    Metric.ball_subset_ball (min_le_left r 1) hwB
  have hw_cb : w ∈ Metric.closedBall y 1 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right r 1) hwB)
  have hw_c : w ∈ S.cutComplement (j.1 + 1) := by
    intro hmem
    obtain ⟨k, hk, hmem'⟩ := Set.mem_iUnion₂.mp hmem
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | hkeq
    · have hw_cj : w ∈ S.cutComplement j.1 := by
        rw [hY_eq, hY_prop.2.2.2] at hwI
        exact connectedComponentIn_subset _ _ hwI
      exact hw_cj (Set.mem_iUnion₂.mpr ⟨k, hklt, hmem'⟩)
    · have hkj : k = j := Fin.ext hkeq
      subst hkj
      obtain ⟨a, hwa⟩ := Set.mem_iUnion.mp hmem'
      have haF : a ∈ F := hfin.mem_toFinset.mpr ⟨w, hw_cb, hwa⟩
      have hnot := Set.mem_iInter₂.mp hwD a haF
      exact hnot hwa
  exact ⟨w, ⟨hwI, hw_r⟩, hw_c⟩

/-- Every point of `Y` lies in some subchamber `v : S.SubChamber j Y`. -/
private theorem cover_subChambers {j : Fin N} {Y : Set X}
    (hY : Y ∈ S.stageChambers j.1) : ∀ y ∈ Y, ∃ v : S.SubChamber j Y, y ∈ v.1 := by
  classical
  have : ProperSpace X := S.proper
  intro y hy
  have hcomp : IsCompact (Metric.closedBall y 1) := isCompact_closedBall y 1
  have hfin := S.locally_finite j (Metric.closedBall y 1) hcomp
  let F := hfin.toFinset
  have hseq : ∀ n : ℕ, ∃ w ∈ interior Y ∩ Metric.ball y (min (1 / ((n : ℝ) + 1)) 1),
      w ∈ S.cutComplement (j.1 + 1) := fun n =>
    S.exists_mem_cutComplement_succ_near hY hy (lt_min (by positivity) zero_lt_one)
  choose w hwB hwc using hseq
  let v : ℕ → S.SubChamber j Y := fun n => S.subChamberOfPt hY (hwB n).1 (hwc n)
  let sig : ℕ → (F → Bool) := fun n a => S.subChamberSign j (v n) a.1
  have hinf_fiber : ∃ s : F → Bool, {n : ℕ | sig n = s}.Infinite := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℕ) = ⋃ s : F → Bool, {n : ℕ | sig n = s} := by
      ext n; simp
    have hfin_u : (Set.univ : Set ℕ).Finite := by
      rw [huniv]; exact Set.finite_iUnion hall
    exact Set.infinite_univ hfin_u
  obtain ⟨s, hs_inf⟩ := hinf_fiber
  obtain ⟨n₀, hn₀⟩ := hs_inf.nonempty
  have hv_eq : ∀ n ∈ {n : ℕ | sig n = s}, v n = v n₀ := by
    intro n hn
    apply S.subChamber_eq_of_sign_eq hY
    intro a
    by_cases haF : a ∈ F
    · have h1 : sig n ⟨a, haF⟩ = s ⟨a, haF⟩ := congrFun hn ⟨a, haF⟩
      have h2 : sig n₀ ⟨a, haF⟩ = s ⟨a, haF⟩ := congrFun hn₀ ⟨a, haF⟩
      exact h1.trans h2.symm
    · -- `Metric.ball y 1` is connected and disjoint from `W_a`
      have hball_disj : ∀ z ∈ Metric.ball y 1, z ∉ (S.walls j a).wall := by
        intro z hz hzw
        exact haF (hfin.mem_toFinset.mpr ⟨z, Metric.ball_subset_closedBall hz, hzw⟩)
      have hwn : w n ∈ Metric.ball y 1 := Metric.ball_subset_ball (min_le_right _ 1) (hwB n).2
      have hwn0 : w n₀ ∈ Metric.ball y 1 := Metric.ball_subset_ball (min_le_right _ 1) (hwB n₀).2
      have hconn : IsPreconnected (Metric.ball y 1) :=
        geodConvex_isPreconnected S.cat0 (ball_geodConvex S.cat0 y 1)
      have hsub_pn : Metric.ball y 1 ⊆ (S.walls j a).pos ∪ (S.walls j a).neg := by
        intro z hz
        have hcov : z ∈ (S.walls j a).wall ∪ (S.walls j a).pos ∪ (S.walls j a).neg := by
          rw [(S.walls j a).partition]; trivial
        rcases hcov with (hw | hp) | hn'
        · exact absurd hw (hball_disj z hz)
        · exact Or.inl hp
        · exact Or.inr hn'
      have hiff : w n ∈ (S.walls j a).pos ↔ w n₀ ∈ (S.walls j a).pos := by
        constructor <;> intro hpos
        · by_contra hnp
          have hneg : w n₀ ∈ (S.walls j a).neg := (hsub_pn hwn0).resolve_left hnp
          obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j a).pos (S.walls j a).neg
            (S.walls j a).pos_open (S.walls j a).neg_open hsub_pn ⟨w n, hwn, hpos⟩ ⟨w n₀, hwn0, hneg⟩
          exact Set.disjoint_left.mp (S.walls j a).disj_pos_neg hz1 hz2
        · by_contra hnp
          have hneg : w n ∈ (S.walls j a).neg := (hsub_pn hwn).resolve_left hnp
          obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j a).pos (S.walls j a).neg
            (S.walls j a).pos_open (S.walls j a).neg_open hsub_pn ⟨w n₀, hwn0, hpos⟩ ⟨w n, hwn, hneg⟩
          exact Set.disjoint_left.mp (S.walls j a).disj_pos_neg hz1 hz2
      have h1 := S.subChamber_sign_iff_mem_pos (v n) (S.mem_interior_subChamberOfPt hY (hwB n).1 (hwc n)) a
      have h2 := S.subChamber_sign_iff_mem_pos (v n₀) (S.mem_interior_subChamberOfPt hY (hwB n₀).1 (hwc n₀)) a
      cases hsn : S.subChamberSign j (v n) a <;> cases hsn0 : S.subChamberSign j (v n₀) a
      · rfl
      · exact absurd (h1.mpr (hiff.mpr (h2.mp hsn0))) (by rw [hsn]; simp)
      · exact absurd (h2.mpr (hiff.mp (h1.mp hsn))) (by rw [hsn0]; simp)
      · rfl
  refine ⟨v n₀, ?_⟩
  have hcl : IsClosed (v n₀).1 := by
    obtain ⟨_, _, hv_eq⟩ := (v n₀).2.1
    rw [hv_eq]; exact isClosed_closure
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hnI, hngt⟩ := hs_inf.exists_gt (Nat.ceil (1 / ε))
  have hwn_mem : w n ∈ (v n₀).1 := by
    have : w n ∈ interior (v n).1 := S.mem_interior_subChamberOfPt hY (hwB n).1 (hwc n)
    rw [hv_eq n hnI] at this
    exact interior_subset this
  refine ⟨w n, hwn_mem, ?_⟩
  have hdist : dist (w n) y < 1 / ((n : ℝ) + 1) :=
    Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ 1) (hwB n).2)
  have hsmall : 1 / ((n : ℝ) + 1) < ε := by
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / ε) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (Nat.lt_succ_of_lt hngt)
    have h3 : 1 / ε < (n : ℝ) + 1 := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have := (div_lt_iff₀ hε).mp h3
    linarith
  rw [dist_comm]
  exact hdist.trans hsmall

/-- Every wall `a` labels at most one undirected edge of `S.dualGraph j Y`. -/
private theorem edge_unique_of_diffWall {j : Fin N} {Y : Set X}
    (hY : Y ∈ S.stageChambers j.1) {u₁ v₁ u₂ v₂ : S.SubChamber j Y} {a : S.idx j}
    (h1 : S.diffWalls j u₁ v₁ = {a}) (h2 : S.diffWalls j u₂ v₂ = {a}) :
    s(u₁, v₁) = s(u₂, v₂) := by
  -- Helper for aligned orientation: if `sign u₁ a = sign u₂ a` then `u₁ = u₂ ∧ v₁ = v₂`
  have haligned : ∀ {p₁ q₁ p₂ q₂ : S.SubChamber j Y},
      S.diffWalls j p₁ q₁ = {a} → S.diffWalls j p₂ q₂ = {a} →
      S.subChamberSign j p₁ a = S.subChamberSign j p₂ a → p₁ = p₂ ∧ q₁ = q₂ := by
    intro p₁ q₁ p₂ q₂ hpq1 hpq2 hsign_a
    obtain ⟨x₁, hx₁⟩ := S.subChamber_interior_nonempty p₁
    obtain ⟨y₁, hy₁⟩ := S.subChamber_interior_nonempty q₁
    obtain ⟨x₂, hx₂⟩ := S.subChamber_interior_nonempty p₂
    obtain ⟨y₂, hy₂⟩ := S.subChamber_interior_nonempty q₂
    -- Find crossing points `w₁ ∈ seg x₁ y₁ ∩ W_a` and `w₂ ∈ seg x₂ y₂ ∩ W_a`
    have hcross : ∀ {p q : S.SubChamber j Y} {x y : X},
        x ∈ interior p.1 → y ∈ interior q.1 → S.diffWalls j p q = {a} →
        ∃ w ∈ seg x y, w ∈ (S.walls j a).wall := by
      intro p q x y hx hy hpq
      have hne_sign : S.subChamberSign j p a ≠ S.subChamberSign j q a := by
        have : a ∈ S.diffWalls j p q := by rw [hpq]; exact Set.mem_singleton a
        exact this
      obtain ⟨c, hc0, hc1, hc⟩ := S.cat0.geodesic x y
      have hc_cont : ContinuousOn c (Set.Icc 0 (dist x y)) := by
        intro t ht
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        exact ⟨ε, hε, fun s hs hst => by rw [hc s hs t ht]; exact hst⟩
      have hconn : IsPreconnected (c '' Set.Icc 0 (dist x y)) :=
        isPreconnected_Icc.image c hc_cont
      by_contra hno
      push Not at hno
      have hdisj_w : ∀ z ∈ c '' Set.Icc 0 (dist x y), z ∉ (S.walls j a).wall := by
        rintro _ ⟨t, ht, rfl⟩
        apply hno (c t)
        change dist x (c t) + dist (c t) y = dist x y
        have h1' := hc 0 ⟨le_rfl, dist_nonneg⟩ t ht
        have h2' := hc t ht (dist x y) ⟨dist_nonneg, le_rfl⟩
        rw [hc0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1'
        rw [hc1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2'
        linarith
      have hsub : c '' Set.Icc 0 (dist x y) ⊆ (S.walls j a).pos ∪ (S.walls j a).neg := by
        intro z hz
        have hcov : z ∈ (S.walls j a).wall ∪ (S.walls j a).pos ∪ (S.walls j a).neg := by
          rw [(S.walls j a).partition]; trivial
        rcases hcov with (hw | hp') | hn'
        · exact absurd hw (hdisj_w z hz)
        · exact Or.inl hp'
        · exact Or.inr hn'
      have hx_img : x ∈ c '' Set.Icc 0 (dist x y) := ⟨0, ⟨le_rfl, dist_nonneg⟩, hc0⟩
      have hy_img : y ∈ c '' Set.Icc 0 (dist x y) := ⟨dist x y, ⟨dist_nonneg, le_rfl⟩, hc1⟩
      cases hsp : S.subChamberSign j p a <;> cases hsq : S.subChamberSign j q a
      · exact hne_sign (hsp.trans hsq.symm)
      · have hx_neg := (S.subChamber_sign_false_iff_mem_neg p hx a).mp hsp
        have hy_pos := (S.subChamber_sign_iff_mem_pos q hy a).mp hsq
        obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j a).pos (S.walls j a).neg
          (S.walls j a).pos_open (S.walls j a).neg_open hsub ⟨y, hy_img, hy_pos⟩ ⟨x, hx_img, hx_neg⟩
        exact Set.disjoint_left.mp (S.walls j a).disj_pos_neg hz1 hz2
      · have hx_pos := (S.subChamber_sign_iff_mem_pos p hx a).mp hsp
        have hy_neg := (S.subChamber_sign_false_iff_mem_neg q hy a).mp hsq
        obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j a).pos (S.walls j a).neg
          (S.walls j a).pos_open (S.walls j a).neg_open hsub ⟨x, hx_img, hx_pos⟩ ⟨y, hy_img, hy_neg⟩
        exact Set.disjoint_left.mp (S.walls j a).disj_pos_neg hz1 hz2
      · exact hne_sign (hsp.trans hsq.symm)
    obtain ⟨w₁, hw₁_seg, hw₁_wall⟩ := hcross hx₁ hy₁ hpq1
    obtain ⟨w₂, hw₂_seg, hw₂_wall⟩ := hcross hx₂ hy₂ hpq2
    have hsign_all : ∀ b : S.idx j, S.subChamberSign j p₁ b = S.subChamberSign j p₂ b := by
      intro b
      by_cases hba : b = a
      · rwa [hba]
      · have hb1 : S.subChamberSign j p₁ b = S.subChamberSign j q₁ b := by
          by_contra hne
          have : b ∈ S.diffWalls j p₁ q₁ := hne
          rw [hpq1, Set.mem_singleton_iff] at this
          exact hba this
        have hb2 : S.subChamberSign j p₂ b = S.subChamberSign j q₂ b := by
          by_contra hne
          have : b ∈ S.diffWalls j p₂ q₂ := hne
          rw [hpq2, Set.mem_singleton_iff] at this
          exact hba this
        -- `w₁` lies on the same side of `W_b` as `x₁`, and `w₂` on the same side as `x₂`
        have hw1_side : w₁ ∈ sideOf (S.walls j b) x₁ := by
          have hx1_notw : x₁ ∉ (S.walls j b).wall := fun hw =>
            S.subChamber_interior_subset_cutComplement p₁ hx₁
              (Set.mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j.1, Set.mem_iUnion.mpr ⟨b, hw⟩⟩)
          have hx1_s : x₁ ∈ sideOf (S.walls j b) x₁ := mem_sideOf hx1_notw
          have hy1_s : y₁ ∈ sideOf (S.walls j b) x₁ := by
            unfold sideOf
            split_ifs with hpos
            · exact (S.subChamber_sign_iff_mem_pos q₁ hy₁ b).mp
                (hb1.symm.trans ((S.subChamber_sign_iff_mem_pos p₁ hx₁ b).mpr hpos))
            · have hf : S.subChamberSign j p₁ b = false := by
                cases hs : S.subChamberSign j p₁ b
                · rfl
                · exact absurd ((S.subChamber_sign_iff_mem_pos p₁ hx₁ b).mp hs) hpos
              exact (S.subChamber_sign_false_iff_mem_neg q₁ hy₁ b).mp (hb1.symm.trans hf)
          exact sideOf_geodConvex (S.walls j b) x₁ x₁ hx1_s y₁ hy1_s hw₁_seg
        have hw2_side : w₂ ∈ sideOf (S.walls j b) x₂ := by
          have hx2_notw : x₂ ∉ (S.walls j b).wall := fun hw =>
            S.subChamber_interior_subset_cutComplement p₂ hx₂
              (Set.mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j.1, Set.mem_iUnion.mpr ⟨b, hw⟩⟩)
          have hx2_s : x₂ ∈ sideOf (S.walls j b) x₂ := mem_sideOf hx2_notw
          have hy2_s : y₂ ∈ sideOf (S.walls j b) x₂ := by
            unfold sideOf
            split_ifs with hpos
            · exact (S.subChamber_sign_iff_mem_pos q₂ hy₂ b).mp
                (hb2.symm.trans ((S.subChamber_sign_iff_mem_pos p₂ hx₂ b).mpr hpos))
            · have hf : S.subChamberSign j p₂ b = false := by
                cases hs : S.subChamberSign j p₂ b
                · rfl
                · exact absurd ((S.subChamber_sign_iff_mem_pos p₂ hx₂ b).mp hs) hpos
              exact (S.subChamber_sign_false_iff_mem_neg q₂ hy₂ b).mp (hb2.symm.trans hf)
          exact sideOf_geodConvex (S.walls j b) x₂ x₂ hx2_s y₂ hy2_s hw₂_seg
        -- `W_a` is geodesically convex (hence preconnected) and disjoint from `W_b`!
        have hWa_conn : IsPreconnected (S.walls j a).wall :=
          geodConvex_isPreconnected S.cat0 (S.walls j a).wall_convex
        have hWa_sub : (S.walls j a).wall ⊆ (S.walls j b).pos ∪ (S.walls j b).neg := by
          intro z hz
          have hdisj := Set.disjoint_left.mp (S.pairwise_disjoint j a b (Ne.symm hba)) hz
          have hcov : z ∈ (S.walls j b).wall ∪ (S.walls j b).pos ∪ (S.walls j b).neg := by
            rw [(S.walls j b).partition]; trivial
          rcases hcov with (hw | hp') | hn'
          · exact absurd hw hdisj
          · exact Or.inl hp'
          · exact Or.inr hn'
        have hw_iff : w₁ ∈ (S.walls j b).pos ↔ w₂ ∈ (S.walls j b).pos := by
          constructor <;> intro hpos
          · by_contra hnp
            have hneg := (hWa_sub hw₂_wall).resolve_left hnp
            obtain ⟨z, _, hz1, hz2⟩ := hWa_conn (S.walls j b).pos (S.walls j b).neg
              (S.walls j b).pos_open (S.walls j b).neg_open hWa_sub
              ⟨w₁, hw₁_wall, hpos⟩ ⟨w₂, hw₂_wall, hneg⟩
            exact Set.disjoint_left.mp (S.walls j b).disj_pos_neg hz1 hz2
          · by_contra hnp
            have hneg := (hWa_sub hw₁_wall).resolve_left hnp
            obtain ⟨z, _, hz1, hz2⟩ := hWa_conn (S.walls j b).pos (S.walls j b).neg
              (S.walls j b).pos_open (S.walls j b).neg_open hWa_sub
              ⟨w₂, hw₂_wall, hpos⟩ ⟨w₁, hw₁_wall, hneg⟩
            exact Set.disjoint_left.mp (S.walls j b).disj_pos_neg hz1 hz2
        have hx_iff : x₁ ∈ (S.walls j b).pos ↔ x₂ ∈ (S.walls j b).pos := by
          have h1' : x₁ ∈ (S.walls j b).pos ↔ w₁ ∈ (S.walls j b).pos := by
            unfold sideOf at hw1_side
            split_ifs at hw1_side with hpos
            · exact ⟨fun _ => hw1_side, fun _ => hpos⟩
            · exact ⟨fun hp => absurd hp hpos,
                fun hwp => absurd hwp (fun h => Set.disjoint_left.mp (S.walls j b).disj_pos_neg h hw1_side)⟩
          have h2' : x₂ ∈ (S.walls j b).pos ↔ w₂ ∈ (S.walls j b).pos := by
            unfold sideOf at hw2_side
            split_ifs at hw2_side with hpos
            · exact ⟨fun _ => hw2_side, fun _ => hpos⟩
            · exact ⟨fun hp => absurd hp hpos,
                fun hwp => absurd hwp (fun h => Set.disjoint_left.mp (S.walls j b).disj_pos_neg h hw2_side)⟩
          exact h1'.trans (hw_iff.trans h2'.symm)
        have hs1 := S.subChamber_sign_iff_mem_pos p₁ hx₁ b
        have hs2 := S.subChamber_sign_iff_mem_pos p₂ hx₂ b
        cases hp1 : S.subChamberSign j p₁ b <;> cases hp2 : S.subChamberSign j p₂ b
        · rfl
        · exact absurd (hs1.mpr (hx_iff.mpr (hs2.mp hp2))) (by rw [hp1]; simp)
        · exact absurd (hs2.mpr (hx_iff.mp (hs1.mp hp1))) (by rw [hp2]; simp)
        · rfl
    have hp_eq : p₁ = p₂ := S.subChamber_eq_of_sign_eq hY hsign_all
    have hq_eq : q₁ = q₂ := by
      apply S.subChamber_eq_of_sign_eq hY
      intro b
      by_cases hba : b = a
      · subst hba
        have ha1 : S.subChamberSign j p₁ b ≠ S.subChamberSign j q₁ b := by
          have : b ∈ S.diffWalls j p₁ q₁ := by rw [hpq1]; exact Set.mem_singleton b
          exact this
        have ha2 : S.subChamberSign j p₂ b ≠ S.subChamberSign j q₂ b := by
          have : b ∈ S.diffWalls j p₂ q₂ := by rw [hpq2]; exact Set.mem_singleton b
          exact this
        rw [hp_eq] at ha1
        cases hs : S.subChamberSign j p₂ b <;> cases hq1 : S.subChamberSign j q₁ b <;>
          cases hq2 : S.subChamberSign j q₂ b <;> simp_all
      · have hb1 : S.subChamberSign j p₁ b = S.subChamberSign j q₁ b := by
          by_contra hne
          have : b ∈ S.diffWalls j p₁ q₁ := hne
          rw [hpq1, Set.mem_singleton_iff] at this; exact hba this
        have hb2 : S.subChamberSign j p₂ b = S.subChamberSign j q₂ b := by
          by_contra hne
          have : b ∈ S.diffWalls j p₂ q₂ := hne
          rw [hpq2, Set.mem_singleton_iff] at this; exact hba this
        rw [← hb1, ← hb2, hp_eq]
    exact ⟨hp_eq, hq_eq⟩
  have h2_sym : S.diffWalls j v₂ u₂ = {a} := by
    ext b; simp only [diffWalls, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have := Set.ext_iff.mp h2 b
    simp only [diffWalls, Set.mem_ofPred_eq, Set.mem_singleton_iff] at this
    tauto
  by_cases hsame : S.subChamberSign j u₁ a = S.subChamberSign j u₂ a
  · obtain ⟨hu, hv⟩ := haligned h1 h2 hsame
    rw [hu, hv]
  · have ha2 : S.subChamberSign j u₂ a ≠ S.subChamberSign j v₂ a := by
      have : a ∈ S.diffWalls j u₂ v₂ := by rw [h2]; exact Set.mem_singleton a
      exact this
    have hflip : S.subChamberSign j u₁ a = S.subChamberSign j v₂ a := by
      cases hu1 : S.subChamberSign j u₁ a <;> cases hu2 : S.subChamberSign j u₂ a <;>
        cases hv2 : S.subChamberSign j v₂ a <;> simp_all
    obtain ⟨hu, hv⟩ := haligned h1 h2_sym hflip
    rw [hu, hv, Sym2.eq_swap]

/-- `S.dualGraph j Y` is acyclic. -/
private theorem dualGraph_isAcyclic {j : Fin N} {Y : Set X}
    (hY : Y ∈ S.stageChambers j.1) : (S.dualGraph j Y).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj q =>
    have hnotmem : s(v, w) ∉ q.edges := by
      have hnodup := hc.isTrail.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    obtain ⟨a, ha⟩ := hadj
    have hpres : ∀ {x y : S.SubChamber j Y} (r : (S.dualGraph j Y).Walk x y),
        s(v, w) ∉ r.edges → S.subChamberSign j x a = S.subChamberSign j y a := by
      intro x y r
      induction r with
      | nil => intro _; rfl
      | @cons x z y hxz r' ih =>
        intro hnm
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnm
        obtain ⟨b, hb⟩ := hxz
        have hba : b ≠ a := by
          intro hEq
          subst hEq
          exact hnm.1 (S.edge_unique_of_diffWall hY hb ha).symm
        have hsign_xz : S.subChamberSign j x a = S.subChamberSign j z a := by
          by_contra hne
          have : a ∈ S.diffWalls j x z := hne
          rw [hb, Set.mem_singleton_iff] at this
          exact hba this.symm
        exact hsign_xz.trans (ih hnm.2)
    have hswv : S.subChamberSign j w a = S.subChamberSign j v a := hpres q hnotmem
    have hne : S.subChamberSign j v a ≠ S.subChamberSign j w a := by
      have : a ∈ S.diffWalls j v w := by rw [ha]; exact Set.mem_singleton a
      exact this
    exact hne hswv.symm

/-- Build a walk in `G` from a chain `f : Fin (k + 1) → V` of adjacent vertices. -/
private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V),
      (∀ r : Fin k, G.Adj (f r.castSucc) (f r.succ)) → G.Walk (f 0) (f (Fin.last k))
  | 0, _, _ => SimpleGraph.Walk.nil
  | k + 1, f, hadj =>
    SimpleGraph.Walk.cons (hadj 0)
      (walkOfChain (fun i : Fin (k + 1) => f i.succ) (fun r => hadj r.succ))

private theorem walkOfChain_length {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V) (hadj : ∀ r : Fin k, G.Adj (f r.castSucc) (f r.succ)),
      (walkOfChain f hadj).length = k
  | 0, _, _ => rfl
  | k + 1, f, hadj => by
    change (SimpleGraph.Walk.cons (hadj 0)
      (walkOfChain (fun i : Fin (k + 1) => f i.succ) (fun r => hadj r.succ))).length = k + 1
    rw [SimpleGraph.Walk.length_cons, walkOfChain_length]

private theorem walkOfChain_mem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V) (hadj : ∀ r : Fin k, G.Adj (f r.castSucc) (f r.succ))
      (z : V), z ∈ (walkOfChain f hadj).support → ∃ i : Fin (k + 1), f i = z
  | 0, f, _, z, hz => by
    change z ∈ (SimpleGraph.Walk.nil : G.Walk (f 0) (f 0)).support at hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, hz.symm⟩
  | k + 1, f, hadj, z, hz => by
    change z ∈ (SimpleGraph.Walk.cons (hadj 0)
      (walkOfChain (fun i : Fin (k + 1) => f i.succ) (fun r => hadj r.succ))).support at hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | htail
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := walkOfChain_mem_support (fun i : Fin (k + 1) => f i.succ)
        (fun r => hadj r.succ) z htail
      exact ⟨i.succ, hi⟩

/-- Lower bound: any walk in `S.dualGraph j Y` from `u` to `w` has length at least `|D_fin|`
for any finite subset `D_fin ⊆ S.diffWalls j u w`. -/
private theorem card_diffWalls_le_walk_length {j : Fin N} {Y : Set X} :
    ∀ {u w : S.SubChamber j Y} (q : (S.dualGraph j Y).Walk u w) (D : Finset (S.idx j)),
      (∀ a ∈ D, a ∈ S.diffWalls j u w) → D.card ≤ q.length := by
  classical
  intro u w q
  induction q with
  | nil =>
    intro D hD
    have hD_empty : D = ∅ := by
      ext a; simp only [Finset.notMem_empty, iff_false]
      intro ha; exact hD a ha rfl
    simp [hD_empty]
  | @cons u z w hadj q' ih =>
    intro D hD
    have ⟨b, hb⟩ := hadj
    let D' := D.erase b
    have hD' : ∀ a ∈ D', a ∈ S.diffWalls j z w := by
      intro a ha
      obtain ⟨hab, haD⟩ := Finset.mem_erase.mp ha
      have hne_uw : S.subChamberSign j u a ≠ S.subChamberSign j w a := hD a haD
      have heq_uz : S.subChamberSign j u a = S.subChamberSign j z a := by
        by_contra hne
        have : a ∈ S.diffWalls j u z := hne
        rw [hb, Set.mem_singleton_iff] at this
        exact hab this
      show S.subChamberSign j z a ≠ S.subChamberSign j w a
      rwa [← heq_uz]
    have h1 := ih D' hD'
    have h2 : D.card ≤ D'.card + 1 := by
      dsimp only [D']
      by_cases hbD : b ∈ D
      · rw [Finset.card_erase_of_mem hbD]; omega
      · rw [Finset.erase_eq_of_notMem hbD]; omega
    have hlen : (SimpleGraph.Walk.cons hadj q').length = q'.length + 1 := rfl
    omega

/-- Along any geodesic segment `[x, y]` between interior points `x ∈ interior u.1` and
`y ∈ interior w.1`, the ordered wall crossings produce a shortest walk `p` in `S.dualGraph j Y`
from `u` to `w` (hence `p.IsPath`) such that every vertex `z ∈ p.support` meets `seg x y`. -/
private theorem geodesic_shortest_walk {j : Fin N} {Y : Set X}
    (hY : Y ∈ S.stageChambers j.1) {u w : S.SubChamber j Y}
    {x y : X} (hx : x ∈ interior u.1) (hy : y ∈ interior w.1) :
    ∃ p : (S.dualGraph j Y).Walk u w,
      p.length = (S.dualGraph j Y).dist u w ∧
      ∀ z ∈ p.support, (seg x y ∩ interior z.1).Nonempty := by
  classical
  obtain ⟨c, hc0, hc1, hc⟩ := S.cat0.geodesic x y
  set d := dist x y
  have hd_nn : 0 ≤ d := dist_nonneg
  have hc_cont : ContinuousOn c (Set.Icc 0 d) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    exact ⟨ε, hε, fun s hs hst => by rw [hc s hs t ht]; exact hst⟩
  have hc_seg : ∀ t ∈ Set.Icc 0 d, c t ∈ seg x y := by
    intro t ht
    change dist x (c t) + dist (c t) y = d
    have h1 := hc 0 ⟨le_rfl, hd_nn⟩ t ht
    have h2 := hc t ht d ⟨hd_nn, le_rfl⟩
    rw [hc0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
    rw [hc1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2
    linarith
  have hxY : x ∈ interior Y := interior_mono u.2.2 hx
  have hyY : y ∈ interior Y := interior_mono w.2.2 hy
  have hY_int_conv : GeodConvex (interior Y) := by
    obtain ⟨xY, hxY0, rfl⟩ := hY
    have hp := S.open_chamber_properties hxY0
    rw [hp.2.2.2]; exact hp.2.1
  have hc_intY : ∀ t ∈ Set.Icc 0 d, c t ∈ interior Y := fun t ht =>
    hY_int_conv x hxY y hyY (hc_seg t ht)
  -- Local finiteness of walls crossing `c '' [0, d]`
  have hcomp_img : IsCompact (c '' Set.Icc 0 d) := isCompact_Icc.image_of_continuousOn hc_cont
  have hfin_cross := S.locally_finite j (c '' Set.Icc 0 d) hcomp_img
  -- Exact equivalence: `a ∈ diffWalls j u w ↔ (c '' [0, d] ∩ W_a).Nonempty`
  have hcross_iff : ∀ a : S.idx j,
      a ∈ S.diffWalls j u w ↔ (c '' Set.Icc 0 d ∩ (S.walls j a).wall).Nonempty := by
    intro a
    constructor
    · intro hne
      by_contra hno
      have hdisj : ∀ z ∈ c '' Set.Icc 0 d, z ∉ (S.walls j a).wall := fun z hz hzw =>
        hno ⟨z, hz, hzw⟩
      have hconn : IsPreconnected (c '' Set.Icc 0 d) := isPreconnected_Icc.image c hc_cont
      have hsub : c '' Set.Icc 0 d ⊆ (S.walls j a).pos ∪ (S.walls j a).neg := by
        intro z hz
        have hcov : z ∈ (S.walls j a).wall ∪ (S.walls j a).pos ∪ (S.walls j a).neg := by
          rw [(S.walls j a).partition]; trivial
        rcases hcov with (hw' | hp') | hn'
        · exact absurd hw' (hdisj z hz)
        · exact Or.inl hp'
        · exact Or.inr hn'
      have hx_img : x ∈ c '' Set.Icc 0 d := ⟨0, ⟨le_rfl, hd_nn⟩, hc0⟩
      have hy_img : y ∈ c '' Set.Icc 0 d := ⟨d, ⟨hd_nn, le_rfl⟩, hc1⟩
      cases hsu : S.subChamberSign j u a <;> cases hsw : S.subChamberSign j w a
      · exact hne (hsu.trans hsw.symm)
      · obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j a).pos (S.walls j a).neg
          (S.walls j a).pos_open (S.walls j a).neg_open hsub
          ⟨y, hy_img, (S.subChamber_sign_iff_mem_pos w hy a).mp hsw⟩
          ⟨x, hx_img, (S.subChamber_sign_false_iff_mem_neg u hx a).mp hsu⟩
        exact Set.disjoint_left.mp (S.walls j a).disj_pos_neg hz1 hz2
      · obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j a).pos (S.walls j a).neg
          (S.walls j a).pos_open (S.walls j a).neg_open hsub
          ⟨x, hx_img, (S.subChamber_sign_iff_mem_pos u hx a).mp hsu⟩
          ⟨y, hy_img, (S.subChamber_sign_false_iff_mem_neg w hy a).mp hsw⟩
        exact Set.disjoint_left.mp (S.walls j a).disj_pos_neg hz1 hz2
      · exact hne (hsu.trans hsw.symm)
    · rintro ⟨_, ⟨t, ht, rfl⟩, htw⟩
      by_contra hsame
      have hsame' : S.subChamberSign j u a = S.subChamberSign j w a := by
        simpa [diffWalls] using hsame
      have hx_notw : x ∉ (S.walls j a).wall := fun hw' =>
        S.subChamber_interior_subset_cutComplement u hx
          (Set.mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j.1, Set.mem_iUnion.mpr ⟨a, hw'⟩⟩)
      have hx_s : x ∈ sideOf (S.walls j a) x := mem_sideOf hx_notw
      have hy_s : y ∈ sideOf (S.walls j a) x := by
        unfold sideOf
        split_ifs with hpos
        · exact (S.subChamber_sign_iff_mem_pos w hy a).mp
            (hsame'.symm.trans ((S.subChamber_sign_iff_mem_pos u hx a).mpr hpos))
        · have hf : S.subChamberSign j u a = false := by
            cases hs : S.subChamberSign j u a
            · rfl
            · exact absurd ((S.subChamber_sign_iff_mem_pos u hx a).mp hs) hpos
          exact (S.subChamber_sign_false_iff_mem_neg w hy a).mp (hsame'.symm.trans hf)
      have hct_s := sideOf_geodConvex (S.walls j a) x x hx_s y hy_s (hc_seg t ht)
      exact Set.disjoint_left.mp (sideOf_disjoint_wall (S.walls j a) x) hct_s htw
  let D_fin : Finset (S.idx j) := hfin_cross.toFinset
  have hD_mem : ∀ a : S.idx j, a ∈ D_fin ↔ a ∈ S.diffWalls j u w := fun a => by
    rw [hfin_cross.mem_toFinset, hcross_iff a]; rfl
  -- Handle `D_fin = ∅` first: then `u = w`, trivial nil walk!
  by_cases hD_empty : D_fin = ∅
  · have huw : u = w := S.subChamber_eq_of_sign_eq hY fun a => by
      by_contra hne
      have : a ∈ D_fin := (hD_mem a).mpr hne
      rw [hD_empty] at this; exact Finset.notMem_empty a this
    subst huw
    refine ⟨SimpleGraph.Walk.nil, by simp, fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨x, ⟨by simp [seg], hx⟩⟩
  · -- Nonempty `D_fin`: crossing intervals `I a = [lo a, hi a] ⊆ (0, d)` are pairwise disjoint
    let I : S.idx j → Set ℝ := fun a => {t ∈ Set.Icc 0 d | c t ∈ (S.walls j a).wall}
    let lo : S.idx j → ℝ := fun a => sInf (I a)
    let hi : S.idx j → ℝ := fun a => sSup (I a)
    have hI_closed : ∀ a, IsClosed (I a) := fun a =>
      hc_cont.preimage_isClosed_of_isClosed isClosed_Icc (S.walls j a).wall_closed
    have hI_ne : ∀ a ∈ D_fin, (I a).Nonempty := fun a ha => by
      obtain ⟨_, ⟨t, ht, rfl⟩, htw⟩ := (hcross_iff a).mp ((hD_mem a).mp ha)
      exact ⟨t, ht, htw⟩
    have hI_bddBelow : ∀ a, BddBelow (I a) := fun _ => ⟨0, fun _ ht => ht.1.1⟩
    have hI_bddAbove : ∀ a, BddAbove (I a) := fun _ => ⟨d, fun _ ht => ht.1.2⟩
    have hlo_mem : ∀ a ∈ D_fin, lo a ∈ I a := fun a ha =>
      (hI_closed a).csInf_mem (hI_ne a ha) (hI_bddBelow a)
    have hhi_mem : ∀ a ∈ D_fin, hi a ∈ I a := fun a ha =>
      (hI_closed a).csSup_mem (hI_ne a ha) (hI_bddAbove a)
    have hlo_le_hi : ∀ a ∈ D_fin, lo a ≤ hi a := fun a ha =>
      le_csSup (hI_bddAbove a) (hlo_mem a ha)
    have hlo_pos : ∀ a ∈ D_fin, 0 < lo a := fun a ha => by
      have hmem := hlo_mem a ha
      refine lt_of_le_of_ne hmem.1.1 fun h0 => ?_
      have hxw : x ∈ (S.walls j a).wall := by rw [← hc0, h0]; exact hmem.2
      exact S.subChamber_interior_subset_cutComplement u hx
        (Set.mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j.1, Set.mem_iUnion.mpr ⟨a, hxw⟩⟩)
    have hhi_lt_d : ∀ a ∈ D_fin, hi a < d := fun a ha => by
      have hmem := hhi_mem a ha
      refine lt_of_le_of_ne hmem.1.2 fun hd => ?_
      have hyw : y ∈ (S.walls j a).wall := by rw [← hc1, ← hd]; exact hmem.2
      exact S.subChamber_interior_subset_cutComplement w hy
        (Set.mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j.1, Set.mem_iUnion.mpr ⟨a, hyw⟩⟩)
    have hI_eq_Icc : ∀ a ∈ D_fin, I a = Set.Icc (lo a) (hi a) := fun a ha => by
      apply Set.Subset.antisymm
      · exact fun t ht => ⟨csInf_le (hI_bddBelow a) ht, le_csSup (hI_bddAbove a) ht⟩
      · intro t ⟨ht1, ht2⟩
        have hlo' := hlo_mem a ha
        have hhi' := hhi_mem a ha
        have ht_Icc : t ∈ Set.Icc 0 d := ⟨hlo'.1.1.trans ht1, ht2.trans hhi'.1.2⟩
        refine ⟨ht_Icc, (S.walls j a).wall_convex (c (lo a)) hlo'.2 (c (hi a)) hhi'.2 ?_⟩
        change dist (c (lo a)) (c t) + dist (c t) (c (hi a)) = dist (c (lo a)) (c (hi a))
        rw [hc (lo a) hlo'.1 t ht_Icc, hc t ht_Icc (hi a) hhi'.1, hc (lo a) hlo'.1 (hi a) hhi'.1,
            abs_of_nonpos (sub_nonpos.mpr ht1), abs_of_nonpos (sub_nonpos.mpr ht2),
            abs_of_nonpos (sub_nonpos.mpr (ht1.trans ht2))]
        ring
    have hdisj_order : ∀ a ∈ D_fin, ∀ b ∈ D_fin, a ≠ b → hi a < lo b ∨ hi b < lo a := by
      intro a ha b hb hab
      by_contra hnot
      push Not at hnot
      set t₀ := max (lo a) (lo b)
      have ht0_a : t₀ ∈ I a := by
        rw [hI_eq_Icc a ha]; exact ⟨le_max_left _ _, max_le (hlo_le_hi a ha) hnot.1⟩
      have ht0_b : t₀ ∈ I b := by
        rw [hI_eq_Icc b hb]; exact ⟨le_max_right _ _, max_le hnot.2 (hlo_le_hi b hb)⟩
      exact Set.disjoint_left.mp (S.pairwise_disjoint j a b hab) ht0_a.2 ht0_b.2
    have hlo_inj : Set.InjOn lo (D_fin : Set (S.idx j)) := by
      intro a ha b hb heq
      by_contra hab
      rcases hdisj_order a ha b hb hab with hlt | hlt
      · linarith [hlo_le_hi a ha]
      · linarith [hlo_le_hi b hb]
    -- Sort `D_fin` strictly by `lo` using `Finset.orderEmbOfFin` on `D_fin.image lo`
    set k := D_fin.card
    have hk_pos : 0 < k := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hD_empty)
    have himg_card : (D_fin.image lo).card = k := Finset.card_image_of_injOn hlo_inj
    let e : Fin k ↪o ℝ := (D_fin.image lo).orderEmbOfFin himg_card
    have he_mem : ∀ r : Fin k, ∃ a ∈ D_fin, lo a = e r := fun r => by
      have : e r ∈ D_fin.image lo := Finset.orderEmbOfFin_mem (D_fin.image lo) himg_card r
      exact Finset.mem_image.mp this
    choose aseq haseq_mem haseq_lo using he_mem
    have haseq_surj : ∀ a ∈ D_fin, ∃ r : Fin k, aseq r = a := fun a ha => by
      have hloa : lo a ∈ D_fin.image lo := Finset.mem_image_of_mem lo ha
      have hr : lo a ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hloa
      obtain ⟨r, hr_eq⟩ := hr
      exact ⟨r, hlo_inj (haseq_mem r) ha ((haseq_lo r).trans hr_eq)⟩
    have haseq_strict : ∀ {r₁ r₂ : Fin k}, r₁ < r₂ → hi (aseq r₁) < lo (aseq r₂) := by
      intro r₁ r₂ hlt
      have hlo_lt : lo (aseq r₁) < lo (aseq r₂) := by
        rw [haseq_lo r₁, haseq_lo r₂]; exact e.strictMono hlt
      have hne : aseq r₁ ≠ aseq r₂ := fun h => by rw [h] at hlo_lt; exact lt_irrefl _ hlo_lt
      rcases hdisj_order _ (haseq_mem r₁) _ (haseq_mem r₂) hne with h1 | h2
      · exact h1
      · linarith [hlo_le_hi _ (haseq_mem r₂)]
    -- Midpoints `m : Fin (k + 1) → ℝ` strictly separating all crossing intervals
    let m : Fin (k + 1) → ℝ := fun i =>
      if h0 : i.1 = 0 then 0
      else if hlt : i.1 < k then (hi (aseq ⟨i.1 - 1, by omega⟩) + lo (aseq ⟨i.1, hlt⟩)) / 2
      else d
    have hm_Icc : ∀ i : Fin (k + 1), m i ∈ Set.Icc 0 d := by
      intro i
      simp only [m]
      split_ifs with h0 hlt
      · exact ⟨le_rfl, hd_nn⟩
      · have h1 := hlo_pos _ (haseq_mem ⟨i.1 - 1, by omega⟩)
        have h2 := hlo_le_hi _ (haseq_mem ⟨i.1 - 1, by omega⟩)
        have h3 := haseq_strict (show (⟨i.1 - 1, by omega⟩ : Fin k) < ⟨i.1, hlt⟩ from
          Fin.mk_lt_mk.mpr (by omega))
        have h4 := hlo_le_hi _ (haseq_mem ⟨i.1, hlt⟩)
        have h5 := hhi_lt_d _ (haseq_mem ⟨i.1, hlt⟩)
        exact ⟨by linarith, by linarith⟩
      · exact ⟨hd_nn, le_rfl⟩
    have hm_left : ∀ (i : Fin (k + 1)) (r : Fin k), r.1 < i.1 → hi (aseq r) < m i := by
      intro i r hri
      simp only [m]
      split_ifs with h0 hlt
      · omega
      · have hmid := haseq_strict (show (⟨i.1 - 1, by omega⟩ : Fin k) < ⟨i.1, hlt⟩ from
          Fin.mk_lt_mk.mpr (by omega))
        rcases eq_or_lt_of_le (show r.1 ≤ i.1 - 1 by omega) with heq | hlt'
        · have hreq : r = ⟨i.1 - 1, by omega⟩ := Fin.ext heq
          rw [hreq]; linarith
        · have hstep := haseq_strict (show r < ⟨i.1 - 1, by omega⟩ from hlt')
          have hle := hlo_le_hi _ (haseq_mem ⟨i.1 - 1, by omega⟩)
          linarith
      · exact hhi_lt_d _ (haseq_mem r)
    have hm_right : ∀ (i : Fin (k + 1)) (r : Fin k), i.1 ≤ r.1 → m i < lo (aseq r) := by
      intro i r hir
      simp only [m]
      split_ifs with h0 hlt
      · exact hlo_pos _ (haseq_mem r)
      · have hmid := haseq_strict (show (⟨i.1 - 1, by omega⟩ : Fin k) < ⟨i.1, hlt⟩ from
          Fin.mk_lt_mk.mpr (by omega))
        rcases eq_or_lt_of_le hir with heq | hlt'
        · have hreq : r = ⟨i.1, hlt⟩ := Fin.ext heq.symm
          rw [hreq]; linarith
        · have hstep := haseq_strict (show (⟨i.1, hlt⟩ : Fin k) < r from hlt')
          have hle := hlo_le_hi _ (haseq_mem ⟨i.1, hlt⟩)
          linarith
      · omega
    -- Each `c (m i)` lies in `S.cutComplement (j + 1)`
    have hcm_c : ∀ i : Fin (k + 1), c (m i) ∈ S.cutComplement (j.1 + 1) := by
      intro i hmem
      obtain ⟨s, hs, hmem'⟩ := Set.mem_iUnion₂.mp hmem
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | hseq
      · have hcm_Y := hc_intY (m i) (hm_Icc i)
        obtain ⟨xY, hxY0, hY_eq⟩ := hY
        have hY_prop := S.open_chamber_properties hxY0
        rw [hY_eq, hY_prop.2.2.2] at hcm_Y
        exact connectedComponentIn_subset _ _ hcm_Y (Set.mem_iUnion₂.mpr ⟨s, hslt, hmem'⟩)
      · have hsj : s = j := Fin.ext hseq
        subst hsj
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hmem'
        have haD : a ∈ D_fin := (hD_mem a).mpr ((hcross_iff a).mpr
          ⟨c (m i), ⟨m i, hm_Icc i, rfl⟩, ha⟩)
        obtain ⟨r, rfl⟩ := haseq_surj a haD
        have hm_in_I : m i ∈ Set.Icc (lo (aseq r)) (hi (aseq r)) := by
          rw [← hI_eq_Icc _ haD]; exact ⟨hm_Icc i, ha⟩
        by_cases hri : r.1 < i.1
        · linarith [hm_left i r hri, hm_in_I.2]
        · linarith [hm_right i r (Nat.le_of_not_lt hri), hm_in_I.1]
    -- Sequence of subchambers `vseq i` containing `c (m i)`
    let vseq : Fin (k + 1) → S.SubChamber j Y := fun i =>
      S.subChamberOfPt hY (hc_intY (m i) (hm_Icc i)) (hcm_c i)
    -- Sign of `vseq i` on every wall `a`
    have hvseq_sign_notD : ∀ (i : Fin (k + 1)) (a : S.idx j), a ∉ D_fin →
        S.subChamberSign j (vseq i) a = S.subChamberSign j u a := by
      intro i a haD
      have hdisj : ∀ z ∈ c '' Set.Icc 0 d, z ∉ (S.walls j a).wall := fun z hz hzw =>
        haD ((hD_mem a).mpr ((hcross_iff a).mpr ⟨z, hz, hzw⟩))
      have hconn : IsPreconnected (c '' Set.Icc 0 d) := isPreconnected_Icc.image c hc_cont
      have hsub : c '' Set.Icc 0 d ⊆ (S.walls j a).pos ∪ (S.walls j a).neg := by
        intro z hz
        have hcov : z ∈ (S.walls j a).wall ∪ (S.walls j a).pos ∪ (S.walls j a).neg := by
          rw [(S.walls j a).partition]; trivial
        rcases hcov with (hw' | hp') | hn'
        · exact absurd hw' (hdisj z hz)
        · exact Or.inl hp'
        · exact Or.inr hn'
      have hmi_img : c (m i) ∈ c '' Set.Icc 0 d := ⟨m i, hm_Icc i, rfl⟩
      have hx_img : x ∈ c '' Set.Icc 0 d := ⟨0, ⟨le_rfl, hd_nn⟩, hc0⟩
      have hiff : c (m i) ∈ (S.walls j a).pos ↔ x ∈ (S.walls j a).pos := by
        constructor <;> intro hpos
        · by_contra hnp
          obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j a).pos (S.walls j a).neg
            (S.walls j a).pos_open (S.walls j a).neg_open hsub
            ⟨c (m i), hmi_img, hpos⟩ ⟨x, hx_img, (hsub hx_img).resolve_left hnp⟩
          exact Set.disjoint_left.mp (S.walls j a).disj_pos_neg hz1 hz2
        · by_contra hnp
          obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j a).pos (S.walls j a).neg
            (S.walls j a).pos_open (S.walls j a).neg_open hsub
            ⟨x, hx_img, hpos⟩ ⟨c (m i), hmi_img, (hsub hmi_img).resolve_left hnp⟩
          exact Set.disjoint_left.mp (S.walls j a).disj_pos_neg hz1 hz2
      have h1 := S.subChamber_sign_iff_mem_pos (vseq i)
        (S.mem_interior_subChamberOfPt hY (hc_intY (m i) (hm_Icc i)) (hcm_c i)) a
      have h2 := S.subChamber_sign_iff_mem_pos u hx a
      cases hs1 : S.subChamberSign j (vseq i) a <;> cases hs2 : S.subChamberSign j u a
      · rfl
      · exact absurd (h1.mpr (hiff.mpr (h2.mp hs2))) (by rw [hs1]; simp)
      · exact absurd (h2.mpr (hiff.mp (h1.mp hs1))) (by rw [hs2]; simp)
      · rfl
    have hvseq_sign_right : ∀ (i : Fin (k + 1)) (r : Fin k), i.1 ≤ r.1 →
        S.subChamberSign j (vseq i) (aseq r) = S.subChamberSign j u (aseq r) := by
      intro i r hir
      have hlt := hm_right i r hir
      have hsub_Icc : Set.Icc 0 (m i) ⊆ Set.Icc 0 d := fun t ht => ⟨ht.1, ht.2.trans (hm_Icc i).2⟩
      have hconn : IsPreconnected (c '' Set.Icc 0 (m i)) :=
        isPreconnected_Icc.image c (hc_cont.mono hsub_Icc)
      have hdisj : ∀ z ∈ c '' Set.Icc 0 (m i), z ∉ (S.walls j (aseq r)).wall := by
        rintro _ ⟨t, ht, rfl⟩ htw
        have ht_in_I : t ∈ Set.Icc (lo (aseq r)) (hi (aseq r)) := by
          rw [← hI_eq_Icc _ (haseq_mem r)]; exact ⟨hsub_Icc ht, htw⟩
        linarith [ht.2, ht_in_I.1]
      have hsub : c '' Set.Icc 0 (m i) ⊆ (S.walls j (aseq r)).pos ∪ (S.walls j (aseq r)).neg := by
        intro z hz
        have hcov : z ∈ (S.walls j (aseq r)).wall ∪ (S.walls j (aseq r)).pos ∪
            (S.walls j (aseq r)).neg := by rw [(S.walls j (aseq r)).partition]; trivial
        rcases hcov with (hw' | hp') | hn'
        · exact absurd hw' (hdisj z hz)
        · exact Or.inl hp'
        · exact Or.inr hn'
      have hmi_img : c (m i) ∈ c '' Set.Icc 0 (m i) := ⟨m i, ⟨(hm_Icc i).1, le_rfl⟩, rfl⟩
      have hx_img : x ∈ c '' Set.Icc 0 (m i) := ⟨0, ⟨le_rfl, (hm_Icc i).1⟩, hc0⟩
      have hiff : c (m i) ∈ (S.walls j (aseq r)).pos ↔ x ∈ (S.walls j (aseq r)).pos := by
        constructor <;> intro hpos
        · by_contra hnp
          obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j (aseq r)).pos (S.walls j (aseq r)).neg
            (S.walls j (aseq r)).pos_open (S.walls j (aseq r)).neg_open hsub
            ⟨c (m i), hmi_img, hpos⟩ ⟨x, hx_img, (hsub hx_img).resolve_left hnp⟩
          exact Set.disjoint_left.mp (S.walls j (aseq r)).disj_pos_neg hz1 hz2
        · by_contra hnp
          obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j (aseq r)).pos (S.walls j (aseq r)).neg
            (S.walls j (aseq r)).pos_open (S.walls j (aseq r)).neg_open hsub
            ⟨x, hx_img, hpos⟩ ⟨c (m i), hmi_img, (hsub hmi_img).resolve_left hnp⟩
          exact Set.disjoint_left.mp (S.walls j (aseq r)).disj_pos_neg hz1 hz2
      have h1 := S.subChamber_sign_iff_mem_pos (vseq i)
        (S.mem_interior_subChamberOfPt hY (hc_intY (m i) (hm_Icc i)) (hcm_c i)) (aseq r)
      have h2 := S.subChamber_sign_iff_mem_pos u hx (aseq r)
      cases hs1 : S.subChamberSign j (vseq i) (aseq r) <;>
        cases hs2 : S.subChamberSign j u (aseq r)
      · rfl
      · exact absurd (h1.mpr (hiff.mpr (h2.mp hs2))) (by rw [hs1]; simp)
      · exact absurd (h2.mpr (hiff.mp (h1.mp hs1))) (by rw [hs2]; simp)
      · rfl
    have hvseq_sign_left : ∀ (i : Fin (k + 1)) (r : Fin k), r.1 < i.1 →
        S.subChamberSign j (vseq i) (aseq r) = S.subChamberSign j w (aseq r) := by
      intro i r hri
      have hlt := hm_left i r hri
      have hsub_Icc : Set.Icc (m i) d ⊆ Set.Icc 0 d := fun t ht => ⟨(hm_Icc i).1.trans ht.1, ht.2⟩
      have hconn : IsPreconnected (c '' Set.Icc (m i) d) :=
        isPreconnected_Icc.image c (hc_cont.mono hsub_Icc)
      have hdisj : ∀ z ∈ c '' Set.Icc (m i) d, z ∉ (S.walls j (aseq r)).wall := by
        rintro _ ⟨t, ht, rfl⟩ htw
        have ht_in_I : t ∈ Set.Icc (lo (aseq r)) (hi (aseq r)) := by
          rw [← hI_eq_Icc _ (haseq_mem r)]; exact ⟨hsub_Icc ht, htw⟩
        linarith [ht.1, ht_in_I.2]
      have hsub : c '' Set.Icc (m i) d ⊆ (S.walls j (aseq r)).pos ∪ (S.walls j (aseq r)).neg := by
        intro z hz
        have hcov : z ∈ (S.walls j (aseq r)).wall ∪ (S.walls j (aseq r)).pos ∪
            (S.walls j (aseq r)).neg := by rw [(S.walls j (aseq r)).partition]; trivial
        rcases hcov with (hw' | hp') | hn'
        · exact absurd hw' (hdisj z hz)
        · exact Or.inl hp'
        · exact Or.inr hn'
      have hmi_img : c (m i) ∈ c '' Set.Icc (m i) d := ⟨m i, ⟨le_rfl, (hm_Icc i).2⟩, rfl⟩
      have hy_img : y ∈ c '' Set.Icc (m i) d := ⟨d, ⟨(hm_Icc i).2, le_rfl⟩, hc1⟩
      have hiff : c (m i) ∈ (S.walls j (aseq r)).pos ↔ y ∈ (S.walls j (aseq r)).pos := by
        constructor <;> intro hpos
        · by_contra hnp
          obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j (aseq r)).pos (S.walls j (aseq r)).neg
            (S.walls j (aseq r)).pos_open (S.walls j (aseq r)).neg_open hsub
            ⟨c (m i), hmi_img, hpos⟩ ⟨y, hy_img, (hsub hy_img).resolve_left hnp⟩
          exact Set.disjoint_left.mp (S.walls j (aseq r)).disj_pos_neg hz1 hz2
        · by_contra hnp
          obtain ⟨z, _, hz1, hz2⟩ := hconn (S.walls j (aseq r)).pos (S.walls j (aseq r)).neg
            (S.walls j (aseq r)).pos_open (S.walls j (aseq r)).neg_open hsub
            ⟨y, hy_img, hpos⟩ ⟨c (m i), hmi_img, (hsub hmi_img).resolve_left hnp⟩
          exact Set.disjoint_left.mp (S.walls j (aseq r)).disj_pos_neg hz1 hz2
      have h1 := S.subChamber_sign_iff_mem_pos (vseq i)
        (S.mem_interior_subChamberOfPt hY (hc_intY (m i) (hm_Icc i)) (hcm_c i)) (aseq r)
      have h2 := S.subChamber_sign_iff_mem_pos w hy (aseq r)
      cases hs1 : S.subChamberSign j (vseq i) (aseq r) <;>
        cases hs2 : S.subChamberSign j w (aseq r)
      · rfl
      · exact absurd (h1.mpr (hiff.mpr (h2.mp hs2))) (by rw [hs1]; simp)
      · exact absurd (h2.mpr (hiff.mp (h1.mp hs1))) (by rw [hs2]; simp)
      · rfl
    -- Endpoints `vseq 0 = u` and `vseq (Fin.last k) = w`
    have hv0 : vseq 0 = u := S.subChamber_eq_of_sign_eq hY fun a => by
      by_cases haD : a ∈ D_fin
      · obtain ⟨r, rfl⟩ := haseq_surj a haD
        exact hvseq_sign_right 0 r (Nat.zero_le _)
      · exact hvseq_sign_notD 0 a haD
    have hvk : vseq (Fin.last k) = w := S.subChamber_eq_of_sign_eq hY fun a => by
      by_cases haD : a ∈ D_fin
      · obtain ⟨r, rfl⟩ := haseq_surj a haD
        exact hvseq_sign_left (Fin.last k) r r.2
      · have hsame : S.subChamberSign j u a = S.subChamberSign j w a := by
          by_contra hne; exact haD ((hD_mem a).mpr hne)
        exact (hvseq_sign_notD (Fin.last k) a haD).trans hsame
    -- Adjacency of consecutive `vseq r.castSucc` and `vseq r.succ`
    have hadj : ∀ r : Fin k, (S.dualGraph j Y).Adj (vseq r.castSucc) (vseq r.succ) := by
      intro r
      refine ⟨aseq r, ?_⟩
      ext b
      simp only [diffWalls, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hne
        by_contra hbr
        by_cases hbD : b ∈ D_fin
        · obtain ⟨s, rfl⟩ := haseq_surj b hbD
          have hsr : s ≠ r := fun h => hbr (congrArg aseq h)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsr) with hlt | hgt
          · have h1 := hvseq_sign_left r.castSucc s hlt
            have h2 := hvseq_sign_left r.succ s (Nat.lt_succ_of_lt hlt)
            exact hne (h1.trans h2.symm)
          · have h1 := hvseq_sign_right r.castSucc s (Nat.le_of_lt hgt)
            have h2 := hvseq_sign_right r.succ s hgt
            exact hne (h1.trans h2.symm)
        · exact hne ((hvseq_sign_notD r.castSucc b hbD).trans (hvseq_sign_notD r.succ b hbD).symm)
      · rintro rfl
        rw [hvseq_sign_right r.castSucc r le_rfl, hvseq_sign_left r.succ r (Nat.lt_succ_self r.1)]
        exact (hD_mem (aseq r)).mp (haseq_mem r)
    -- Assemble walk `p0 : Walk (vseq 0) (vseq (Fin.last k))` and transport to `Walk u w`
    let p0 := walkOfChain vseq hadj
    let p : (S.dualGraph j Y).Walk u w := p0.copy hv0 hvk
    have hp_len : p.length = k := by
      rw [SimpleGraph.Walk.length_copy, walkOfChain_length]
    have hp_dist : p.length = (S.dualGraph j Y).dist u w := by
      apply le_antisymm
      · obtain ⟨q, hq_len⟩ := p.reachable.exists_walk_length_eq_dist
        have hle := S.card_diffWalls_le_walk_length q D_fin (fun a ha => (hD_mem a).mp ha)
        omega
      · exact SimpleGraph.dist_le p
    refine ⟨p, hp_dist, fun z hz => ?_⟩
    have hz0 : z ∈ p0.support := by rwa [SimpleGraph.Walk.support_copy] at hz
    obtain ⟨i, rfl⟩ := walkOfChain_mem_support vseq hadj z hz0
    exact ⟨c (m i), hc_seg (m i) (hm_Icc i),
      S.mem_interior_subChamberOfPt hY (hc_intY (m i) (hm_Icc i)) (hcm_c i)⟩

/-- **Main Theorem 1.4(a) (Stage-by-stage `CAT(0)` tree-of-spaces decomposition):**
For any `j : Fin N` and any stage-`j` chamber `Y ∈ S.stageChambers j`, the subchambers
`Z_v` (`v : S.SubChamber j Y`) form a `CAT(0)` tree of spaces over `S.dualGraph j Y` inside `Y`. -/
theorem stage_isTreeOfSpaces (j : Fin N) (Y : Set X) (hY : Y ∈ S.stageChambers j.1) :
    IsTreeOfSpaces (X := (Y : Type _)) (S.dualGraph j Y)
      (fun v => ((↑) : Y → X) ⁻¹' v.1) := by
  have : ProperSpace X := S.proper
  have ⟨xY, hxY, hY_eq⟩ := hY
  have hY_prop := S.open_chamber_properties hxY
  have hY_closed : IsClosed Y := by rw [hY_eq]; exact isClosed_closure
  have hY_conv : GeodConvex Y := by rw [hY_eq]; exact hY_prop.2.2.1
  have hY_proper : ProperSpace Y := by
    refine ⟨fun a r => ?_⟩
    have hcomp_img : IsCompact (((↑) : Y → X) '' Metric.closedBall a r) := by
      have hsub : ((↑) : Y → X) '' Metric.closedBall a r ⊆ Metric.closedBall a.1 r := by
        rintro _ ⟨b, hb, rfl⟩; exact hb
      have hcl : IsClosed (((↑) : Y → X) '' Metric.closedBall a r) := by
        have heq : ((↑) : Y → X) '' Metric.closedBall a r = Y ∩ Metric.closedBall a.1 r := by
          ext z
          simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff]
          exact ⟨fun ⟨b, hb, hbz⟩ => ⟨hbz ▸ b.2, hbz ▸ hb⟩,
                 fun ⟨hzY, hzd⟩ => ⟨⟨z, hzY⟩, hzd, rfl⟩⟩
        rw [heq]; exact hY_closed.inter Metric.isClosed_closedBall
      exact (isCompact_closedBall a.1 r).of_isClosed_subset hcl hsub
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_img
  have hY_cat0 : IsCAT0 Y := by
    refine ⟨fun a b => ?_, fun p q r x hx => S.cat0.comparison p.1 q.1 r.1 x.1 hx⟩
    obtain ⟨c, hc0, hc1, hc⟩ := S.cat0.geodesic a.1 b.1
    have hc_mem : ∀ t ∈ Set.Icc 0 (dist a.1 b.1), c t ∈ Y := by
      intro t ht
      apply hY_conv a.1 a.2 b.1 b.2
      change dist a.1 (c t) + dist (c t) b.1 = dist a.1 b.1
      have h1 := hc 0 ⟨le_rfl, dist_nonneg⟩ t ht
      have h2 := hc t ht (dist a.1 b.1) ⟨dist_nonneg, le_rfl⟩
      rw [hc0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
      rw [hc1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2
      linarith
    refine ⟨fun t => if ht : t ∈ Set.Icc 0 (dist a b) then ⟨c t, hc_mem t ht⟩ else a, ?_, ?_, ?_⟩
    · have h0 : (0 : ℝ) ∈ Set.Icc 0 (dist a b) := ⟨le_rfl, dist_nonneg⟩
      simp only [h0, ↓reduceDIte]
      exact Subtype.ext hc0
    · have h1 : dist a b ∈ Set.Icc 0 (dist a b) := ⟨dist_nonneg, le_rfl⟩
      simp only [h1, ↓reduceDIte]
      exact Subtype.ext hc1
    · intro s hs t ht
      simp only [hs, ht, ↓reduceDIte]
      exact hc s hs t ht
  have hV_ne : Nonempty (S.SubChamber j Y) := by
    have hxY_mem : xY ∈ Y := by rw [hY_eq]; exact subset_closure (mem_connectedComponentIn hxY)
    obtain ⟨w, ⟨hwI, _⟩, hwc⟩ := S.exists_mem_cutComplement_succ_near hY hxY_mem zero_lt_one
    exact ⟨S.subChamberOfPt hY hwI hwc⟩
  have hconn : (S.dualGraph j Y).Connected := by
    refine ⟨fun u w => ?_⟩
    obtain ⟨x, hx⟩ := S.subChamber_interior_nonempty u
    obtain ⟨y, hy⟩ := S.subChamber_interior_nonempty w
    obtain ⟨p, _, _⟩ := S.geodesic_shortest_walk hY hx hy
    exact p.reachable
  have htree : (S.dualGraph j Y).IsTree := ⟨hconn, S.dualGraph_isAcyclic hY⟩
  refine
    { proper := hY_proper
      cat0 := hY_cat0
      tree := htree
      closed := fun v => by
        obtain ⟨_, _, hv_eq⟩ := v.2.1
        have hcl : IsClosed v.1 := by rw [hv_eq]; exact isClosed_closure
        exact hcl.preimage continuous_subtypeVal
      convex := fun v a ha b hb z hz => by
        obtain ⟨xv, hxv, hv_eq⟩ := v.2.1
        have hv_conv : GeodConvex v.1 := by
          rw [hv_eq]; exact (S.open_chamber_properties hxv).2.2.1
        exact hv_conv a.1 ha b.1 hb hz
      cover := by
        ext ⟨y, hy⟩
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        exact S.cover_subChambers hY y hy
      separates := fun u v w hdist x hx y hy => ?_ }
  -- First prove separation for interior points using uniqueness of paths in the tree
  have hsep_int : ∀ a ∈ interior u.1, ∀ b ∈ interior w.1, (seg a b ∩ v.1).Nonempty := by
    intro a ha b hb
    obtain ⟨p, hp_len, hp_meet⟩ := S.geodesic_shortest_walk hY ha hb
    have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp_len
    obtain ⟨p1, hp1⟩ := hconn.exists_walk_length_eq_dist u v
    obtain ⟨p2, hp2⟩ := hconn.exists_walk_length_eq_dist v w
    have hp12_len : (p1.append p2).length = (S.dualGraph j Y).dist u w := by
      rw [SimpleGraph.Walk.length_append, hp1, hp2, hdist]
    have hp12_path : (p1.append p2).IsPath := (p1.append p2).isPath_of_length_eq_dist hp12_len
    have hp_eq : p1.append p2 = p :=
      ((SimpleGraph.isTree_iff_existsUnique_path.mp htree).2 u w).unique hp12_path hp_path
    have hv_mem : v ∈ p.support := by
      rw [← hp_eq, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl p1.end_mem_support
    obtain ⟨z, hz_seg, hz_int⟩ := hp_meet v hv_mem
    exact ⟨z, hz_seg, interior_subset hz_int⟩
  -- General boundary points `x ∈ u.1 = closure (interior u.1)`, `y ∈ w.1 = closure (interior w.1)`
  -- by compactness of `Metric.closedBall x.1 (dist x.1 y.1 + 3)`
  have hu_cl : u.1 = closure (interior u.1) := by
    obtain ⟨xu, hxu, hu_eq⟩ := u.2.1
    rw [hu_eq, (S.open_chamber_properties hxu).2.2.2]
  have hw_cl : w.1 = closure (interior w.1) := by
    obtain ⟨xw, hxw, hw_eq⟩ := w.2.1
    rw [hw_eq, (S.open_chamber_properties hxw).2.2.2]
  have happrox_x : ∀ n : ℕ, ∃ a ∈ interior u.1, dist a x.1 < 1 / ((n : ℝ) + 1) := fun n => by
    have hx_cl : x.1 ∈ closure (interior u.1) := hu_cl ▸ hx
    obtain ⟨a, ha, hda⟩ := Metric.mem_closure_iff.mp hx_cl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨a, ha, by rwa [dist_comm]⟩
  have happrox_y : ∀ n : ℕ, ∃ b ∈ interior w.1, dist b y.1 < 1 / ((n : ℝ) + 1) := fun n => by
    have hy_cl : y.1 ∈ closure (interior w.1) := hw_cl ▸ hy
    obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.mp hy_cl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨b, hb, by rwa [dist_comm]⟩
  choose xn hxn_int hxn_dist using happrox_x
  choose yn hyn_int hyn_dist using happrox_y
  choose zn hzn_seg hzn_v using fun n => hsep_int (xn n) (hxn_int n) (yn n) (hyn_int n)
  have hzn_ball : ∀ n : ℕ, zn n ∈ Metric.closedBall x.1 (dist x.1 y.1 + 3) := fun n => by
    rw [Metric.mem_closedBall]
    have h1 : dist (xn n) x.1 ≤ 1 := by
      have hlt := hxn_dist n
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have h2 : dist (yn n) y.1 ≤ 1 := by
      have hlt := hyn_dist n
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have h3 : dist (xn n) (zn n) ≤ dist (xn n) (yn n) := by
      have hseg : dist (xn n) (zn n) + dist (zn n) (yn n) = dist (xn n) (yn n) := hzn_seg n
      linarith [dist_nonneg (x := zn n) (y := yn n)]
    have h4 : dist (xn n) (yn n) ≤ dist (xn n) x.1 + dist x.1 y.1 + dist y.1 (yn n) :=
      (dist_triangle (xn n) x.1 (yn n)).trans (by linarith [dist_triangle x.1 y.1 (yn n)])
    have h5 : dist (zn n) x.1 ≤ dist (zn n) (xn n) + dist (xn n) x.1 := dist_triangle _ _ _
    rw [dist_comm (zn n) (xn n)] at h5
    rw [dist_comm y.1 (yn n)] at h4
    linarith
  have hcomp_cb : IsCompact (Metric.closedBall x.1 (dist x.1 y.1 + 3)) :=
    isCompact_closedBall _ _
  obtain ⟨z, _, φ, hφ_mono, hφ_tend⟩ := hcomp_cb.tendsto_subseq hzn_ball
  have hv_closed : IsClosed v.1 := by
    obtain ⟨_, _, hv_eq⟩ := v.2.1; rw [hv_eq]; exact isClosed_closure
  have hz_v : z ∈ v.1 := hv_closed.mem_of_tendsto hφ_tend (Eventually.of_forall fun n => hzn_v (φ n))
  have hinv_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxn_tend : Tendsto xn atTop (nhds x.1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hinv_tend) ε hε] with n hn
    have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hn
    exact (hxn_dist n).trans hn
  have hyn_tend : Tendsto yn atTop (nhds y.1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hinv_tend) ε hε] with n hn
    have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hn
    exact (hyn_dist n).trans hn
  have hxn_sub : Tendsto (xn ∘ φ) atTop (nhds x.1) := hxn_tend.comp hφ_mono.tendsto_atTop
  have hyn_sub : Tendsto (yn ∘ φ) atTop (nhds y.1) := hyn_tend.comp hφ_mono.tendsto_atTop
  have hlhs_tend : Tendsto (fun n => dist (xn (φ n)) (zn (φ n)) + dist (zn (φ n)) (yn (φ n)))
      atTop (nhds (dist x.1 z + dist z y.1)) :=
    (hxn_sub.dist hφ_tend).add (hφ_tend.dist hyn_sub)
  have hrhs_tend : Tendsto (fun n => dist (xn (φ n)) (yn (φ n))) atTop (nhds (dist x.1 y.1)) :=
    hxn_sub.dist hyn_sub
  have heq_fn : (fun n => dist (xn (φ n)) (zn (φ n)) + dist (zn (φ n)) (yn (φ n))) =
      (fun n => dist (xn (φ n)) (yn (φ n))) := funext fun n => hzn_seg (φ n)
  rw [heq_fn] at hlhs_tend
  have hz_seg : dist x.1 z + dist z y.1 = dist x.1 y.1 := tendsto_nhds_unique hlhs_tend hrhs_tend
  exact ⟨⟨z, v.2.2 hz_v⟩, hz_seg, hz_v⟩

/-- **Main Theorem 1.4(a) (`thm:higher-dim-as96`, part (a)):**
For any `N`-family `WallCutSystem` on a proper `CAT(0)` space `X` with isometric `Γ`-action
and finitely many `Γ`-orbits of chambers at each stage, sequential cutting along the `N`
wall-lift families and `N`-fold application of `[Goel 2026, Theorem 4.4(1)]`
(`CAT0TreeOfSpacesClosure`) reduce `MemODH X` to `∀ C ∈ S.stageChambers N, MemODH C`. -/
theorem thm_1_4_a {X Γ : Type u} [MetricSpace X] [Group Γ] [MulAction Γ X] {N : ℕ}
    (S : WallCutSystem X Γ N) (hGoe26 : CAT0TreeOfSpacesClosure.{u})
    (hchambers : ∀ C ∈ S.stageChambers N, MemODH (C : Type u)) :
    MemODH X := by
  classical
  -- Prove by downward induction on k = N, N-1, ..., 0 that ∀ Y ∈ S.stageChambers k, MemODH Y
  have hind : ∀ d : ℕ, d ≤ N → ∀ Y ∈ S.stageChambers (N - d), MemODH (Y : Type u) := by
    intro d
    induction d with
    | zero =>
      intro _ Y hY
      simpa using hchambers Y hY
    | succ d ih =>
      intro hd Y hY
      have hk_lt : N - (d + 1) < N := by omega
      have hsucc : N - (d + 1) + 1 = N - d := by omega
      let j : Fin N := ⟨N - (d + 1), hk_lt⟩
      have hY_j : Y ∈ S.stageChambers j.1 := hY
      have htree := S.stage_isTreeOfSpaces j Y hY_j
      -- UniformODH for subchambers v : S.SubChamber j Y via finite Γ-orbits at stage j + 1 = N - d
      have hsub_odh : ∀ v : S.SubChamber j Y, MemODH ((Subtype.val ⁻¹' v.1 : Set Y) : Type u) := by
        intro v
        have hv_mem : v.1 ∈ S.stageChambers (N - d) := by
          have := v.2.1; simpa [j, hsucc] using this
        have hv_odh : MemODH (v.1 : Type u) := ih (by omega) v.1 hv_mem
        let f : (Subtype.val ⁻¹' v.1 : Set Y) → v.1 := fun x => ⟨x.1.1, x.2⟩
        have hf : Isometry f := Isometry.of_dist_eq fun a b => rfl
        exact MemODH.of_isometry hf hv_odh
      -- Use finite_orbits at stage ⟨N - d, by omega⟩ to get UniformODH
      obtain ⟨F, hF⟩ := S.finite_orbits ⟨N - d, by omega⟩
      let Fvalid := F.filter fun C => C ∈ S.stageChambers (N - d)
      -- Wait: every v.1 = closure U = g • C for some C ∈ F, so C = g⁻¹ • v.1 is isometric to v.1!
      -- Even simpler: C ∈ F might not literally be in stageChambers if F contains extras,
      -- so we pick for each C ∈ F that IS hit by some v, one representative v_C!
      let Fhit := F.filter fun C => ∃ v : S.SubChamber j Y, ∃ g : Γ, v.1 = (fun x => g • x) '' C
      have hFhit_odh : ∀ C ∈ Fhit, MemODH (C : Type u) := by
        intro C hC
        obtain ⟨_, v, g, hv_eq⟩ := Finset.mem_filter.mp hC
        have hv_mem : v.1 ∈ S.stageChambers (N - d) := by
          have := v.2.1; simpa [j, hsucc] using this
        have hv_odh : MemODH (v.1 : Type u) := ih (by omega) v.1 hv_mem
        let f : ↥C → ↥v.1 := fun x => ⟨g • x.1, by rw [hv_eq]; exact ⟨x.1, x.2, rfl⟩⟩
        have hf : Isometry f := Isometry.of_dist_eq fun a b => S.isometric g a.1 b.1
        exact MemODH.of_isometry hf hv_odh
      have hunif : UniformODH (fun v : S.SubChamber j Y => ↥(((↑) : Y → X) ⁻¹' v.1)) := by
        refine uniformODH_of_finite_isometry_reps Fhit (fun C => (C : Type u)) hFhit_odh fun v => ?_
        obtain ⟨xv, hxv, hv_eq⟩ := v.2.1
        have hxv' : xv ∈ S.cutComplement (N - d) := by simpa [j, hsucc] using hxv
        have hv_eq' : v.1 = closure (connectedComponentIn (S.cutComplement (N - d)) xv) := by
          simpa [j, hsucc] using hv_eq
        obtain ⟨C, hCF, g, hCg⟩ := hF (connectedComponentIn (S.cutComplement (N - d)) xv) ⟨xv, hxv', rfl⟩
        have hvC : v.1 = (fun x => g • x) '' C := hv_eq'.trans hCg
        have hCFhit : C ∈ Fhit := Finset.mem_filter.mpr ⟨hCF, v, g, hvC⟩
        let f : ↥(((↑) : Y → X) ⁻¹' v.1) → ↥C := fun x =>
          ⟨g⁻¹ • x.1.1, by
            have hx : x.1.1 ∈ (fun z => g • z) '' C := hvC ▸ x.2
            obtain ⟨c, hcC, hgc⟩ := hx
            have : g⁻¹ • x.1.1 = c := by rw [← hgc, inv_smul_smul]
            rwa [this]⟩
        have hf : Isometry f := Isometry.of_dist_eq fun a b => S.isometric g⁻¹ a.1.1 b.1.1
        exact ⟨C, hCFhit, f, hf⟩
      exact hGoe26 (Y : Type u) (S.SubChamber j Y) (S.dualGraph j Y)
        (fun v => ((↑) : Y → X) ⁻¹' v.1) htree hunif
  -- At d = N, N - N = 0, and S.cutComplement 0 = Set.univ!
  -- Since X is CAT(0) (connected), if X is empty MemODH holds trivially; if x₀ ∈ X,
  -- connectedComponentIn Set.univ x₀ = Set.univ, so Set.univ ∈ S.stageChambers 0!
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hcomp0 : S.cutComplement 0 = Set.univ := by
      unfold cutComplement; simp
    have hcc0 : connectedComponentIn (S.cutComplement 0) x₀ = Set.univ := by
      rw [hcomp0]
      apply Set.eq_univ_of_forall fun y => ?_
      have hconn : IsPreconnected (Set.univ : Set X) :=
        geodConvex_isPreconnected S.cat0 fun _ _ _ _ _ _ => trivial
      exact hconn.subset_connectedComponentIn (Set.mem_univ x₀) subset_rfl (Set.mem_univ y)
    have huniv_mem : (Set.univ : Set X) ∈ S.stageChambers 0 := by
      refine ⟨x₀, by rw [hcomp0]; trivial, ?_⟩
      rw [hcc0, closure_univ]
    have h0 := hind N le_rfl Set.univ (by simpa using huniv_mem)
    let f : X → (Set.univ : Set X) := fun x => ⟨x, trivial⟩
    have hf : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
    exact MemODH.of_isometry hf h0
  · -- Empty X: MemODH holds vacuously since U is Nonempty
    intro β C₁ Ccard _ _ _
    refine ⟨1, 1, 16, zero_lt_one, le_rfl, le_rfl, fun R _ Δ _ _ U _ _ hUne _ _ ψ _ _ _ _ _ => ?_⟩
    obtain ⟨u₀⟩ := hUne
    exact absurd ⟨ψ u₀⟩ hne

end Rank2WallBC.WallCutSystem
