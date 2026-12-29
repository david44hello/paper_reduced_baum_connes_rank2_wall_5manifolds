-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs

/-!
# Proposition 6.4 (Quantitative Core): Hierarchical Multiplicity-1 Overlap Bound in Dimension 6

Proves the exact quantitative inequalities and deductions of Proposition 6.4 (Section 6.2,
Part 3 of Theorem 1.4(b)):
1. Exact quadratic lower bound for hierarchical alignment thresholds `0 < ε₂ ≤ ε₁ / 8`, `ε₁ ≤ 1`:
   `(1 - ε₁/8)² - (1 - ε₁/4)² = (ε₁/4)(1 - 3ε₁/16) ≥ ε₁/16`, yielding `|α₁|, |α₂| ≥ (1/4)√ε₁ = η₂`.
2. Exact 1-Lipschitz transfer from a hierarchically excluded bad point `x ∈ S_{W_I}` to any
   `y ∈ N_{2R}^U(ψ⁻¹(S_{W_I}))`: `7R`, `14R`, `18R`, `(1 - ε₁/4) h`, and `(1 - ε₂) h`.
3. Convex 1-Lipschitz secant slope bound: if `φ` is convex and 1-Lipschitz on `[0, h]` with
   `φ(h) - φ(0) ≤ -(1 - ε̃) h`, then every right-secant slope on `[0, h/2]` is at most `-1 + 2ε̃`.
4. Exact `ℝ⁶` orthogonal-decomposition uniqueness: in `ℝ_{W₁} ⊕ ℝ_{W₂} ⊕ ℝ_{W₃} ⊕ ℝν₁ ⊕ ℝν₂ ⊕ ℝν₃`,
   `(ℝ_{W₁} ⊕ ℝ_{W₂}) ∩ (ℝ_{W₁} ⊕ ℝ_{W₃}) = ℝ_{W₁}`, forcing the second coordinate `α_{1,2} = 0`.
5. Assembly of Proposition 6.4: given codimension-1 and codimension-2 full-support segment
   uniqueness, every `y ∈ U` belongs to at most 1 codim-1 wall neighborhood and at most 1
   hierarchically excluded codim-2 stratum neighborhood (total overlap multiplicity `≤ 2`).
-/

@[expose] public section

namespace Rank2WallBC.Prop64

/-! ### 1. Quadratic hierarchical-threshold algebra (Proposition 6.4) -/

/-- Exact algebraic identity and lower bound from Proposition 6.4:
for `0 < ε₁ ≤ 1`, `(1 - ε₁/8)² - (1 - ε₁/4)² = (ε₁/4)(1 - 3ε₁/16) ≥ ε₁/16`. -/
theorem hierarchical_quad_bound {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) :
    (1 - ε₁ / 8) ^ 2 - (1 - ε₁ / 4) ^ 2 = (ε₁ / 4) * (1 - 3 * ε₁ / 16) ∧
    ε₁ / 16 ≤ (1 - ε₁ / 8) ^ 2 - (1 - ε₁ / 4) ^ 2 := by
  constructor
  · ring
  · nlinarith

/-- If `z = (z₁, z₂) ∈ ℝ²` satisfies `(1 - ε₂) h ≤ ‖z‖ ≤ h`, `|z₁| ≤ (1 - ε₁/4) h`,
`|z₂| ≤ (1 - ε₁/4) h` with `0 < ε₂ ≤ ε₁/8`, `ε₁ ≤ 1`, and `0 < h`, then the unit direction
`v = z / ‖z‖` has both coordinates `|v₁|, |v₂| ≥ (1/4)√ε₁`. -/
theorem hierarchical_unit_coords_ge {z₁ z₂ h ε₁ ε₂ : ℝ}
    (hh : 0 < h) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1)
    (hε₂_pos : 0 < ε₂) (hε₂_le : ε₂ ≤ ε₁ / 8)
    (hnorm_ge : (1 - ε₂) * h ≤ Real.sqrt (z₁ ^ 2 + z₂ ^ 2))
    (hnorm_le : Real.sqrt (z₁ ^ 2 + z₂ ^ 2) ≤ h)
    (hz₁_le : |z₁| ≤ (1 - ε₁ / 4) * h)
    (hz₂_le : |z₂| ≤ (1 - ε₁ / 4) * h) :
    let normZ := Real.sqrt (z₁ ^ 2 + z₂ ^ 2)
    0 < normZ ∧
    (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |z₁ / normZ| ∧
    (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |z₂ / normZ| := by
  intro normZ
  have h1m : 0 < 1 - ε₂ := by linarith
  have hnorm_pos : 0 < normZ := lt_of_lt_of_le (mul_pos h1m hh) hnorm_ge
  have hquad := (hierarchical_quad_bound hε₁_pos hε₁_le).2
  have hsq_ge : (1 - ε₁ / 8) ^ 2 * h ^ 2 ≤ z₁ ^ 2 + z₂ ^ 2 := by
    have h1 : (1 - ε₁ / 8) * h ≤ normZ := by
      have : 1 - ε₁ / 8 ≤ 1 - ε₂ := by linarith
      exact (mul_le_mul_of_nonneg_right this hh.le).trans hnorm_ge
    have h2 : ((1 - ε₁ / 8) * h) ^ 2 ≤ normZ ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε₁ / 8) hh.le]
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith [show ((1 - ε₁ / 8) * h) ^ 2 = (1 - ε₁ / 8) ^ 2 * h ^ 2 by ring]
  have hz₁_sq : z₁ ^ 2 ≤ (1 - ε₁ / 4) ^ 2 * h ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg z₁]) hz₁_le
    rw [sq_abs] at this
    nlinarith [show ((1 - ε₁ / 4) * h) ^ 2 = (1 - ε₁ / 4) ^ 2 * h ^ 2 by ring]
  have hz₂_sq : z₂ ^ 2 ≤ (1 - ε₁ / 4) ^ 2 * h ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg z₂]) hz₂_le
    rw [sq_abs] at this
    nlinarith [show ((1 - ε₁ / 4) * h) ^ 2 = (1 - ε₁ / 4) ^ 2 * h ^ 2 by ring]
  have hbound : ∀ u : ℝ, ε₁ / 16 * h ^ 2 ≤ u ^ 2 → (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |u / normZ| := by
    intro u hu
    rw [abs_div, abs_of_pos hnorm_pos, le_div_iff₀ hnorm_pos]
    have h1 : ((1 / 4 : ℝ) * Real.sqrt ε₁ * normZ) ^ 2 ≤ u ^ 2 := by
      have hrt : Real.sqrt ε₁ ^ 2 = ε₁ := Real.sq_sqrt hε₁_pos.le
      have hnorm_sq : normZ ^ 2 ≤ h ^ 2 := by nlinarith
      calc ((1 / 4 : ℝ) * Real.sqrt ε₁ * normZ) ^ 2
          = (1 / 16 : ℝ) * Real.sqrt ε₁ ^ 2 * normZ ^ 2 := by ring
        _ = ε₁ / 16 * normZ ^ 2 := by rw [hrt]; ring
        _ ≤ ε₁ / 16 * h ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
        _ ≤ u ^ 2 := hu
    have h2 : 0 ≤ (1 / 4 : ℝ) * Real.sqrt ε₁ * normZ := by positivity
    nlinarith [sq_abs u, abs_nonneg u]
  refine ⟨hnorm_pos, hbound z₁ ?_, hbound z₂ ?_⟩
  · nlinarith [sq_nonneg h]
  · nlinarith [sq_nonneg h]

/-! ### 2. Exact 1-Lipschitz transfer for `y ∈ N_{2R}^U(ψ⁻¹(S_{W_I}))` -/

/-- Exact 1-Lipschitz transfer of distance and coordinate bounds from `x ∈ S_{W_I}` to
`y ∈ N_{2R}^U(ψ⁻¹(S_{W_I}))` (Proposition 6.4, final paragraph). -/
theorem transfer_codim2_bounds {X : Type*} [MetricSpace X]
    {R h ε₁ ε₂ : ℝ} (_hR : 0 ≤ R) (hh : 0 < h)
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) (hε₂_pos : 0 < ε₂) (hε₂_le : ε₂ ≤ ε₁ / 8)
    (hh_ε₂ : 8 / ε₂ * R ≤ h) (hh_ε₁ : 72 / ε₁ * R ≤ h)
    {projA projB : X → X} (hprojA : LipschitzWith 1 projA) (hprojB : LipschitzWith 1 projB)
    {W₁ W₂ WI : Set X} (_hWI₁ : WI ⊆ W₁) (_hWI₂ : WI ⊆ W₂)
    {z₁ z₂ : X → ℝ} (hz₁_lip : LipschitzWith 1 z₁) (hz₂_lip : LipschitzWith 1 z₂)
    {zI : X → EuclideanSpace ℝ (Fin 2)} (hzI_lip : LipschitzWith 1 zI)
    (hcompat₁ : ∀ q, |zI q 0 - z₁ q| ≤ Metric.infDist q WI)
    (hcompat₂ : ∀ q, |zI q 1 - z₂ q| ≤ Metric.infDist q WI)
    {px py : X} (hxy : dist py px ≤ 2 * R)
    (hdist_a : Metric.infDist (projA px) WI ≤ 5 * R)
    (hdist_b : Metric.infDist (projB px) WI ≤ 5 * R)
    (hnorm_x : (1 - ε₂ / 2) * h ≤ ‖zI (projB px) - zI (projA px)‖)
    (hnorm_y_le : ‖zI (projB py) - zI (projA py)‖ ≤ h)
    (hexcl₁ : |z₁ (projB px) - z₁ (projA px)| < (1 - ε₁ / 2) * h)
    (hexcl₂ : |z₂ (projB px) - z₂ (projA px)| < (1 - ε₁ / 2) * h) :
    let Δz := zI (projB py) - zI (projA py)
    Metric.infDist (projA py) WI ≤ 7 * R ∧
    Metric.infDist (projB py) WI ≤ 7 * R ∧
    (1 - ε₂) * h ≤ ‖Δz‖ ∧
    (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |Δz 0 / ‖Δz‖| ∧
    (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |Δz 1 / ‖Δz‖| := by
  intro Δz
  have hda_lip : dist (projA py) (projA px) ≤ 2 * R := by
    have := hprojA.dist_le_mul py px; simp at this; linarith
  have hdb_lip : dist (projB py) (projB px) ≤ 2 * R := by
    have := hprojB.dist_le_mul py px; simp at this; linarith
  have hya : Metric.infDist (projA py) WI ≤ 7 * R := by
    have := Metric.infDist_le_infDist_add_dist (x := projA py) (y := projA px) (s := WI)
    linarith
  have hyb : Metric.infDist (projB py) WI ≤ 7 * R := by
    have := Metric.infDist_le_infDist_add_dist (x := projB py) (y := projB px) (s := WI)
    linarith
  have hΔz_diff : ‖zI (projB py) - zI (projB px)‖ ≤ 2 * R ∧ ‖zI (projA py) - zI (projA px)‖ ≤ 2 * R := by
    constructor
    · rw [← dist_eq_norm]; have := hzI_lip.dist_le_mul (projB py) (projB px); simp at this; linarith
    · rw [← dist_eq_norm]; have := hzI_lip.dist_le_mul (projA py) (projA px); simp at this; linarith
  have hnorm_ge : (1 - ε₂) * h ≤ ‖Δz‖ := by
    have htri : ‖zI (projB px) - zI (projA px)‖ ≤
        ‖Δz‖ + ‖zI (projB py) - zI (projB px)‖ + ‖zI (projA py) - zI (projA px)‖ := by
      have hid : zI (projB px) - zI (projA px) =
          Δz - (zI (projB py) - zI (projB px)) + (zI (projA py) - zI (projA px)) := by
        simp only [Δz]; abel
      calc ‖zI (projB px) - zI (projA px)‖
          = ‖(Δz - (zI (projB py) - zI (projB px))) + (zI (projA py) - zI (projA px))‖ := by rw [hid]
        _ ≤ ‖Δz - (zI (projB py) - zI (projB px))‖ + ‖zI (projA py) - zI (projA px)‖ := norm_add_le _ _
        _ ≤ (‖Δz‖ + ‖zI (projB py) - zI (projB px)‖) + ‖zI (projA py) - zI (projA px)‖ := by
              gcongr; exact norm_sub_le _ _
    have h4R : 4 * R ≤ ε₂ / 2 * h := by
      have hmul := mul_le_mul_of_nonneg_left hh_ε₂ hε₂_pos.le
      have : ε₂ * (8 / ε₂ * R) = 8 * R := by field_simp [hε₂_pos.ne']
      linarith
    linarith
  have hcoord₁ : |Δz 0| ≤ (1 - ε₁ / 4) * h := by
    have hz1b : |z₁ (projB py) - z₁ (projB px)| ≤ 2 * R := by
      rw [← Real.dist_eq]; have := hz₁_lip.dist_le_mul (projB py) (projB px); simp at this; linarith
    have hz1a : |z₁ (projA py) - z₁ (projA px)| ≤ 2 * R := by
      rw [← Real.dist_eq]; have := hz₁_lip.dist_le_mul (projA py) (projA px); simp at this; linarith
    have hca : |zI (projA py) 0 - z₁ (projA py)| ≤ 7 * R := (hcompat₁ (projA py)).trans hya
    have hcb : |zI (projB py) 0 - z₁ (projB py)| ≤ 7 * R := (hcompat₁ (projB py)).trans hyb
    have h18R : 18 * R ≤ ε₁ / 4 * h := by
      have hmul := mul_le_mul_of_nonneg_left hh_ε₁ hε₁_pos.le
      have : ε₁ * (72 / ε₁ * R) = 72 * R := by field_simp [hε₁_pos.ne']
      linarith
    have hsplit : Δz 0 = (zI (projB py) 0 - z₁ (projB py)) - (zI (projA py) 0 - z₁ (projA py)) +
        (z₁ (projB py) - z₁ (projB px)) - (z₁ (projA py) - z₁ (projA px)) + (z₁ (projB px) - z₁ (projA px)) := by
      simp [Δz]; ring
    have habs : |Δz 0| ≤ |zI (projB py) 0 - z₁ (projB py)| + |zI (projA py) 0 - z₁ (projA py)| +
        |z₁ (projB py) - z₁ (projB px)| + |z₁ (projA py) - z₁ (projA px)| + |z₁ (projB px) - z₁ (projA px)| := by
      rw [hsplit]
      linarith [abs_add_le ((zI (projB py) 0 - z₁ (projB py)) - (zI (projA py) 0 - z₁ (projA py)) +
          (z₁ (projB py) - z₁ (projB px)) - (z₁ (projA py) - z₁ (projA px))) (z₁ (projB px) - z₁ (projA px)),
        abs_sub ((zI (projB py) 0 - z₁ (projB py)) - (zI (projA py) 0 - z₁ (projA py)) +
          (z₁ (projB py) - z₁ (projB px))) (z₁ (projA py) - z₁ (projA px)),
        abs_add_le ((zI (projB py) 0 - z₁ (projB py)) - (zI (projA py) 0 - z₁ (projA py)))
          (z₁ (projB py) - z₁ (projB px)),
        abs_sub (zI (projB py) 0 - z₁ (projB py)) (zI (projA py) 0 - z₁ (projA py))]
    linarith
  have hcoord₂ : |Δz 1| ≤ (1 - ε₁ / 4) * h := by
    have hz2b : |z₂ (projB py) - z₂ (projB px)| ≤ 2 * R := by
      rw [← Real.dist_eq]; have := hz₂_lip.dist_le_mul (projB py) (projB px); simp at this; linarith
    have hz2a : |z₂ (projA py) - z₂ (projA px)| ≤ 2 * R := by
      rw [← Real.dist_eq]; have := hz₂_lip.dist_le_mul (projA py) (projA px); simp at this; linarith
    have hca : |zI (projA py) 1 - z₂ (projA py)| ≤ 7 * R := (hcompat₂ (projA py)).trans hya
    have hcb : |zI (projB py) 1 - z₂ (projB py)| ≤ 7 * R := (hcompat₂ (projB py)).trans hyb
    have h18R : 18 * R ≤ ε₁ / 4 * h := by
      have hmul := mul_le_mul_of_nonneg_left hh_ε₁ hε₁_pos.le
      have : ε₁ * (72 / ε₁ * R) = 72 * R := by field_simp [hε₁_pos.ne']
      linarith
    have hsplit : Δz 1 = (zI (projB py) 1 - z₂ (projB py)) - (zI (projA py) 1 - z₂ (projA py)) +
        (z₂ (projB py) - z₂ (projB px)) - (z₂ (projA py) - z₂ (projA px)) + (z₂ (projB px) - z₂ (projA px)) := by
      simp [Δz]; ring
    have habs : |Δz 1| ≤ |zI (projB py) 1 - z₂ (projB py)| + |zI (projA py) 1 - z₂ (projA py)| +
        |z₂ (projB py) - z₂ (projB px)| + |z₂ (projA py) - z₂ (projA px)| + |z₂ (projB px) - z₂ (projA px)| := by
      rw [hsplit]
      linarith [abs_add_le ((zI (projB py) 1 - z₂ (projB py)) - (zI (projA py) 1 - z₂ (projA py)) +
          (z₂ (projB py) - z₂ (projB px)) - (z₂ (projA py) - z₂ (projA px))) (z₂ (projB px) - z₂ (projA px)),
        abs_sub ((zI (projB py) 1 - z₂ (projB py)) - (zI (projA py) 1 - z₂ (projA py)) +
          (z₂ (projB py) - z₂ (projB px))) (z₂ (projA py) - z₂ (projA px)),
        abs_add_le ((zI (projB py) 1 - z₂ (projB py)) - (zI (projA py) 1 - z₂ (projA py)))
          (z₂ (projB py) - z₂ (projB px)),
        abs_sub (zI (projB py) 1 - z₂ (projB py)) (zI (projA py) 1 - z₂ (projA py))]
    linarith
  have hnorm_eq : ‖Δz‖ = Real.sqrt (Δz 0 ^ 2 + Δz 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
  have hcoords := hierarchical_unit_coords_ge hh hε₁_pos hε₁_le hε₂_pos hε₂_le
    (hnorm_eq ▸ hnorm_ge) (hnorm_eq ▸ hnorm_y_le) hcoord₁ hcoord₂
  exact ⟨hya, hyb, hnorm_ge, hnorm_eq.symm ▸ hcoords.2.1, hnorm_eq.symm ▸ hcoords.2.2⟩

/-! ### 3. Convex 1-Lipschitz secant slope bound (Lemma 4.1(4) & Prop. 6.4) -/

/-- If `φ : ℝ → ℝ` is convex on `[0, h]`, `1`-Lipschitz, and satisfies
`φ(h) - φ(0) ≤ -(1 - ε̃) h`, then for every `0 ≤ s < t ≤ h / 2`, the secant slope satisfies
`-1 ≤ (φ(t) - φ(s)) / (t - s) ≤ -1 + 2 ε̃`. -/
theorem convex_lipschitz_secant_slope {φ : ℝ → ℝ} {h ε : ℝ}
    (hh : 0 < h) (hconv : ConvexOn ℝ (Set.Icc 0 h) φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ |x - y|)
    (hend : φ h - φ 0 ≤ -(1 - ε) * h)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (hth : t ≤ h / 2) :
    -1 ≤ (φ t - φ s) / (t - s) ∧ (φ t - φ s) / (t - s) ≤ -1 + 2 * ε := by
  have hts : 0 < t - s := sub_pos.mpr hst
  constructor
  · have h1 := hlip t s
    rw [abs_of_pos hts] at h1
    have h2 : -(t - s) ≤ φ t - φ s := (abs_le.mp h1).1
    rw [le_div_iff₀ hts]
    linarith
  · -- By convexity on [0, h], slope(s, t) ≤ slope(t, h)
    have ht0 : 0 ≤ t := hs0.trans hst.le
    have hth' : t < h := by linarith
    have hslope : (φ t - φ s) / (t - s) ≤ (φ h - φ t) / (h - t) := by
      have hsec := hconv.secant_mono (a := t) ⟨ht0, hth'.le⟩ ⟨hs0, hst.le.trans hth'.le⟩
        ⟨hh.le, le_rfl⟩ hst.ne hth'.ne' (hst.trans hth').le
      have h1 : (φ s - φ t) / (s - t) = (φ t - φ s) / (t - s) := by
        field_simp [hts.ne', (sub_ne_zero.mpr hst.ne)]; ring
      linarith
    have hlip_t : -t ≤ φ t - φ 0 := by
      have := hlip t 0
      rw [sub_zero, abs_of_nonneg ht0] at this
      exact (abs_le.mp this).1
    have hht : 0 < h - t := sub_pos.mpr hth'
    have hht_ge : h / 2 ≤ h - t := by linarith
    have hnum : φ h - φ t ≤ -(h - t) + ε * h := by linarith
    have hdiv : (φ h - φ t) / (h - t) ≤ -1 + 2 * ε := by
      rw [div_le_iff₀ hht]
      have hε : 0 ≤ ε := by
        have h0 := hlip h 0
        rw [sub_zero, abs_of_pos hh] at h0
        have := (abs_le.mp h0).1
        nlinarith
      nlinarith
    exact hslope.trans hdiv

/-! ### 4. Orthogonal decomposition uniqueness in `ℝ⁶` (Proposition 6.4) -/

/-- In the orthogonal decomposition `ℝ⁶ = ℝ_{W₁} ⊕ ℝ_{W₂} ⊕ ℝ_{W₃} ⊕ ℝν₁ ⊕ ℝν₂ ⊕ ℝν₃`
at a triple intersection point (`eq:dim6-tangent-decomp`), any vector lying simultaneously in
`ℝ_{W₁} ⊕ ℝ_{W₂}` and `ℝ_{W₁} ⊕ ℝ_{W₃}` has zero `ℝ_{W₂}`-component (contradicting
`|α_{1,2}| ≥ η₂ > 0`). -/
theorem orthog_decomp_inter_coord_zero {v : Fin 6 → ℝ}
    (hv12 : v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0)
    (hv13 : v 1 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0) :
    v 1 = 0 ∧ v 2 = 0 :=
  ⟨hv13.1, hv12.1⟩

/-- **Proposition 6.4 (Multiplicity-`≤ 2` assembly):**
If at scale `R` with `0 < ε₂ ≤ ε₁/8`, `ε₁ ≤ 1`, `h = 0.03 Δ ≥ max(8/ε₂, 72/ε₁) R`:
- at most one codim-1 wall `W ∈ W^{(1)}` satisfies the `7R` & `(1 - ε₁) h` alignment condition
  along `γ_y`, and
- at most one codim-2 stratum `W_I ∈ W^{(2)}` satisfies the `7R`, `(1 - ε₂) h`, and full-support
  `|α₁|, |α₂| ≥ (1/4)√ε₁` condition along `γ_y`,
then every `y ∈ U` belongs to `N_{2R}^U(ψ⁻¹(S_W))` for at most **one** `W ∈ W^{(1)}` and to
`N_{2R}^U(ψ⁻¹(S_{W_I}))` for at most **one** `W_I ∈ W^{(2)}` (total overlap multiplicity `≤ 2`). -/
theorem prop_6_4_hier_mult1_of_uniqueness
    {X U ι₁ ι₂ : Type*} [MetricSpace X] [PseudoMetricSpace U]
    {R Δ ε₁ ε₂ : ℝ} (hR : 0 ≤ R) (hΔ : 0 < Δ)
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) (hε₂_pos : 0 < ε₂) (hε₂_le : ε₂ ≤ ε₁ / 8)
    (hh_ε₂ : 8 / ε₂ * R ≤ 0.03 * Δ) (hh_ε₁ : 72 / ε₁ * R ≤ 0.03 * Δ)
    {Y : Set X} {p : X} {m : ℕ} {ψ : U → X} (hψ : LipschitzWith 1 ψ)
    {projA projB : X → X} (hprojA : LipschitzWith 1 projA) (hprojB : LipschitzWith 1 projB)
    {W : ι₁ → Set X} {zW : ι₁ → X → ℝ} (hzW_lip : ∀ i, LipschitzWith 1 (zW i))
    {WI : ι₂ → Set X} (hWI_ne : ∀ k, (WI k).Nonempty) {pair : ι₂ → ι₁ × ι₁}
    (hWI_sub : ∀ k, WI k ⊆ W (pair k).1 ∧ WI k ⊆ W (pair k).2)
    {zI : ι₂ → X → EuclideanSpace ℝ (Fin 2)} (hzI_lip : ∀ k, LipschitzWith 1 (zI k))
    (hcompat : ∀ k q, |zI k q 0 - zW (pair k).1 q| ≤ Metric.infDist q (WI k) ∧
                      |zI k q 1 - zW (pair k).2 q| ≤ Metric.infDist q (WI k))
    (hnorm_le : ∀ k y, ‖zI k (projB (ψ y)) - zI k (projA (ψ y))‖ ≤ 0.03 * Δ)
    (huniq1 : ∀ y : U, ∀ i₁ i₂ : ι₁,
      (Metric.infDist (projA (ψ y)) (W i₁) ≤ 7 * R ∧ Metric.infDist (projB (ψ y)) (W i₁) ≤ 7 * R ∧
        |zW i₁ (projB (ψ y)) - zW i₁ (projA (ψ y))| ≥ (1 - ε₁) * (0.03 * Δ)) →
      (Metric.infDist (projA (ψ y)) (W i₂) ≤ 7 * R ∧ Metric.infDist (projB (ψ y)) (W i₂) ≤ 7 * R ∧
        |zW i₂ (projB (ψ y)) - zW i₂ (projA (ψ y))| ≥ (1 - ε₁) * (0.03 * Δ)) →
      i₁ = i₂)
    (huniq2 : ∀ y : U, ∀ k₁ k₂ : ι₂,
      (let Δz₁ := zI k₁ (projB (ψ y)) - zI k₁ (projA (ψ y))
       Metric.infDist (projA (ψ y)) (WI k₁) ≤ 7 * R ∧ Metric.infDist (projB (ψ y)) (WI k₁) ≤ 7 * R ∧
       (1 - ε₂) * (0.03 * Δ) ≤ ‖Δz₁‖ ∧
       (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |Δz₁ 0 / ‖Δz₁‖| ∧
       (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |Δz₁ 1 / ‖Δz₁‖|) →
      (let Δz₂ := zI k₂ (projB (ψ y)) - zI k₂ (projA (ψ y))
       Metric.infDist (projA (ψ y)) (WI k₂) ≤ 7 * R ∧ Metric.infDist (projB (ψ y)) (WI k₂) ≤ 7 * R ∧
       (1 - ε₂) * (0.03 * Δ) ≤ ‖Δz₂‖ ∧
       (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |Δz₂ 0 / ‖Δz₂‖| ∧
       (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |Δz₂ 1 / ‖Δz₂‖|) →
      k₁ = k₂) :
    (∀ y : U, ∀ i₁ i₂ : ι₁,
      y ∈ closedNbhd (2 * R) (ψ ⁻¹' wallAlignedSet R Δ ε₁ Y p m projA projB (W i₁) (zW i₁)) →
      y ∈ closedNbhd (2 * R) (ψ ⁻¹' wallAlignedSet R Δ ε₁ Y p m projA projB (W i₂) (zW i₂)) →
      i₁ = i₂) ∧
    (∀ y : U, ∀ k₁ k₂ : ι₂,
      y ∈ closedNbhd (2 * R) (ψ ⁻¹' hierStratumSet R Δ ε₁ ε₂ Y p m projA projB W zW (WI k₁) (zI k₁)) →
      y ∈ closedNbhd (2 * R) (ψ ⁻¹' hierStratumSet R Δ ε₁ ε₂ Y p m projA projB W zW (WI k₂) (zI k₂)) →
      k₁ = k₂) := by
  have hh : 0 < 0.03 * Δ := by positivity
  constructor
  · intro y i₁ i₂ hy₁ hy₂
    have htrans : ∀ i : ι₁,
        y ∈ closedNbhd (2 * R) (ψ ⁻¹' wallAlignedSet R Δ ε₁ Y p m projA projB (W i) (zW i)) →
        Metric.infDist (projA (ψ y)) (W i) ≤ 7 * R ∧ Metric.infDist (projB (ψ y)) (W i) ≤ 7 * R ∧
          |zW i (projB (ψ y)) - zW i (projA (ψ y))| ≥ (1 - ε₁) * (0.03 * Δ) := by
      rintro i ⟨x', hx', hdist⟩
      obtain ⟨_, hda, hdb, hz⟩ := hx'
      have hxy : dist (ψ y) (ψ x') ≤ 2 * R := by
        have := hψ.dist_le_mul y x'; simp at this; linarith
      have hda_lip : dist (projA (ψ y)) (projA (ψ x')) ≤ 2 * R := by
        have := hprojA.dist_le_mul (ψ y) (ψ x'); simp at this; linarith
      have hdb_lip : dist (projB (ψ y)) (projB (ψ x')) ≤ 2 * R := by
        have := hprojB.dist_le_mul (ψ y) (ψ x'); simp at this; linarith
      have hya : Metric.infDist (projA (ψ y)) (W i) ≤ 7 * R := by
        have := Metric.infDist_le_infDist_add_dist (x := projA (ψ y)) (y := projA (ψ x')) (s := W i)
        linarith
      have hyb : Metric.infDist (projB (ψ y)) (W i) ≤ 7 * R := by
        have := Metric.infDist_le_infDist_add_dist (x := projB (ψ y)) (y := projB (ψ x')) (s := W i)
        linarith
      have hzb : |zW i (projB (ψ y)) - zW i (projB (ψ x'))| ≤ 2 * R := by
        rw [← Real.dist_eq]; have := (hzW_lip i).dist_le_mul (projB (ψ y)) (projB (ψ x'))
        simp at this; linarith
      have hza : |zW i (projA (ψ y)) - zW i (projA (ψ x'))| ≤ 2 * R := by
        rw [← Real.dist_eq]; have := (hzW_lip i).dist_le_mul (projA (ψ y)) (projA (ψ x'))
        simp at this; linarith
      have h4R : 4 * R ≤ ε₁ / 2 * (0.03 * Δ) := by
        have hmul := mul_le_mul_of_nonneg_left hh_ε₁ hε₁_pos.le
        have : ε₁ * (72 / ε₁ * R) = 72 * R := by field_simp [hε₁_pos.ne']
        linarith
      have hsplit : zW i (projB (ψ x')) - zW i (projA (ψ x')) =
          (zW i (projB (ψ y)) - zW i (projA (ψ y))) - (zW i (projB (ψ y)) - zW i (projB (ψ x'))) +
            (zW i (projA (ψ y)) - zW i (projA (ψ x'))) := by ring
      have habs : |zW i (projB (ψ x')) - zW i (projA (ψ x'))| ≤
          |zW i (projB (ψ y)) - zW i (projA (ψ y))| + |zW i (projB (ψ y)) - zW i (projB (ψ x'))| +
            |zW i (projA (ψ y)) - zW i (projA (ψ x'))| := by
        rw [hsplit]
        linarith [abs_add_le ((zW i (projB (ψ y)) - zW i (projA (ψ y))) -
            (zW i (projB (ψ y)) - zW i (projB (ψ x')))) (zW i (projA (ψ y)) - zW i (projA (ψ x'))),
          abs_sub (zW i (projB (ψ y)) - zW i (projA (ψ y))) (zW i (projB (ψ y)) - zW i (projB (ψ x')))]
      exact ⟨hya, hyb, by linarith⟩
    exact huniq1 y i₁ i₂ (htrans i₁ hy₁) (htrans i₂ hy₂)
  · intro y k₁ k₂ hy₁ hy₂
    have htrans : ∀ k : ι₂,
        y ∈ closedNbhd (2 * R) (ψ ⁻¹' hierStratumSet R Δ ε₁ ε₂ Y p m projA projB W zW (WI k) (zI k)) →
        let Δz := zI k (projB (ψ y)) - zI k (projA (ψ y))
        Metric.infDist (projA (ψ y)) (WI k) ≤ 7 * R ∧ Metric.infDist (projB (ψ y)) (WI k) ≤ 7 * R ∧
        (1 - ε₂) * (0.03 * Δ) ≤ ‖Δz‖ ∧
        (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |Δz 0 / ‖Δz‖| ∧
        (1 / 4 : ℝ) * Real.sqrt ε₁ ≤ |Δz 1 / ‖Δz‖| := by
      rintro k ⟨x', ⟨⟨hbad, hda, hdb, hnorm⟩, hexcl⟩, hdist⟩
      have hxy : dist (ψ y) (ψ x') ≤ 2 * R := by
        have := hψ.dist_le_mul y x'; simp at this; linarith
      have hexcl_a : ∀ a : ι₁, WI k ⊆ W a →
          |zW a (projB (ψ x')) - zW a (projA (ψ x'))| < (1 - ε₁ / 2) * (0.03 * Δ) := by
        intro a hsub
        by_contra hge
        push Not at hge
        apply hexcl
        refine Set.mem_iUnion.mpr ⟨a, hbad, ?_, ?_, hge⟩
        · exact (Metric.infDist_le_infDist_of_subset hsub (hWI_ne k)).trans hda
        · exact (Metric.infDist_le_infDist_of_subset hsub (hWI_ne k)).trans hdb
      exact transfer_codim2_bounds hR hh hε₁_pos hε₁_le hε₂_pos hε₂_le hh_ε₂ hh_ε₁
        hprojA hprojB (hWI_sub k).1 (hWI_sub k).2 (hzW_lip (pair k).1) (hzW_lip (pair k).2)
        (hzI_lip k) (fun q => (hcompat k q).1) (fun q => (hcompat k q).2) hxy hda hdb
        hnorm (hnorm_le k y) (hexcl_a (pair k).1 (hWI_sub k).1) (hexcl_a (pair k).2 (hWI_sub k).2)
    exact huniq2 y k₁ k₂ (htrans k₁ hy₁) (htrans k₂ hy₂)

end Rank2WallBC.Prop64
