-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs

/-!
# Theorem 1.4(c): Explicit `ℍ³` Convex-Chamber Locking Obstruction

Proves Theorem 1.4(c) unconditionally (zero external axioms or hypotheses):
1. Exact hyperbolic distance formulas `sinh d((x, y, z), W₁) = y / z` and
   `sinh d((x, y, z), W₂) = x / z` for every `(x, y, z) ∈ C = {x ≥ 0, y ≥ 0, z > 0}`.
2. Unit-speed geodesic parametrization `Isometry (H3.semicircle δ)` and chamber containment
   `∀ t, H3.semicircle δ t ∈ H3.chamber`.
3. Exact distance evaluation along `α_δ(t)`, constant product `δ / (1 + δ²)`, uniform boundary
   adherence `sup_t d(α_δ(t), ∂C) ≤ arsinh(√(δ / (1 + δ²))) < √δ → 0` (explicitly for
   `δ_k = 1 / (k + 2)`), and two-sided divergence `≥ arsinh 1` (and `→ +∞`) from `W₂` as
   `t → -∞` and from `W₁` as `t → +∞`.
-/

@[expose] public section

open Filter Topology

namespace Rank2WallBC.H3

/-! ### Exact distance to the orthogonal walls `W₁ = {y = 0}` and `W₂ = {x = 0}` -/

private theorem arcosh_sqrt_one_add_sq {a : ℝ} (ha : 0 ≤ a) :
    Real.arcosh (Real.sqrt (1 + a ^ 2)) = Real.arsinh a := by
  have hge : 1 ≤ Real.sqrt (1 + a ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hnn : 0 ≤ Real.arsinh a := Real.arsinh_nonneg_iff.mpr ha
  rw [← Real.arcosh_cosh hnn]
  congr 1
  rw [Real.cosh_arsinh]

/-- Nearest point on `W₁ = {y = 0}` to `p = (x, y, z)` is `(x, 0, √(y² + z²))`. -/
noncomputable def projWall1 (p : H3) : H3 where
  x := p.x
  y := 0
  z := Real.sqrt (p.y ^ 2 + p.z ^ 2)
  hz := Real.sqrt_pos.mpr (by have := p.hz; positivity)

/-- Nearest point on `W₂ = {x = 0}` to `p = (x, y, z)` is `(0, y, √(x² + z²))`. -/
noncomputable def projWall2 (p : H3) : H3 where
  x := 0
  y := p.y
  z := Real.sqrt (p.x ^ 2 + p.z ^ 2)
  hz := Real.sqrt_pos.mpr (by have := p.hz; positivity)

theorem projWall1_mem (p : H3) : projWall1 p ∈ wall1 := rfl
theorem projWall2_mem (p : H3) : projWall2 p ∈ wall2 := rfl

theorem projWall1_mem_chamber {p : H3} (hp : p ∈ chamber) : projWall1 p ∈ chamber :=
  ⟨hp.1, le_rfl⟩

theorem projWall2_mem_chamber {p : H3} (hp : p ∈ chamber) : projWall2 p ∈ chamber :=
  ⟨le_rfl, hp.2⟩

theorem dist_projWall1 {p : H3} (hy : 0 ≤ p.y) :
    dist p (projWall1 p) = Real.arsinh (p.y / p.z) := by
  rw [dist_eq, lorentzArg]
  dsimp only [projWall1]
  have hz : 0 < p.z := p.hz
  set r := Real.sqrt (p.y ^ 2 + p.z ^ 2) with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = p.y ^ 2 + p.z ^ 2 := Real.sq_sqrt (by positivity)
  have harg : 1 + ((p.x - p.x) ^ 2 + (p.y - 0) ^ 2 + (p.z - r) ^ 2) / (2 * p.z * r) =
      Real.sqrt (1 + (p.y / p.z) ^ 2) := by
    have hlhs : 1 + ((p.x - p.x) ^ 2 + (p.y - 0) ^ 2 + (p.z - r) ^ 2) / (2 * p.z * r) = r / p.z := by
      have hden : 2 * p.z * r ≠ 0 := by positivity
      field_simp [hden, hz.ne']
      nlinarith [hrsq]
    rw [hlhs]
    have h1 : 1 + (p.y / p.z) ^ 2 = (p.y ^ 2 + p.z ^ 2) / p.z ^ 2 := by
      field_simp [hz.ne']; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hz.le]
  rw [harg]
  exact arcosh_sqrt_one_add_sq (div_nonneg hy hz.le)

theorem dist_projWall2 {p : H3} (hx : 0 ≤ p.x) :
    dist p (projWall2 p) = Real.arsinh (p.x / p.z) := by
  rw [dist_eq, lorentzArg]
  dsimp only [projWall2]
  have hz : 0 < p.z := p.hz
  set r := Real.sqrt (p.x ^ 2 + p.z ^ 2) with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = p.x ^ 2 + p.z ^ 2 := Real.sq_sqrt (by positivity)
  have harg : 1 + ((p.x - 0) ^ 2 + (p.y - p.y) ^ 2 + (p.z - r) ^ 2) / (2 * p.z * r) =
      Real.sqrt (1 + (p.x / p.z) ^ 2) := by
    have hlhs : 1 + ((p.x - 0) ^ 2 + (p.y - p.y) ^ 2 + (p.z - r) ^ 2) / (2 * p.z * r) = r / p.z := by
      have hden : 2 * p.z * r ≠ 0 := by positivity
      field_simp [hden, hz.ne']
      nlinarith [hrsq]
    rw [hlhs]
    have h1 : 1 + (p.x / p.z) ^ 2 = (p.x ^ 2 + p.z ^ 2) / p.z ^ 2 := by
      field_simp [hz.ne']; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hz.le]
  rw [harg]
  exact arcosh_sqrt_one_add_sq (div_nonneg hx hz.le)

theorem le_dist_of_mem_wall1 {p q : H3} (hy : 0 ≤ p.y) (hq : q ∈ wall1) :
    Real.arsinh (p.y / p.z) ≤ dist p q := by
  rw [← dist_projWall1 hy, dist_eq, dist_eq]
  apply arcosh_le_arcosh_of_one_le (one_le_lorentzArg p (projWall1 p))
  unfold lorentzArg projWall1
  change q.y = 0 at hq
  rw [hq]
  simp only [sub_self, zero_pow two_ne_zero, zero_add, sub_zero]
  have hz : 0 < p.z := p.hz
  have hqz : 0 < q.z := q.hz
  set r := Real.sqrt (p.y ^ 2 + p.z ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = p.y ^ 2 + p.z ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (p.y ^ 2 + (p.z - r) ^ 2) / (2 * p.z * r) = r / p.z - 1 := by
    field_simp [hz.ne', hrpos.ne']
    nlinarith [hrsq]
  have h2 : r / p.z - 1 ≤ ((p.x - q.x) ^ 2 + p.y ^ 2 + (p.z - q.z) ^ 2) /
      (2 * p.z * q.z) := by
    rw [le_div_iff₀ (by positivity)]
    have hsub : (r / p.z - 1) * (2 * p.z * q.z) = 2 * r * q.z - 2 * p.z * q.z := by
      field_simp [hz.ne']
    rw [hsub]
    nlinarith [sq_nonneg (p.x - q.x), sq_nonneg (r - q.z), hrsq]
  linarith

theorem le_dist_of_mem_wall2 {p q : H3} (hx : 0 ≤ p.x) (hq : q ∈ wall2) :
    Real.arsinh (p.x / p.z) ≤ dist p q := by
  rw [← dist_projWall2 hx, dist_eq, dist_eq]
  apply arcosh_le_arcosh_of_one_le (one_le_lorentzArg p (projWall2 p))
  unfold lorentzArg projWall2
  change q.x = 0 at hq
  rw [hq]
  simp only [sub_self, zero_pow two_ne_zero, add_zero, sub_zero]
  have hz : 0 < p.z := p.hz
  have hqz : 0 < q.z := q.hz
  set r := Real.sqrt (p.x ^ 2 + p.z ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = p.x ^ 2 + p.z ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (p.x ^ 2 + (p.z - r) ^ 2) / (2 * p.z * r) = r / p.z - 1 := by
    field_simp [hz.ne', hrpos.ne']
    nlinarith [hrsq]
  have h2 : r / p.z - 1 ≤ (p.x ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2) /
      (2 * p.z * q.z) := by
    rw [le_div_iff₀ (by positivity)]
    have hsub : (r / p.z - 1) * (2 * p.z * q.z) = 2 * r * q.z - 2 * p.z * q.z := by
      field_simp [hz.ne']
    rw [hsub]
    nlinarith [sq_nonneg (p.y - q.y), sq_nonneg (r - q.z), hrsq]
  linarith

/-- Exact hyperbolic distance from `p ∈ C` to `W₁ = {y = 0}`: `d(p, W₁) = arsinh(p.y / p.z)`. -/
theorem infDist_wall1 {p : H3} (hp : p ∈ chamber) :
    Metric.infDist p wall1 = Real.arsinh (p.y / p.z) := by
  have hne : wall1.Nonempty := ⟨projWall1 p, projWall1_mem p⟩
  apply le_antisymm
  · rw [← dist_projWall1 hp.2]
    exact Metric.infDist_le_dist_of_mem (projWall1_mem p)
  · exact (Metric.le_infDist hne).mpr fun q hq => le_dist_of_mem_wall1 hp.2 hq

/-- Exact hyperbolic distance from `p ∈ C` to `W₂ = {x = 0}`: `d(p, W₂) = arsinh(p.x / p.z)`. -/
theorem infDist_wall2 {p : H3} (hp : p ∈ chamber) :
    Metric.infDist p wall2 = Real.arsinh (p.x / p.z) := by
  have hne : wall2.Nonempty := ⟨projWall2 p, projWall2_mem p⟩
  apply le_antisymm
  · rw [← dist_projWall2 hp.1]
    exact Metric.infDist_le_dist_of_mem (projWall2_mem p)
  · exact (Metric.le_infDist hne).mpr fun q hq => le_dist_of_mem_wall2 hp.1 hq

/-- Exact hyperbolic sine formula `sinh d(p, W₁) = p.y / p.z` for `p ∈ C`. -/
theorem sinh_infDist_wall1 {p : H3} (hp : p ∈ chamber) :
    Real.sinh (Metric.infDist p wall1) = p.y / p.z := by
  rw [infDist_wall1 hp, Real.sinh_arsinh]

/-- Exact hyperbolic sine formula `sinh d(p, W₂) = p.x / p.z` for `p ∈ C`. -/
theorem sinh_infDist_wall2 {p : H3} (hp : p ∈ chamber) :
    Real.sinh (Metric.infDist p wall2) = p.x / p.z := by
  rw [infDist_wall2 hp, Real.sinh_arsinh]

/-- Distance from `p ∈ C` to the chamber boundary `∂C = (W₁ ∩ C) ∪ (W₂ ∩ C)` equals
`min (d(p, W₁)) (d(p, W₂))`. -/
theorem infDist_chamberBoundary {p : H3} (hp : p ∈ chamber) :
    Metric.infDist p chamberBoundary =
      min (Real.arsinh (p.y / p.z)) (Real.arsinh (p.x / p.z)) := by
  have h1 : projWall1 p ∈ chamberBoundary := Or.inl ⟨projWall1_mem p, projWall1_mem_chamber hp⟩
  have h2 : projWall2 p ∈ chamberBoundary := Or.inr ⟨projWall2_mem p, projWall2_mem_chamber hp⟩
  have hne : chamberBoundary.Nonempty := ⟨projWall1 p, h1⟩
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · rw [← dist_projWall1 hp.2]; exact Metric.infDist_le_dist_of_mem h1
    · rw [← dist_projWall2 hp.1]; exact Metric.infDist_le_dist_of_mem h2
  · refine (Metric.le_infDist hne).mpr fun q hq => ?_
    rcases hq with ⟨hq1, _⟩ | ⟨hq2, _⟩
    · exact (min_le_left _ _).trans (le_dist_of_mem_wall1 hp.2 hq1)
    · exact (min_le_right _ _).trans (le_dist_of_mem_wall2 hp.1 hq2)

/-! ### Complete unit-speed semicircle geodesic `α_δ` in `C` -/

theorem semicircle_mem_chamber {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    semicircle δ t ∈ chamber := by
  refine ⟨?_, ?_⟩
  · change 0 ≤ 1 / (1 + Real.exp (2 * t))
    positivity
  · change 0 ≤ δ / (1 + Real.exp (-2 * t))
    positivity

/-- Exact hyperbolic-speed parametrization: `α_δ : ℝ → ℍ³` is an isometry (`d(α_δ(s), α_δ(t)) = |s - t|`). -/
theorem semicircle_isometry (δ : ℝ) : Isometry (semicircle δ) := by
  refine Isometry.of_dist_eq fun s t => ?_
  rw [dist_eq, Real.dist_eq]
  have hlorentz : lorentzArg (semicircle δ s) (semicircle δ t) = Real.cosh (s - t) := by
    unfold lorentzArg semicircle
    simp only
    set es := Real.exp s
    set et := Real.exp t
    have hes : 0 < es := Real.exp_pos s
    have het : 0 < et := Real.exp_pos t
    have h2s : Real.exp (2 * s) = es ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have h2t : Real.exp (2 * t) = et ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hm2s : Real.exp (-2 * s) = (es ^ 2)⁻¹ := by rw [neg_mul, Real.exp_neg, h2s]
    have hm2t : Real.exp (-2 * t) = (et ^ 2)⁻¹ := by rw [neg_mul, Real.exp_neg, h2t]
    have hcs : Real.cosh s = (es + es⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
    have hct : Real.cosh t = (et + et⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
    have hcst : Real.cosh (s - t) = (es / et + et / es) / 2 := by
      rw [Real.cosh_eq, Real.exp_sub, neg_sub, Real.exp_sub]
    have hsq : Real.sqrt (1 + δ ^ 2) ^ 2 = 1 + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hrtpos : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [h2s, h2t, hm2s, hm2t, hcs, hct, hcst]
    have h1 : 1 + es ^ 2 ≠ 0 := by positivity
    have h2 : 1 + et ^ 2 ≠ 0 := by positivity
    have h3 : es + es⁻¹ ≠ 0 := by positivity
    have h4 : et + et⁻¹ ≠ 0 := by positivity
    have h5 : 1 + (es ^ 2)⁻¹ ≠ 0 := by positivity
    have h6 : 1 + (et ^ 2)⁻¹ ≠ 0 := by positivity
    field_simp [hes.ne', het.ne', hrtpos.ne', h1, h2, h3, h4, h5, h6]
    rw [hsq]
    ring
  rw [hlorentz, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

/-- Along `α_δ(t)`, `sinh d(α_δ(t), W₁) = δ e^t / √(1 + δ²)`. -/
theorem sinh_dist_semicircle_wall1 {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Real.sinh (Metric.infDist (semicircle δ t) wall1) =
      δ * Real.exp t / Real.sqrt (1 + δ ^ 2) := by
  rw [sinh_infDist_wall1 (semicircle_mem_chamber hδ t)]
  unfold semicircle
  simp only
  set et := Real.exp t
  have het : 0 < et := Real.exp_pos t
  have hm2t : Real.exp (-2 * t) = (et ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, sq]
  have hct : Real.cosh t = (et + et⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  have hrt : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hm2t, hct]
  have h1 : 1 + (et ^ 2)⁻¹ ≠ 0 := by positivity
  have h2 : et + et⁻¹ ≠ 0 := by positivity
  field_simp [het.ne', hrt.ne', h1, h2]

/-- Along `α_δ(t)`, `sinh d(α_δ(t), W₂) = e^{-t} / √(1 + δ²)`. -/
theorem sinh_dist_semicircle_wall2 {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Real.sinh (Metric.infDist (semicircle δ t) wall2) =
      Real.exp (-t) / Real.sqrt (1 + δ ^ 2) := by
  rw [sinh_infDist_wall2 (semicircle_mem_chamber hδ t)]
  unfold semicircle
  simp only
  set et := Real.exp t
  have het : 0 < et := Real.exp_pos t
  have h2t : Real.exp (2 * t) = et ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hmt : Real.exp (-t) = et⁻¹ := Real.exp_neg t
  have hct : Real.cosh t = (et + et⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  have hrt : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [h2t, hmt, hct]
  have h1 : 1 + et ^ 2 ≠ 0 := by positivity
  have h2 : et + et⁻¹ ≠ 0 := by positivity
  field_simp [het.ne', hrt.ne', h1, h2]
  ring

/-- Constant product identity `sinh d(α_δ(t), W₁) · sinh d(α_δ(t), W₂) = δ / (1 + δ²)`. -/
theorem sinh_dist_semicircle_prod {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Real.sinh (Metric.infDist (semicircle δ t) wall1) *
      Real.sinh (Metric.infDist (semicircle δ t) wall2) = δ / (1 + δ ^ 2) := by
  rw [sinh_dist_semicircle_wall1 hδ t, sinh_dist_semicircle_wall2 hδ t]
  have hsq : Real.sqrt (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2) = 1 + δ ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (δ * Real.exp t / Real.sqrt (1 + δ ^ 2)) * (Real.exp (-t) / Real.sqrt (1 + δ ^ 2))
      = (δ * (Real.exp t * Real.exp (-t))) / (Real.sqrt (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2)) := by
        ring
    _ = δ / (1 + δ ^ 2) := by rw [hexp, mul_one, hsq]

private theorem arsinh_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.arsinh u < u := by
  rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
  have h1 : u < Real.sinh u := by
    have hgt : 0 < Real.sinh u - u := by
      have hderiv : ∀ x ∈ Set.Icc 0 u, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh x - 1) x :=
        fun x _ => (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      have hstrict : StrictMonoOn (fun s => Real.sinh s - s) (Set.Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici 0)
        · exact (Real.continuous_sinh.sub continuous_id).continuousOn
        · intro x hx
          rw [interior_Ici] at hx
          have hd : deriv (fun s => Real.sinh s - s) x = Real.cosh x - 1 :=
            ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).deriv
          rw [hd]
          have hcosh : 1 < Real.cosh x := by
            have := Real.one_lt_cosh.mpr hx.ne'
            exact this
          linarith
      have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
      have hu' : u ∈ Set.Ici (0 : ℝ) := hu.le
      have := hstrict h0 hu' hu
      simpa using this
    linarith
  exact h1

/-- Uniform boundary adherence bound: for all `t ∈ ℝ` and `δ > 0`,
`d(α_δ(t), ∂C) ≤ arsinh(√(δ / (1 + δ²))) < √δ`. -/
theorem infDist_semicircle_chamberBoundary_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Metric.infDist (semicircle δ t) chamberBoundary ≤
      Real.arsinh (Real.sqrt (δ / (1 + δ ^ 2))) ∧
    Real.arsinh (Real.sqrt (δ / (1 + δ ^ 2))) < Real.sqrt δ := by
  have h1 := sinh_dist_semicircle_wall1 hδ t
  have h2 := sinh_dist_semicircle_wall2 hδ t
  have hprod := sinh_dist_semicircle_prod hδ t
  have ha : 0 ≤ δ * Real.exp t / Real.sqrt (1 + δ ^ 2) := by positivity
  have hb : 0 ≤ Real.exp (-t) / Real.sqrt (1 + δ ^ 2) := by positivity
  have hmin : min (δ * Real.exp t / Real.sqrt (1 + δ ^ 2))
      (Real.exp (-t) / Real.sqrt (1 + δ ^ 2)) ≤ Real.sqrt (δ / (1 + δ ^ 2)) := by
    set A := δ * Real.exp t / Real.sqrt (1 + δ ^ 2)
    set B := Real.exp (-t) / Real.sqrt (1 + δ ^ 2)
    have hAB : A * B = δ / (1 + δ ^ 2) := by rw [← h1, ← h2, hprod]
    have hsq : (min A B) ^ 2 ≤ δ / (1 + δ ^ 2) := by
      rw [← hAB, sq]
      exact mul_le_mul (min_le_left A B) (min_le_right A B) (le_min ha hb) ha
    exact (Real.le_sqrt (le_min ha hb) (by positivity)).mpr hsq
  have hmem := semicircle_mem_chamber hδ t
  have hbd : Metric.infDist (semicircle δ t) chamberBoundary =
      min (Metric.infDist (semicircle δ t) wall1) (Metric.infDist (semicircle δ t) wall2) := by
    rw [infDist_chamberBoundary hmem, infDist_wall1 hmem, infDist_wall2 hmem]
  have hd1 : Metric.infDist (semicircle δ t) wall1 =
      Real.arsinh (δ * Real.exp t / Real.sqrt (1 + δ ^ 2)) := by
    rw [← h1, Real.arsinh_sinh]
  have hd2 : Metric.infDist (semicircle δ t) wall2 =
      Real.arsinh (Real.exp (-t) / Real.sqrt (1 + δ ^ 2)) := by
    rw [← h2, Real.arsinh_sinh]
  constructor
  · rw [hbd, hd1, hd2]
    rcases le_total (δ * Real.exp t / Real.sqrt (1 + δ ^ 2))
        (Real.exp (-t) / Real.sqrt (1 + δ ^ 2)) with hle | hle
    · rw [min_eq_left (Real.arsinh_le_arsinh.mpr hle)]
      exact Real.arsinh_le_arsinh.mpr ((min_eq_left hle) ▸ hmin)
    · rw [min_eq_right (Real.arsinh_le_arsinh.mpr hle)]
      exact Real.arsinh_le_arsinh.mpr ((min_eq_right hle) ▸ hmin)
  · have hpos : 0 < Real.sqrt (δ / (1 + δ ^ 2)) := Real.sqrt_pos.mpr (by positivity)
    have hlt1 : Real.arsinh (Real.sqrt (δ / (1 + δ ^ 2))) < Real.sqrt (δ / (1 + δ ^ 2)) :=
      arsinh_lt_self_of_pos hpos
    have hlt2 : Real.sqrt (δ / (1 + δ ^ 2)) ≤ Real.sqrt δ := by
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact lt_of_lt_of_le hlt1 hlt2

/-- Pointwise lower bound `d(α_δ(t), W₂) ≥ arsinh 1` on the negative tail
`t ≤ -(1/2) log(1 + δ²)`. -/
theorem arsinh_one_le_infDist_wall2 {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : t ≤ -(1 / 2 : ℝ) * Real.log (1 + δ ^ 2)) :
    Real.arsinh 1 ≤ Metric.infDist (semicircle δ t) wall2 := by
  have hd2 : Metric.infDist (semicircle δ t) wall2 =
      Real.arsinh (Real.exp (-t) / Real.sqrt (1 + δ ^ 2)) := by
    rw [← sinh_dist_semicircle_wall2 hδ t, Real.arsinh_sinh]
  rw [hd2]
  apply Real.arsinh_le_arsinh.mpr
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
  have h1 : (1 / 2 : ℝ) * Real.log (1 + δ ^ 2) ≤ -t := by linarith
  calc Real.sqrt (1 + δ ^ 2) = Real.exp ((1 / 2 : ℝ) * Real.log (1 + δ ^ 2)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr h1

/-- Pointwise lower bound `d(α_δ(t), W₁) ≥ arsinh 1` on the positive tail
`t ≥ log(√(1 + δ²) / δ)`. -/
theorem arsinh_one_le_infDist_wall1 {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : Real.log (Real.sqrt (1 + δ ^ 2) / δ) ≤ t) :
    Real.arsinh 1 ≤ Metric.infDist (semicircle δ t) wall1 := by
  have hd1 : Metric.infDist (semicircle δ t) wall1 =
      Real.arsinh (δ * Real.exp t / Real.sqrt (1 + δ ^ 2)) := by
    rw [← sinh_dist_semicircle_wall1 hδ t, Real.arsinh_sinh]
  rw [hd1]
  apply Real.arsinh_le_arsinh.mpr
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
  have hpos : 0 < Real.sqrt (1 + δ ^ 2) / δ := by positivity
  have hexp : Real.sqrt (1 + δ ^ 2) / δ ≤ Real.exp t := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr ht
  calc Real.sqrt (1 + δ ^ 2) = δ * (Real.sqrt (1 + δ ^ 2) / δ) := by field_simp [hδ.ne']
    _ ≤ δ * Real.exp t := mul_le_mul_of_nonneg_left hexp hδ.le

/-- Along `α_δ(t)`, `d(α_δ(t), W₂) → +∞` as `t → -∞`. -/
theorem tendsto_infDist_wall2_atBot {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => Metric.infDist (semicircle δ t) wall2) atBot atTop := by
  have heq : (fun t => Metric.infDist (semicircle δ t) wall2) =
      fun t => Real.arsinh (Real.exp (-t) / Real.sqrt (1 + δ ^ 2)) := by
    ext t
    rw [← sinh_dist_semicircle_wall2 hδ t, Real.arsinh_sinh]
  rw [heq]
  have hrt : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Tendsto (fun t : ℝ => Real.exp (-t) / Real.sqrt (1 + δ ^ 2)) atBot atTop := by
    refine Tendsto.atTop_div_const hrt ?_
    exact Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [tendsto_atTop.mp h1 (Real.sinh M)] with t ht
  calc M = Real.arsinh (Real.sinh M) := (Real.arsinh_sinh M).symm
    _ ≤ Real.arsinh (Real.exp (-t) / Real.sqrt (1 + δ ^ 2)) := Real.arsinh_le_arsinh.mpr ht

/-- Along `α_δ(t)`, `d(α_δ(t), W₁) → +∞` as `t → +∞`. -/
theorem tendsto_infDist_wall1_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => Metric.infDist (semicircle δ t) wall1) atTop atTop := by
  have heq : (fun t => Metric.infDist (semicircle δ t) wall1) =
      fun t => Real.arsinh (δ * Real.exp t / Real.sqrt (1 + δ ^ 2)) := by
    ext t
    rw [← sinh_dist_semicircle_wall1 hδ t, Real.arsinh_sinh]
  rw [heq]
  have hrt : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Tendsto (fun t : ℝ => δ * Real.exp t / Real.sqrt (1 + δ ^ 2)) atTop atTop := by
    refine Tendsto.atTop_div_const hrt ?_
    exact Tendsto.const_mul_atTop hδ Real.tendsto_exp_atTop
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [tendsto_atTop.mp h1 (Real.sinh M)] with t ht
  calc M = Real.arsinh (Real.sinh M) := (Real.arsinh_sinh M).symm
    _ ≤ Real.arsinh (δ * Real.exp t / Real.sqrt (1 + δ ^ 2)) := Real.arsinh_le_arsinh.mpr ht

/-- **Main Theorem 1.4(c) (`thm:higher-dim-as96`, part (c)):**
In the upper half-space model `ℍ³`, for the right-angled convex chamber
`C = {x ≥ 0, y ≥ 0, z > 0}` bounded by orthogonal walls `W₁ = {y = 0}` and `W₂ = {x = 0}`,
the explicit sequence of complete unit-speed geodesics `α_k := semicircle (1 / (k + 2))` in `C`
satisfies:
1. Every `α_k` is an isometric embedding `ℝ → ℍ³` taking values in `C`;
2. `sup_{t ∈ ℝ} d(α_k(t), ∂C) → 0` as `k → ∞` (bounded above by `arsinh(√(δ_k/(1+δ_k²))) < √δ_k`);
3. For every `k`, `d(α_k(t), W₂) ≥ arsinh 1` for all `t ≤ -(1/2) log(1 + δ_k²)` with
   `d(α_k(t), W₂) → +∞` as `t → -∞`;
4. For every `k`, `d(α_k(t), W₁) ≥ arsinh 1` for all `t ≥ log(√(1 + δ_k²) / δ_k)` with
   `d(α_k(t), W₁) → +∞` as `t → +∞`. -/
theorem thm_1_4_c :
    let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
    let α : ℕ → ℝ → H3 := fun k => semicircle (δ k)
    (∀ k, Isometry (α k)) ∧
    (∀ k t, α k t ∈ chamber) ∧
    (∀ k t, Metric.infDist (α k t) chamberBoundary ≤ Real.arsinh (Real.sqrt (δ k / (1 + δ k ^ 2))) ∧
            Real.arsinh (Real.sqrt (δ k / (1 + δ k ^ 2))) < Real.sqrt (δ k)) ∧
    Tendsto (fun k => ⨆ t : ℝ, Metric.infDist (α k t) chamberBoundary) atTop (𝓝 0) ∧
    (∀ k, ∀ t ≤ -(1 / 2 : ℝ) * Real.log (1 + δ k ^ 2),
      Real.arsinh 1 ≤ Metric.infDist (α k t) wall2) ∧
    (∀ k, Tendsto (fun t => Metric.infDist (α k t) wall2) atBot atTop) ∧
    (∀ k, ∀ t ≥ Real.log (Real.sqrt (1 + δ k ^ 2) / δ k),
      Real.arsinh 1 ≤ Metric.infDist (α k t) wall1) ∧
    (∀ k, Tendsto (fun t => Metric.infDist (α k t) wall1) atTop atTop) := by
  intro δ α
  have hδpos : ∀ k : ℕ, 0 < δ k := fun k => by
    change 0 < 1 / ((k : ℝ) + 2)
    positivity
  refine ⟨fun k => semicircle_isometry (δ k),
          fun k t => semicircle_mem_chamber (hδpos k) t,
          fun k t => infDist_semicircle_chamberBoundary_le (hδpos k) t,
          ?_,
          fun k t ht => arsinh_one_le_infDist_wall2 (hδpos k) ht,
          fun k => tendsto_infDist_wall2_atBot (hδpos k),
          fun k t ht => arsinh_one_le_infDist_wall1 (hδpos k) ht,
          fun k => tendsto_infDist_wall1_atTop (hδpos k)⟩
  have hlow : ∀ k : ℕ, 0 ≤ ⨆ t : ℝ, Metric.infDist (α k t) chamberBoundary := fun k =>
    le_ciSup_of_le ⟨Real.sqrt (δ k), by
      rintro _ ⟨t, rfl⟩
      have h := infDist_semicircle_chamberBoundary_le (hδpos k) t
      exact (h.1.trans h.2.le)⟩ 0 Metric.infDist_nonneg
  have hhigh : ∀ k : ℕ, (⨆ t : ℝ, Metric.infDist (α k t) chamberBoundary) ≤ Real.sqrt (δ k) := fun k =>
    ciSup_le fun t => by
      have h := infDist_semicircle_chamberBoundary_le (hδpos k) t
      exact h.1.trans h.2.le
  have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (δ k)) atTop (𝓝 0) := by
    have hδ0 : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    have hcomp : Tendsto (fun k : ℕ => Real.sqrt (δ k)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hδ0
    rwa [Real.sqrt_zero] at hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt hlow hhigh

end Rank2WallBC.H3
