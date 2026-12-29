-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Core definitions for `Rank2WallBC`

All mathematical definitions appearing in the main statements live in this single file:
1. The upper half-space model `H3` of hyperbolic 3-space with its exact `arcosh` metric,
   orthogonal totally geodesic walls `W1`, `W2`, right-angled chamber `C`, boundary `∂C`,
   and explicit complete semicircle geodesic family `α_δ` (Theorem 1.4(c)).
2. `CAT(0)` metric spaces, geodesic convexity, nearest-point projection, geometric actions,
   the operator diameter-halving class `MemODH` / `UniformODH` (Definition 2.1, citing Goel 2026
   Definition 2.2), `badSet` (Section 2(3)), `CAT(0)` trees of spaces `IsTreeOfSpaces`, and
   the cited tree-of-spaces closure hypothesis `CAT0TreeOfSpacesClosure` (Goel 2026 Theorem 4.4(1)).
3. Wall-cut systems for the N-fold `CAT(0)` chamber reduction (Theorem 1.4(a)).
4. Radial-band naive and hierarchically excluded stratum neighborhoods (Theorem 1.4(b),
   Proposition 6.4).
5. The anisotropic quadratic form `q(x) = x₁² + … + x₅² - √2 x₆²` over `ℤ[√2]`, the upper sheet
   `H⁵`, commuting rotations `γ₁, γ₂ ∈ O⁺(q; ℤ[√2])`, and congruence towers (Theorem 1.2).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Rank2WallBC

/-! ## 1. Upper half-space model `H3` of hyperbolic 3-space (Theorem 1.4(c)) -/

/-- The upper half-space model `ℍ³ = {(x, y, z) ∈ ℝ³ : z > 0}`. -/
@[ext]
structure H3 where
  /-- First horizontal coordinate `x`. -/
  x : ℝ
  /-- Second horizontal coordinate `y`. -/
  y : ℝ
  /-- Vertical coordinate `z > 0`. -/
  z : ℝ
  /-- Positivity of the vertical coordinate. -/
  hz : 0 < z

namespace H3

/-- The hyperbolic cosine of the hyperbolic distance between `p` and `q` in `ℍ³`:
`1 + ((p.x - q.x)² + (p.y - q.y)² + (p.z - q.z)²) / (2 p.z q.z)`. -/
noncomputable def lorentzArg (p q : H3) : ℝ :=
  1 + ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2) / (2 * p.z * q.z)

/-- Exact hyperbolic distance in the upper half-space model `ℍ³`. -/
noncomputable def hypDist (p q : H3) : ℝ :=
  Real.arcosh (lorentzArg p q)

/-- Hyperboloid coordinates `(u₀, u₁, u₂, u₃)` in Minkowski space `ℝ^{3,1}` with `u₃ > 0`. -/
noncomputable def toHyp (p : H3) : Fin 4 → ℝ
  | 0 => p.x / p.z
  | 1 => p.y / p.z
  | 2 => (p.x ^ 2 + p.y ^ 2 + p.z ^ 2 - 1) / (2 * p.z)
  | 3 => (p.x ^ 2 + p.y ^ 2 + p.z ^ 2 + 1) / (2 * p.z)

/-- Negative Lorentz inner product `u₃ v₃ - u₀ v₀ - u₁ v₁ - u₂ v₂` on `ℝ^{3,1}`. -/
def lorentzB (u v : Fin 4 → ℝ) : ℝ :=
  u 3 * v 3 - u 0 * v 0 - u 1 * v 1 - u 2 * v 2

theorem lorentzB_toHyp (p q : H3) : lorentzB (toHyp p) (toHyp q) = lorentzArg p q := by
  unfold lorentzB toHyp lorentzArg
  have hp : p.z ≠ 0 := p.hz.ne'
  have hq : q.z ≠ 0 := q.hz.ne'
  field_simp
  ring

theorem lorentzB_toHyp_self (p : H3) : lorentzB (toHyp p) (toHyp p) = 1 := by
  rw [lorentzB_toHyp, lorentzArg]
  simp

theorem toHyp_three_pos (p : H3) : 0 < toHyp p 3 := by
  unfold toHyp
  have hp : 0 < p.z := p.hz
  positivity

theorem one_le_lorentzArg (p q : H3) : 1 ≤ lorentzArg p q := by
  unfold lorentzArg
  have hp : 0 < p.z := p.hz
  have hq : 0 < q.z := q.hz
  have hnum : 0 ≤ (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2 := by positivity
  have hden : 0 < 2 * p.z * q.z := by positivity
  linarith [div_nonneg hnum hden.le]

theorem lorentzB_nonpos_of_orthog {v w : Fin 4 → ℝ} (hv1 : lorentzB v v = 1)
    (hv3 : 0 < v 3) (hvw : lorentzB w v = 0) : lorentzB w w ≤ 0 := by
  unfold lorentzB at hv1 hvw ⊢
  have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = v 3 ^ 2 - 1 := by linarith
  have hlin : w 3 * v 3 = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by linarith
  have hcs : (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ^ 2 ≤
      (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    nlinarith [sq_nonneg (w 0 * v 1 - w 1 * v 0),
               sq_nonneg (w 0 * v 2 - w 2 * v 0),
               sq_nonneg (w 1 * v 2 - w 2 * v 1)]
  have h1 : (w 3 * v 3) ^ 2 ≤ (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (v 3 ^ 2) := by
    have hw0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
    rw [hlin]
    calc (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ^ 2
        ≤ (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := hcs
      _ = (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (v 3 ^ 2 - 1) := by rw [hvsq]
      _ ≤ (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * v 3 ^ 2 := by nlinarith
  have hv3sq : 0 < v 3 ^ 2 := sq_pos_of_pos hv3
  have h2 : w 3 ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by nlinarith
  nlinarith

private theorem lorentzB_comm (u v : Fin 4 → ℝ) : lorentzB u v = lorentzB v u := by
  unfold lorentzB; ring

private theorem lorentzB_sub_left (u v w : Fin 4 → ℝ) :
    lorentzB (fun i => u i - v i) w = lorentzB u w - lorentzB v w := by
  unfold lorentzB; ring

private theorem lorentzB_sub_right (u v w : Fin 4 → ℝ) :
    lorentzB u (fun i => v i - w i) = lorentzB u v - lorentzB u w := by
  unfold lorentzB; ring

private theorem lorentzB_smul_left (t : ℝ) (u v : Fin 4 → ℝ) :
    lorentzB (fun i => t * u i) v = t * lorentzB u v := by
  unfold lorentzB; ring

private theorem lorentzB_smul_right (t : ℝ) (u v : Fin 4 → ℝ) :
    lorentzB u (fun i => t * v i) = t * lorentzB u v := by
  unfold lorentzB; ring

theorem lorentzArg_triangle (p q r : H3) :
    lorentzArg p r ≤ lorentzArg p q * lorentzArg q r +
      Real.sqrt (lorentzArg p q ^ 2 - 1) * Real.sqrt (lorentzArg q r ^ 2 - 1) := by
  set u := toHyp p
  set v := toHyp q
  set w := toHyp r
  set a := lorentzArg p q
  set b := lorentzArg q r
  set c := lorentzArg p r
  have ha : 1 ≤ a := one_le_lorentzArg p q
  have hb : 1 ≤ b := one_le_lorentzArg q r
  have huv : lorentzB u v = a := lorentzB_toHyp p q
  have hvw : lorentzB v w = b := lorentzB_toHyp q r
  have hwu : lorentzB w u = c := by rw [lorentzB_comm]; exact lorentzB_toHyp p r
  have huw : lorentzB u w = c := lorentzB_toHyp p r
  have huu : lorentzB u u = 1 := lorentzB_toHyp_self p
  have hvv : lorentzB v v = 1 := lorentzB_toHyp_self q
  have hww : lorentzB w w = 1 := lorentzB_toHyp_self r
  have hv3 : 0 < v 3 := toHyp_three_pos q
  let u' : Fin 4 → ℝ := fun i => u i - a * v i
  let w' : Fin 4 → ℝ := fun i => w i - b * v i
  have hu'v : lorentzB u' v = 0 := by
    simp only [u', lorentzB_sub_left, lorentzB_smul_left, huv, hvv]; ring
  have hw'v : lorentzB w' v = 0 := by
    have hwv : lorentzB w v = b := by rw [lorentzB_comm]; exact hvw
    simp only [w', lorentzB_sub_left, lorentzB_smul_left, hwv, hvv]; ring
  have hu'u' : lorentzB u' u' = 1 - a ^ 2 := by
    have hvu : lorentzB v u = a := by rw [lorentzB_comm]; exact huv
    simp only [u', lorentzB_sub_left, lorentzB_sub_right, lorentzB_smul_left, lorentzB_smul_right,
      huu, huv, hvu, hvv]; ring
  have hw'w' : lorentzB w' w' = 1 - b ^ 2 := by
    have hwv : lorentzB w v = b := by rw [lorentzB_comm]; exact hvw
    simp only [w', lorentzB_sub_left, lorentzB_sub_right, lorentzB_smul_left, lorentzB_smul_right,
      hww, hvw, hwv, hvv]; ring
  have hu'w' : lorentzB u' w' = c - a * b := by
    have hvu : lorentzB v u = a := by rw [lorentzB_comm]; exact huv
    simp only [u', w', lorentzB_sub_left, lorentzB_sub_right, lorentzB_smul_left,
      lorentzB_smul_right, huw, huv, hvw, hvv]; ring
  have hquad : ∀ t : ℝ, 0 ≤ (a ^ 2 - 1) * t ^ 2 + 2 * (c - a * b) * t + (b ^ 2 - 1) := by
    intro t
    let z : Fin 4 → ℝ := fun i => t * u' i - w' i
    have hzv : lorentzB z v = 0 := by
      simp only [z, lorentzB_sub_left, lorentzB_smul_left, hu'v, hw'v]; ring
    have hzz : lorentzB z z ≤ 0 := lorentzB_nonpos_of_orthog hvv hv3 hzv
    have hw'u' : lorentzB w' u' = c - a * b := by rw [lorentzB_comm]; exact hu'w'
    have hexp : -lorentzB z z = (a ^ 2 - 1) * t ^ 2 + 2 * (c - a * b) * t + (b ^ 2 - 1) := by
      simp only [z, lorentzB_sub_left, lorentzB_sub_right, lorentzB_smul_left, lorentzB_smul_right,
        hu'u', hw'w', hu'w', hw'u']; ring
    linarith
  have ha2 : 0 ≤ a ^ 2 - 1 := by nlinarith
  have hb2 : 0 ≤ b ^ 2 - 1 := by nlinarith
  have hdisc : (c - a * b) ^ 2 ≤ (a ^ 2 - 1) * (b ^ 2 - 1) := by
    by_cases hA : a ^ 2 - 1 = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * (c - a * b) * t + (b ^ 2 - 1) := by
        intro t; have := hquad t; rw [hA, zero_mul, zero_add] at this; exact this
      have hzero : c - a * b = 0 := by
        by_contra hne
        have := hlin (-(b ^ 2) / (2 * (c - a * b)))
        have h2ne : 2 * (c - a * b) ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp at this
        nlinarith
      rw [hzero, hA]; norm_num
    · have hApos : 0 < a ^ 2 - 1 := lt_of_le_of_ne ha2 (Ne.symm hA)
      have := hquad (-(c - a * b) / (a ^ 2 - 1))
      have hmul := mul_nonneg hApos.le this
      have hid : (a ^ 2 - 1) * ((a ^ 2 - 1) * (-(c - a * b) / (a ^ 2 - 1)) ^ 2 +
          2 * (c - a * b) * (-(c - a * b) / (a ^ 2 - 1)) + (b ^ 2 - 1)) =
          (a ^ 2 - 1) * (b ^ 2 - 1) - (c - a * b) ^ 2 := by
        field_simp [hApos.ne']
        ring
      linarith
  have hprod : (Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1)) ^ 2 = (a ^ 2 - 1) * (b ^ 2 - 1) := by
    rw [mul_pow, Real.sq_sqrt ha2, Real.sq_sqrt hb2]
  have hnn : 0 ≤ Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) := by positivity
  have hle : c - a * b ≤ Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) := by
    nlinarith [hdisc, hprod, hnn]
  linarith

theorem arcosh_le_arcosh_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.arcosh a ≤ Real.arcosh b := by
  have hb : 1 ≤ b := ha.trans hab
  have hca := Real.cosh_arcosh ha
  have hcb := Real.cosh_arcosh hb
  have hnn_a := Real.arcosh_nonneg ha
  have hnn_b := Real.arcosh_nonneg hb
  by_contra hlt
  push Not at hlt
  have hcosh : Real.cosh (Real.arcosh b) < Real.cosh (Real.arcosh a) := by
    have := Real.cosh_strictMonoOn (Set.mem_Ici.mpr hnn_b) (Set.mem_Ici.mpr hnn_a) hlt
    exact this
  linarith

theorem hypDist_self (p : H3) : hypDist p p = 0 := by
  unfold hypDist lorentzArg
  simp only [sub_self, sq, mul_zero, add_zero, zero_div]
  rw [← Real.cosh_zero, Real.arcosh_cosh le_rfl]

theorem hypDist_comm (p q : H3) : hypDist p q = hypDist q p := by
  unfold hypDist lorentzArg
  congr 1
  have hp : p.z ≠ 0 := p.hz.ne'
  have hq : q.z ≠ 0 := q.hz.ne'
  field_simp
  ring

theorem hypDist_eq_zero {p q : H3} (h : hypDist p q = 0) : p = q := by
  unfold hypDist at h
  have h1 : lorentzArg p q = 1 := by
    have hge := one_le_lorentzArg p q
    have hcosh := congrArg Real.cosh h
    rw [Real.cosh_arcosh hge, Real.cosh_zero] at hcosh
    exact hcosh
  unfold lorentzArg at h1
  have hden : 0 < 2 * p.z * q.z := by have := p.hz; have := q.hz; positivity
  have hdiv : ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2) / (2 * p.z * q.z) = 0 := by
    linarith
  have hnum : (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hdiv).resolve_right hden.ne'
  have hx : p.x = q.x := by nlinarith [sq_nonneg (p.x - q.x), sq_nonneg (p.y - q.y), sq_nonneg (p.z - q.z)]
  have hy : p.y = q.y := by nlinarith [sq_nonneg (p.x - q.x), sq_nonneg (p.y - q.y), sq_nonneg (p.z - q.z)]
  have hz : p.z = q.z := by nlinarith [sq_nonneg (p.x - q.x), sq_nonneg (p.y - q.y), sq_nonneg (p.z - q.z)]
  exact H3.ext hx hy hz

theorem hypDist_triangle (p q r : H3) : hypDist p r ≤ hypDist p q + hypDist q r := by
  unfold hypDist
  have hpq : 1 ≤ lorentzArg p q := one_le_lorentzArg p q
  have hqr : 1 ≤ lorentzArg q r := one_le_lorentzArg q r
  have hpr : 1 ≤ lorentzArg p r := one_le_lorentzArg p r
  have hnn : 0 ≤ Real.arcosh (lorentzArg p q) + Real.arcosh (lorentzArg q r) :=
    add_nonneg (Real.arcosh_nonneg hpq) (Real.arcosh_nonneg hqr)
  have htri := lorentzArg_triangle p q r
  have hcosh_rhs : Real.cosh (Real.arcosh (lorentzArg p q) + Real.arcosh (lorentzArg q r)) =
      lorentzArg p q * lorentzArg q r +
        Real.sqrt (lorentzArg p q ^ 2 - 1) * Real.sqrt (lorentzArg q r ^ 2 - 1) := by
    rw [Real.cosh_add, Real.cosh_arcosh hpq, Real.cosh_arcosh hqr,
        Real.sinh_arcosh hpq, Real.sinh_arcosh hqr]
  rw [← Real.arcosh_cosh hnn]
  exact arcosh_le_arcosh_of_one_le hpr (by linarith)

/-- Exact hyperbolic metric space instance on the upper half-space model `ℍ³`. -/
noncomputable instance instMetricSpace : MetricSpace H3 where
  dist := hypDist
  dist_self := hypDist_self
  dist_comm := hypDist_comm
  dist_triangle := hypDist_triangle
  eq_of_dist_eq_zero := hypDist_eq_zero

theorem dist_eq (p q : H3) : dist p q = Real.arcosh (lorentzArg p q) := rfl

/-- Orthogonal totally geodesic hyperbolic plane `W₁ = {y = 0, z > 0} ⊂ ℍ³`. -/
def wall1 : Set H3 := {p | p.y = 0}

/-- Orthogonal totally geodesic hyperbolic plane `W₂ = {x = 0, z > 0} ⊂ ℍ³`. -/
def wall2 : Set H3 := {p | p.x = 0}

/-- Closed convex right-angled chamber `C = {x ≥ 0, y ≥ 0, z > 0} ⊂ ℍ³`. -/
def chamber : Set H3 := {p | 0 ≤ p.x ∧ 0 ≤ p.y}

/-- Boundary `∂C = (W₁ ∩ C) ∪ (W₂ ∩ C)` of the right-angled chamber `C ⊂ ℍ³`. -/
def chamberBoundary : Set H3 := (wall1 ∩ chamber) ∪ (wall2 ∩ chamber)

/-- Positivity of the vertical coordinate of `semicircle δ t` (used in the definition of
`H3.semicircle`). -/
theorem semicircle_hz (δ t : ℝ) : 0 < Real.sqrt (1 + δ ^ 2) / (2 * Real.cosh t) := by
  have h1 : 0 < Real.sqrt (1 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < 2 * Real.cosh t := by have := Real.cosh_pos t; positivity
  exact div_pos h1 h2

/-- The explicit complete Euclidean semicircle geodesic `α_δ(t) ∈ C` with ideal endpoints
`(1, 0, 0) ∈ ∂_∞ W₁` and `(0, δ, 0) ∈ ∂_∞ W₂`, parametrized at unit hyperbolic speed `t ∈ ℝ`
(Section 6.3, Theorem 1.4(c)). -/
noncomputable def semicircle (δ : ℝ) (t : ℝ) : H3 where
  x := 1 / (1 + Real.exp (2 * t))
  y := δ / (1 + Real.exp (-2 * t))
  z := Real.sqrt (1 + δ ^ 2) / (2 * Real.cosh t)
  hz := semicircle_hz δ t

end H3

/-! ## 2. `CAT(0)` spaces, `C_ODH`, radial bands, and trees of spaces (Section 2; Goel 2026) -/

/-- The metric segment `[x, y] = {p | d(x, p) + d(p, y) = d(x, y)}`. -/
def seg {X : Type*} [PseudoMetricSpace X] (x y : X) : Set X :=
  {p | dist x p + dist p y = dist x y}

/-- `q` divides the segment from `x` to `y` in the ratio `l : 1 - l`. -/
def IsFraction {X : Type*} [PseudoMetricSpace X] (l : ℝ) (x y q : X) : Prop :=
  dist x q = l * dist x y ∧ dist q y = (1 - l) * dist x y

/-- A `CAT(0)` metric space: uniquely geodesic, satisfying the Euclidean comparison inequality
(Stewart's formula) on every geodesic triangle. -/
structure IsCAT0 (X : Type*) [MetricSpace X] : Prop where
  geodesic : ∀ x y : X, ∃ c : ℝ → X, c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (c s) (c t) = |s - t|
  comparison : ∀ p q r x : X, x ∈ seg q r →
    dist q r * dist p x ^ 2 ≤
      dist x r * dist p q ^ 2 + dist q x * dist p r ^ 2 - dist q x * dist x r * dist q r

/-- Geodesic convexity of a subset of a metric space. -/
def GeodConvex {X : Type*} [PseudoMetricSpace X] (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, seg x y ⊆ A

/-- `q` is a nearest point of `P` to `x`. -/
def IsNearest {X : Type*} [PseudoMetricSpace X] (P : Set X) (x q : X) : Prop :=
  q ∈ P ∧ ∀ p ∈ P, dist x q ≤ dist x p

/-- A proper cocompact isometric action of a discrete group `Γ` on a nonempty metric space `X`. -/
structure IsGeometricAction (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] : Prop where
  nonempty : Nonempty X
  isometric : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y
  proper : ∀ K : Set X, IsCompact K → {g : Γ | ((fun x => g • x) '' K ∩ K).Nonempty}.Finite
  cocompact : ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : Γ, ∃ k ∈ K, x = g • k

/-- Slowly growing scale function `D(R) = (log log R)^{1/4}` (Section 2, Definition 2.1). -/
noncomputable def scaleD (R : ℝ) : ℝ := Real.log (Real.log R) ^ (1 / 4 : ℝ)

/-- Slowly decaying scale function `ε(R) = (log R)^{-2}` (Section 2). -/
noncomputable def scaleEps (R : ℝ) : ℝ := (Real.log R ^ 2)⁻¹

/-- Exponential covering threshold `M₀(R) = exp(R / (log R)²)` (Section 2). -/
noncomputable def scaleM0 (R : ℝ) : ℝ := Real.exp (R / Real.log R ^ 2)

/-- Compression `P_S T P_S` of a matrix operator `T` on `ℓ²(U)` onto a subset `S ⊆ U`. -/
noncomputable def compress {U : Type*} [Fintype U] [DecidableEq U] (S : Set U) (T : Matrix U U ℝ) :
    Matrix U U ℝ :=
  Matrix.diagonal (S.indicator 1) * T * Matrix.diagonal (S.indicator 1)

/-- Quantitative operator diameter-halving bound (Definition 2.1 / Goel 2026 Definition 2.2). -/
def ODHBound (X : Type*) [PseudoMetricSpace X] (β C₁ Ccard C₂ D₀ R₀ : ℝ) : Prop :=
  ∀ R : ℝ, R₀ ≤ R → ∀ Δ : ℝ, D₀ * scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] [PseudoMetricSpace U],
    (Fintype.card U : ℝ) ≤ Real.exp (Ccard * R ^ β) →
  ∀ ψ : U → X, LipschitzWith 1 ψ → Metric.diam (Set.range ψ) ≤ Δ →
  ∀ T : Matrix U U ℝ, (∀ y x, 0 ≤ T y x) → (∀ y x, R < dist y x → T y x = 0) →
  ∃ U' : Set U, U'.Nonempty ∧ Metric.diam (ψ '' U') ≤ Δ / 3 ∧
    Real.exp (-(C₂ * R / Real.log R ^ 2)) * ‖T‖ ≤ ‖compress U' T‖

/-- Uniform membership of a family of metric spaces in `C_ODH` (Definition 2.1). -/
def UniformODH {ι : Type*} (P : ι → Type*) [∀ i, PseudoMetricSpace (P i)] : Prop :=
  ∀ β C₁ Ccard : ℝ, 1 ≤ β → 1 ≤ C₁ → 1 ≤ Ccard →
    ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ ∀ i, ODHBound (P i) β C₁ Ccard C₂ D₀ R₀

/-- Membership of a metric space `X` in the operator diameter-halving class `C_ODH`
(Definition 2.1 / Goel 2026 Definition 2.2). -/
def MemODH (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ β C₁ Ccard : ℝ, 1 ≤ β → 1 ≤ C₁ → 1 ≤ Ccard →
    ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ ODHBound X β C₁ Ccard C₂ D₀ R₀

/-- A `CAT(0)` tree of spaces over a simplicial tree `T` with closed convex vertex spaces `Xv`
satisfying the geodesic separation condition (Section 2(2), Goel 2026 Theorem 4.4(1)). -/
structure IsTreeOfSpaces {X V : Type*} [MetricSpace X] (T : SimpleGraph V) (Xv : V → Set X) : Prop where
  proper : ProperSpace X
  cat0 : IsCAT0 X
  tree : T.IsTree
  closed : ∀ v, IsClosed (Xv v)
  convex : ∀ v, GeodConvex (Xv v)
  cover : ⋃ v, Xv v = Set.univ
  separates : ∀ u v w, T.dist u v + T.dist v w = T.dist u w →
    ∀ x ∈ Xv u, ∀ y ∈ Xv w, (seg x y ∩ Xv v).Nonempty

/-- **Cited input [Goel 2026, Theorem 4.4(1)]:** If a proper `CAT(0)` space `X` decomposes as an
unbounded-degree `CAT(0)` tree of spaces whose closed convex vertex spaces belong uniformly to
`C_ODH`, then `X ∈ C_ODH`. -/
def CAT0TreeOfSpacesClosure.{u} : Prop :=
  ∀ (X V : Type u) [MetricSpace X] (T : SimpleGraph V) (Xv : V → Set X),
    IsTreeOfSpaces T Xv → UniformODH (fun v => (Xv v : Type u)) → MemODH X

/-- The bad radial layer `B_m(Y; p)` at scale `R` and diameter `Δ` (Section 2(3), Goel 2026
Proposition 3.1(1)). -/
def badSet {X : Type*} [MetricSpace X] (R Δ : ℝ) (Y : Set X) (p : X) (m : ℕ) : Set X :=
  {x | x ∈ Y ∧ (m : ℝ) * R ≤ dist p x ∧ dist p x < ((m : ℝ) + 1) * R ∧
    ¬ ∃ F : Finset X, (F.card : ℝ) ≤ scaleM0 R ∧ ∀ y ∈ Y, dist x y ≤ 4 * R →
      ∀ q ∈ seg p y, dist p q = (m : ℝ) * R - 0.08 * Δ → ∃ z ∈ F, dist q z ≤ scaleEps R * R}

/-! ## 3. Separating wall-cut systems for N-fold chamber reduction (Theorem 1.4(a)) -/

/-- A single separating wall `W` in a `CAT(0)` space `X` with its two open convex complementary
half-spaces `pos`, `neg` whose closures are `pos ∪ W` and `neg ∪ W` (Section 6.1). -/
structure SeparatingWall (X : Type*) [MetricSpace X] where
  wall : Set X
  pos : Set X
  neg : Set X
  wall_closed : IsClosed wall
  wall_convex : GeodConvex wall
  wall_connected : IsConnected wall
  pos_open : IsOpen pos
  neg_open : IsOpen neg
  pos_convex : GeodConvex pos
  neg_convex : GeodConvex neg
  disj_pos_neg : Disjoint pos neg
  disj_wall_pos : Disjoint wall pos
  disj_wall_neg : Disjoint wall neg
  partition : wall ∪ pos ∪ neg = Set.univ
  closure_pos : closure pos = pos ∪ wall
  closure_neg : closure neg = neg ∪ wall
  closed_pos_convex : GeodConvex (pos ∪ wall)
  closed_neg_convex : GeodConvex (neg ∪ wall)

/-- An `N`-family system of separating walls in a proper `CAT(0)` space `X` with an isometric
action of `Γ`, modeling the `N` lifted wall families `W = ⨆_{j=1}^N W_j` of an Abresch--Schroeder
manifold (Theorem 1.4(a), Section 6.1). -/
structure WallCutSystem (X Γ : Type*) [MetricSpace X] [Group Γ] [MulAction Γ X] (N : ℕ) where
  proper : ProperSpace X
  cat0 : IsCAT0 X
  isometric : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y
  /-- Index set of walls in family `j`. -/
  idx : Fin N → Type*
  /-- Separating wall data for each wall in family `j`. -/
  walls : ∀ j : Fin N, idx j → SeparatingWall X
  /-- Walls in the same family `W_j` are pairwise disjoint. -/
  pairwise_disjoint : ∀ j : Fin N, ∀ a b : idx j, a ≠ b → Disjoint (walls j a).wall (walls j b).wall
  /-- Each family `W_j` is locally finite. -/
  locally_finite : ∀ j : Fin N, ∀ K : Set X, IsCompact K →
    {a : idx j | (K ∩ (walls j a).wall).Nonempty}.Finite
  /-- `Γ` preserves the union of walls in each family `W_j`. -/
  action_preserves : ∀ (g : Γ) (j : Fin N),
    (fun x => g • x) '' (⋃ a : idx j, (walls j a).wall) = ⋃ a : idx j, (walls j a).wall
  /-- For each cut depth `0 ≤ k ≤ N`, the closures of connected components of the complement
  of the first `k` wall families form finitely many `Γ`-orbits. -/
  finite_orbits : ∀ k : Fin (N + 1),
    ∃ (F : Finset (Set X)),
      ∀ U : Set X, (∃ x ∈ (⋃ (j : Fin N) (_ : j.1 < k.1), ⋃ a : idx j, (walls j a).wall)ᶜ,
        U = connectedComponentIn (⋃ (j : Fin N) (_ : j.1 < k.1), ⋃ a : idx j, (walls j a).wall)ᶜ x) →
        ∃ C ∈ F, ∃ g : Γ, closure U = (fun x => g • x) '' C

/-- The complement of the first `k` wall families in a `WallCutSystem`. -/
def WallCutSystem.cutComplement {X Γ : Type*} [MetricSpace X] [Group Γ] [MulAction Γ X] {N : ℕ}
    (S : WallCutSystem X Γ N) (k : ℕ) : Set X :=
  (⋃ (j : Fin N) (_ : j.1 < k), ⋃ a : S.idx j, (S.walls j a).wall)ᶜ

/-- The collection `Y^{(k)}` of closures of connected components of `X \ ⋃_{r < k} ⋃ W_r`
(Section 6.1). At `k = N` these are the closed convex chambers `C`. -/
def WallCutSystem.stageChambers {X Γ : Type*} [MetricSpace X] [Group Γ] [MulAction Γ X] {N : ℕ}
    (S : WallCutSystem X Γ N) (k : ℕ) : Set (Set X) :=
  {Y | ∃ x ∈ S.cutComplement k, Y = closure (connectedComponentIn (S.cutComplement k) x)}

/-! ## 4. Dim-6 naive overlap trap and hierarchical multiplicity-1 (Theorem 1.4(b), Prop. 6.4) -/

/-- Closed `r`-neighborhood `N_r^U(Z) = {u ∈ U | ∃ z ∈ Z, dist u z ≤ r}` in a pseudometric space. -/
def closedNbhd {U : Type*} [PseudoMetricSpace U] (r : ℝ) (Z : Set U) : Set U :=
  {u | ∃ z ∈ Z, dist u z ≤ r}

/-- Codimension-1 wall-aligned bad points `S_W ⊆ B_m(Y; p)` at threshold `ε₁` (Section 6.2). -/
def wallAlignedSet {X : Type*} [MetricSpace X] (R Δ ε₁ : ℝ) (Y : Set X) (p : X) (m : ℕ)
    (projA projB : X → X) (W : Set X) (zW : X → ℝ) : Set X :=
  {x | x ∈ badSet R Δ Y p m ∧
    Metric.infDist (projA x) W ≤ 5 * R ∧
    Metric.infDist (projB x) W ≤ 5 * R ∧
    |zW (projB x) - zW (projA x)| ≥ (1 - ε₁ / 2) * (0.03 * Δ)}

/-- Naive codimension-2 stratum set `S_{W_I}^{naive} ⊆ B_m(Y; p)` without single-wall exclusion
(Section 6.2, Theorem 1.4(b)). -/
def naiveStratumSet {X : Type*} [MetricSpace X] (R Δ ε₂ : ℝ) (Y : Set X) (p : X) (m : ℕ)
    (projA projB : X → X) (WI : Set X) (zI : X → EuclideanSpace ℝ (Fin 2)) : Set X :=
  {x | x ∈ badSet R Δ Y p m ∧
    Metric.infDist (projA x) WI ≤ 5 * R ∧
    Metric.infDist (projB x) WI ≤ 5 * R ∧
    ‖zI (projB x) - zI (projA x)‖ ≥ (1 - ε₂ / 2) * (0.03 * Δ)}

/-- Hierarchically excluded codimension-2 stratum set `S_{W_I} = S_{W_I}^{naive} \ ⋃_W S_W`
(Section 6.2, Proposition 6.4). -/
def hierStratumSet {X : Type*} [MetricSpace X] {ι₁ : Type*} (R Δ ε₁ ε₂ : ℝ) (Y : Set X)
    (p : X) (m : ℕ) (projA projB : X → X) (W : ι₁ → Set X) (zW : ι₁ → X → ℝ)
    (WI : Set X) (zI : X → EuclideanSpace ℝ (Fin 2)) : Set X :=
  naiveStratumSet R Δ ε₂ Y p m projA projB WI zI \
    ⋃ i : ι₁, wallAlignedSet R Δ ε₁ Y p m projA projB (W i) (zW i)

/-- The `ℓ²` metric product `W₁₃ = Q × (ℝ × ℝ)` modeling `W_{13} = Q_{13}² × ℝ_{W₁} × ℝ_{W₃}`
(Section 6.2, Theorem 1.4(b)). -/
abbrev ProdW13 (Q : Type*) := WithLp 2 (Q × WithLp 2 (ℝ × ℝ))

/-- Constructor for points `(q, z₁, z₃) ∈ Q × ℝ × ℝ` in `ProdW13 Q`. -/
def mkW13 {Q : Type*} (q : Q) (z₁ z₃ : ℝ) : ProdW13 Q :=
  WithLp.toLp 2 (q, WithLp.toLp 2 (z₁, z₃))

/-! ## 5. Arithmetic quadratic form and rotations in `O⁺(q; ℤ[√2])` (Theorem 1.2) -/

/-- The diagonal quadratic form `q(x) = x₀² + x₁² + x₂² + x₃² + x₄² - √2 · x₅²` on `ℝ⁶`
(Theorem 1.2, Section 5). -/
noncomputable def quadForm51 (x : Fin 6 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 - Real.sqrt 2 * x 5 ^ 2

/-- The Galois conjugate quadratic form `q'(x) = x₀² + x₁² + x₂² + x₃² + x₄² + √2 · x₅²` on `ℝ⁶`. -/
noncomputable def galoisConjForm51 (x : Fin 6 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + Real.sqrt 2 * x 5 ^ 2

/-- Embedding of `ℤ[√2]` (`Zsqrtd 2`) into `ℝ`. -/
noncomputable def zsqrt2ToReal (a : Zsqrtd 2) : ℝ := (a.re : ℝ) + (a.im : ℝ) * Real.sqrt 2

/-- The Galois conjugate embedding `a + b√2 ↦ a - b√2` of `ℤ[√2]` into `ℝ`. -/
noncomputable def zsqrt2ConjToReal (a : Zsqrtd 2) : ℝ := (a.re : ℝ) - (a.im : ℝ) * Real.sqrt 2

/-- The upper hyperboloid sheet `H⁵ = {x ∈ ℝ⁶ : q(x) = -1, x₅ > 0}` (Theorem 1.2, Section 5). -/
def H5Sheet : Set (Fin 6 → ℝ) :=
  {x | quadForm51 x = -1 ∧ 0 < x 5}

/-- Orthochronous integral orthogonal group `O⁺(q; ℤ[√2])`: `6 × 6` matrices over `ℤ[√2]`
whose real images preserve `quadForm51` and the upper sheet `H5Sheet`. -/
def IsInOPlusZSqrt2 (M : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) : Prop :=
  let MR : Matrix (Fin 6) (Fin 6) ℝ := M.map zsqrt2ToReal
  (∀ x : Fin 6 → ℝ, quadForm51 (MR.mulVec x) = quadForm51 x) ∧
  (∀ x ∈ H5Sheet, MR.mulVec x ∈ H5Sheet)

/-- Commuting order-2 rotation `γ₁ = diag(-1, -1, 1, 1, 1, 1) ∈ O⁺(q; ℤ[√2])` (Section 5). -/
def rotGamma1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2) :=
  Matrix.diagonal ![-1, -1, 1, 1, 1, 1]

/-- Commuting order-4 rotation `γ₂ = diag(I₂, [[0, -1], [1, 0]], I₂) ∈ O⁺(q; ℤ[√2])` (Section 5). -/
def rotGamma2 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2) :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 3 then -1
    else if i = 3 ∧ j = 2 then 1
    else if i = 4 ∧ j = 4 then 1
    else if i = 5 ∧ j = 5 then 1
    else 0

/-- Fixed codimension-2 hyperbolic 3-plane `H³₁ = {x₀ = x₁ = 0} ∩ H⁵`. -/
def fixedH3_1 : Set (Fin 6 → ℝ) := {x | x ∈ H5Sheet ∧ x 0 = 0 ∧ x 1 = 0}

/-- Fixed codimension-2 hyperbolic 3-plane `H³₂ = {x₂ = x₃ = 0} ∩ H⁵`. -/
def fixedH3_2 : Set (Fin 6 → ℝ) := {x | x ∈ H5Sheet ∧ x 2 = 0 ∧ x 3 = 0}

/-- The intersection geodesic `{x₀ = x₁ = x₂ = x₃ = 0} ∩ H⁵` passing through
`(0, 0, 0, 0, 0, 2^{-1/4})`. -/
def axisGeod : Set (Fin 6 → ℝ) := {x | x ∈ H5Sheet ∧ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0}

/-- Explicit basepoint `(0, 0, 0, 0, 0, 2^{-1/4}) ∈ H³₁ ∩ H³₂`. -/
noncomputable def basePointH5 : Fin 6 → ℝ :=
  ![0, 0, 0, 0, 0, (2 : ℝ) ^ (-(1 / 4 : ℝ))]

/-- The principal congruence kernel modulo `k! · ℤ[√2]` on `6 × 6` matrices over `ℤ[√2]`
(Section 5, Theorem 1.2). -/
def congruenceKernel (k : ℕ) : Set (Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) :=
  {M | ∀ i j, ((Nat.factorial k : ℤ) ∣ (M i j - (1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) i j).re) ∧
              ((Nat.factorial k : ℤ) ∣ (M i j - (1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) i j).im)}

end Rank2WallBC
