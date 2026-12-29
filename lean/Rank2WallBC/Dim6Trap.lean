-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs

/-!
# Theorem 1.4(b), Part 1: Explicit Exponential Naive Overlap Trap in Dimension 6

Proves Part 1 of Theorem 1.4(b) (Section 6.2):
In the product metric space `W₁₃ = Q × ℝ × ℝ` (equipped with the `ℓ²` product metric
`WithLp 2 (Q × WithLp 2 (ℝ × ℝ))`), given a geodesic metric space `Q` with a basepoint `q₀`,
an isometric action of `Γ₁₃` with exponential orbit growth `≥ c₀ exp(h₀ R)` and uniform
exponential orbit packing `≤ exp(C_Q (r + 1))`, and a geodesic `c₂ ⊆ Q` whose stabilizer
intersects each `R`-ball coset in at most `2R / L₂ + 1` elements:
1. At least `M(R) ≥ c₁ exp(c R)` (`c = h₀ / 2`) distinct translates `g_k • c₂` meet the closed
   ball `closedBall q₀ R`.
2. For all sufficiently large `R`, there is an explicit finite admissible subset
   `Y = {p, x, y₁, …, y_{K₀}} ⊆ W₁₃` (`|Y| ≤ exp(R²)`, `diam Y ≤ Δ = 2 L`, `m = ⌈D(R)⌉`,
   `L = m R`) such that:
   - `x = (q₀, (L, 0))` lies in the bad radial layer `badSet R Δ Y p m`, and
   - `x` belongs simultaneously to `naiveStratumSet` (and its `2R`-neighborhood) for all
     `M(R) ≥ c₁ exp(c R)` distinct codimension-2 strata `W₁₂^{(k)}` containing
     `(g_k • c₂) × ℝ × ℝ`.
-/

@[expose] public section

open Filter Topology

namespace Rank2WallBC.Dim6Trap

private theorem dist_prod_sq_l2 {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    (x y : WithLp 2 (X₁ × X₂)) : dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num) x y]
  have h0 : 0 ≤ dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

theorem dist_mkW13_sq {Q : Type*} [MetricSpace Q] (q₁ q₂ : Q) (a₁ a₂ b₁ b₂ : ℝ) :
    dist (mkW13 q₁ a₁ b₁) (mkW13 q₂ a₂ b₂) ^ 2 =
      dist q₁ q₂ ^ 2 + (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  have h1 := dist_prod_sq_l2 (mkW13 q₁ a₁ b₁) (mkW13 q₂ a₂ b₂)
  have h2 := dist_prod_sq_l2 (WithLp.toLp 2 (a₁, b₁)) (WithLp.toLp 2 (a₂, b₂))
  change dist (mkW13 q₁ a₁ b₁) (mkW13 q₂ a₂ b₂) ^ 2 =
    dist q₁ q₂ ^ 2 + dist (WithLp.toLp 2 (a₁, b₁)) (WithLp.toLp 2 (a₂, b₂)) ^ 2 at h1
  change dist (WithLp.toLp 2 (a₁, b₁)) (WithLp.toLp 2 (a₂, b₂)) ^ 2 =
    dist a₁ a₂ ^ 2 + dist b₁ b₂ ^ 2 at h2
  rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at h2
  linarith

theorem dist_mkW13_ge_fst {Q : Type*} [MetricSpace Q] (q₁ q₂ : Q) (a₁ a₂ b₁ b₂ : ℝ) :
    dist q₁ q₂ ≤ dist (mkW13 q₁ a₁ b₁) (mkW13 q₂ a₂ b₂) := by
  have hsq := dist_mkW13_sq q₁ q₂ a₁ a₂ b₁ b₂
  have hle : dist q₁ q₂ ^ 2 ≤ dist (mkW13 q₁ a₁ b₁) (mkW13 q₂ a₂ b₂) ^ 2 := by
    nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂)]
  nlinarith [dist_nonneg (x := q₁) (y := q₂),
             dist_nonneg (x := mkW13 q₁ a₁ b₁) (y := mkW13 q₂ a₂ b₂)]

/-! ### 1. Exponential coset count `M(R) ≥ c₁ exp(c R)` -/

/-- Pure real-analysis bound: for `c₀, h₀, L₂ > 0`, setting `c := h₀ / 2`, there exists `c₁ > 0`
such that `c₀ * exp(h₀ * R) / (2 * R / L₂ + 1) ≥ c₁ * exp(c * R)` for all `R ≥ 1`. -/
theorem exp_coset_lower_bound {c₀ h₀ L₂ : ℝ} (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) (hL₂ : 0 < L₂) :
    ∃ c₁ > 0, ∀ R : ℝ, 1 ≤ R →
      c₁ * Real.exp (h₀ / 2 * R) ≤ c₀ * Real.exp (h₀ * R) / (2 * R / L₂ + 1) := by
  -- Use exp(u) ≥ 1 + u for u = (h₀ / 2) * R > 0:
  -- 2 * R / L₂ + 1 ≤ (4 / (L₂ * h₀) + 1) * (1 + (h₀ / 2) * R) ≤ (4 / (L₂ * h₀) + 1) * exp(h₀/2 * R)
  set K := 4 / (L₂ * h₀) + 1
  have hK : 0 < K := by positivity
  refine ⟨c₀ / K, by positivity, fun R hR => ?_⟩
  have hden_pos : 0 < 2 * R / L₂ + 1 := by positivity
  have hexp_ge : 1 + h₀ / 2 * R ≤ Real.exp (h₀ / 2 * R) := by
    linarith [Real.add_one_le_exp (h₀ / 2 * R)]
  have hden_le : 2 * R / L₂ + 1 ≤ K * Real.exp (h₀ / 2 * R) := by
    have h1 : 2 * R / L₂ = (4 / (L₂ * h₀)) * (h₀ / 2 * R) := by
      field_simp [hL₂.ne', hh₀.ne']; ring
    have h2 : 2 * R / L₂ + 1 ≤ K * (1 + h₀ / 2 * R) := by
      rw [h1]
      have hpos1 : 0 ≤ 4 / (L₂ * h₀) := by positivity
      have hpos2 : 0 ≤ h₀ / 2 * R := by positivity
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left hexp_ge hK.le)
  have hexp_split : Real.exp (h₀ * R) = Real.exp (h₀ / 2 * R) * Real.exp (h₀ / 2 * R) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [le_div_iff₀ hden_pos, hexp_split]
  have hmul : (c₀ / K) * Real.exp (h₀ / 2 * R) * (2 * R / L₂ + 1) ≤
      (c₀ / K) * Real.exp (h₀ / 2 * R) * (K * Real.exp (h₀ / 2 * R)) :=
    mul_le_mul_of_nonneg_left hden_le (by positivity)
  have hsimp : (c₀ / K) * Real.exp (h₀ / 2 * R) * (K * Real.exp (h₀ / 2 * R)) =
      c₀ * (Real.exp (h₀ / 2 * R) * Real.exp (h₀ / 2 * R)) := by
    field_simp [hK.ne']
  linarith

/-- Finite pigeonhole coset lower bound: if a finite set `S` of elements is covered by cosets
each intersecting `S` in at most `B > 0` elements, then at least `|S| / B` distinct cosets
meet `S`. -/
theorem distinct_cosets_card_ge {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) {B : ℝ} (hB : 0 < B)
    (hfib : ∀ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) ≤ B) :
    (S.card : ℝ) / B ≤ ((S.image f).card : ℝ) := by
  rw [div_le_iff₀ hB]
  have hsum : (S.card : ℝ) = ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_image f S)
  rw [hsum]
  calc ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ)
      ≤ ∑ _b ∈ S.image f, B := Finset.sum_le_sum hfib
    _ = ((S.image f).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 2. Exact product-metric geometry of the explicit finite set `Y = {p, x, y₁, …, y_{K₀}}` -/

/-- Exact algebra for the radial points `w_i` and `y_i` in `W₁₃ = Q × ℝ × ℝ` (items (i)-(ii)
of Section 6.2 Part 1):
- `d(p, y_i) = L`
- `w_i ∈ seg p y_i` and `d(p, w_i) = u_m`
- `d(x, y_i) ≤ (L / u_m) * √(R² + R⁴ / u_m²) < 2 R` once `u_m = 0.84 L` and `R / u_m ≤ 1/2`. -/
theorem explicit_point_geometry {Q : Type*} [MetricSpace Q]
    {q₀ q_i : Q} {σ : ℝ → Q} {L u_m R : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hu : u_m = 0.84 * L) (hRu : R ≤ u_m / 2)
    (hd_pos : 0 < dist q₀ q_i) (hd_le : dist q₀ q_i ≤ R)
    (hσ0 : σ 0 = q₀) (hσd : σ (dist q₀ q_i) = q_i)
    (hσ_ray : ∀ s ≥ 0, ∀ t ≥ 0, dist (σ s) (σ t) = |s - t|) :
    let d := dist q₀ q_i
    let p : ProdW13 Q := mkW13 q₀ 0 0
    let x : ProdW13 Q := mkW13 q₀ L 0
    let w : ProdW13 Q := mkW13 q_i (Real.sqrt (u_m ^ 2 - d ^ 2)) 0
    let y : ProdW13 Q := mkW13 (σ (L / u_m * d)) (L / u_m * Real.sqrt (u_m ^ 2 - d ^ 2)) 0
    dist p y = L ∧
    w ∈ seg p y ∧
    dist p w = u_m ∧
    dist x y < 2 * R := by
  intro d p x w y
  have hu_pos : 0 < u_m := by linarith
  have hd_lt_u : d < u_m := by linarith
  have hsub_nn : 0 ≤ u_m ^ 2 - d ^ 2 := by nlinarith
  have hsqrt_sq : Real.sqrt (u_m ^ 2 - d ^ 2) ^ 2 = u_m ^ 2 - d ^ 2 := Real.sq_sqrt hsub_nn
  have hratio_ge1 : 1 ≤ L / u_m := by
    rw [le_div_iff₀ hu_pos]; linarith
  have hd_y : dist q₀ (σ (L / u_m * d)) = L / u_m * d := by
    have h1 := hσ_ray 0 le_rfl (L / u_m * d) (by positivity)
    rw [hσ0, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1
    exact h1
  have hd_wy : dist q_i (σ (L / u_m * d)) = (L / u_m - 1) * d := by
    have h1 := hσ_ray d hd_pos.le (L / u_m * d) (by positivity)
    rw [hσd] at h1
    have hle : d ≤ L / u_m * d := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1
    linarith
  have hdpw : dist p w = u_m := by
    have hsq : dist p w ^ 2 = u_m ^ 2 := by
      rw [dist_mkW13_sq]
      simp only [zero_sub, neg_sq, sub_self, zero_pow two_ne_zero, add_zero]
      rw [hsqrt_sq]
      change d ^ 2 + (u_m ^ 2 - d ^ 2) = u_m ^ 2
      ring
    nlinarith [dist_nonneg (x := p) (y := w)]
  have hdpy : dist p y = L := by
    have hsq : dist p y ^ 2 = L ^ 2 := by
      rw [dist_mkW13_sq, hd_y]
      have h1 : (0 - L / u_m * Real.sqrt (u_m ^ 2 - d ^ 2)) ^ 2 =
          (L / u_m) ^ 2 * (u_m ^ 2 - d ^ 2) := by
        calc (0 - L / u_m * Real.sqrt (u_m ^ 2 - d ^ 2)) ^ 2
            = (L / u_m) ^ 2 * Real.sqrt (u_m ^ 2 - d ^ 2) ^ 2 := by ring
          _ = (L / u_m) ^ 2 * (u_m ^ 2 - d ^ 2) := by rw [hsqrt_sq]
      rw [h1, sub_self, zero_pow two_ne_zero, add_zero]
      field_simp [hu_pos.ne']
      ring
    nlinarith [dist_nonneg (x := p) (y := y)]
  have hdwy : dist w y = L - u_m := by
    have hsq : dist w y ^ 2 = (L - u_m) ^ 2 := by
      rw [dist_mkW13_sq, hd_wy, sub_self, zero_pow two_ne_zero, add_zero]
      have h1 : (Real.sqrt (u_m ^ 2 - d ^ 2) - L / u_m * Real.sqrt (u_m ^ 2 - d ^ 2)) ^ 2 =
          (L / u_m - 1) ^ 2 * (u_m ^ 2 - d ^ 2) := by
        calc (Real.sqrt (u_m ^ 2 - d ^ 2) - L / u_m * Real.sqrt (u_m ^ 2 - d ^ 2)) ^ 2
            = (L / u_m - 1) ^ 2 * Real.sqrt (u_m ^ 2 - d ^ 2) ^ 2 := by ring
          _ = (L / u_m - 1) ^ 2 * (u_m ^ 2 - d ^ 2) := by rw [hsqrt_sq]
      rw [h1]
      field_simp [hu_pos.ne']
      ring
    have hLu : 0 ≤ L - u_m := by linarith
    nlinarith [dist_nonneg (x := w) (y := y)]
  have hwseg : w ∈ seg p y := by
    change dist p w + dist w y = dist p y
    rw [hdpw, hdwy, hdpy]; ring
  have hdxy : dist x y < 2 * R := by
    have hsq : dist x y ^ 2 < (2 * R) ^ 2 := by
      rw [dist_mkW13_sq, hd_y, sub_self, zero_pow two_ne_zero, add_zero]
      -- 1 - sqrt(1 - s) ≤ s for s = d^2 / u_m^2 ∈ [0, 1]
      have hs : 0 ≤ 1 - Real.sqrt (u_m ^ 2 - d ^ 2) / u_m ∧
          1 - Real.sqrt (u_m ^ 2 - d ^ 2) / u_m ≤ d ^ 2 / u_m ^ 2 := by
        have hle_u : Real.sqrt (u_m ^ 2 - d ^ 2) ≤ u_m := by
          rw [Real.sqrt_le_left hu_pos.le]; nlinarith
        constructor
        · rw [sub_nonneg, div_le_one hu_pos]; exact hle_u
        · -- (1 - r/u) * (1 + r/u) = d^2/u^2 and 1 + r/u ≥ 1
          have hprod : (1 - Real.sqrt (u_m ^ 2 - d ^ 2) / u_m) *
              (1 + Real.sqrt (u_m ^ 2 - d ^ 2) / u_m) = d ^ 2 / u_m ^ 2 := by
            field_simp [hu_pos.ne']
            nlinarith [hsqrt_sq]
          have hge1 : 1 ≤ 1 + Real.sqrt (u_m ^ 2 - d ^ 2) / u_m :=
            le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) hu_pos.le)
          have hnn : 0 ≤ 1 - Real.sqrt (u_m ^ 2 - d ^ 2) / u_m := by
            rw [sub_nonneg, div_le_one hu_pos]; exact hle_u
          nlinarith
      have hterm2 : (L - L / u_m * Real.sqrt (u_m ^ 2 - d ^ 2)) ^ 2 ≤
          (L / u_m) ^ 2 * (R ^ 4 / u_m ^ 2) := by
        have heq : L - L / u_m * Real.sqrt (u_m ^ 2 - d ^ 2) =
            L * (1 - Real.sqrt (u_m ^ 2 - d ^ 2) / u_m) := by ring
        rw [heq]
        have h1 : L * (1 - Real.sqrt (u_m ^ 2 - d ^ 2) / u_m) ≤ L * (d ^ 2 / u_m ^ 2) :=
          mul_le_mul_of_nonneg_left hs.2 hL.le
        have h2 : L * (d ^ 2 / u_m ^ 2) ≤ L * (R ^ 2 / u_m ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hL.le
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
        have hnn : 0 ≤ L * (1 - Real.sqrt (u_m ^ 2 - d ^ 2) / u_m) :=
          mul_nonneg hL.le hs.1
        have hsq' : (L * (1 - Real.sqrt (u_m ^ 2 - d ^ 2) / u_m)) ^ 2 ≤
            (L * (R ^ 2 / u_m ^ 2)) ^ 2 := by nlinarith
        have hsimp : (L * (R ^ 2 / u_m ^ 2)) ^ 2 = (L / u_m) ^ 2 * (R ^ 4 / u_m ^ 2) := by
          field_simp [hu_pos.ne']
        linarith
      have hterm1 : (L / u_m * d) ^ 2 ≤ (L / u_m) ^ 2 * R ^ 2 := by
        have : (L / u_m * d) ^ 2 = (L / u_m) ^ 2 * d ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have hRu2 : R ^ 2 / u_m ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      have hLu_eq : L / u_m = 1 / 0.84 := by rw [hu]; field_simp [hL.ne']
      have hsum : (L / u_m * d) ^ 2 + (L - L / u_m * Real.sqrt (u_m ^ 2 - d ^ 2)) ^ 2 ≤
          (1 / 0.84) ^ 2 * (5 / 4) * R ^ 2 := by
        have hsub' : (L / u_m) ^ 2 * (R ^ 4 / u_m ^ 2) ≤ (L / u_m) ^ 2 * (1 / 4 * R ^ 2) := by
          have : R ^ 4 / u_m ^ 2 = (R ^ 2 / u_m ^ 2) * R ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hRu2 (sq_nonneg R)) (by positivity)
        rw [← hLu_eq]
        nlinarith [hterm1, hterm2, hsub']
      -- (1 / 0.84)^2 * (5 / 4) = 1.7715... < 4
      have hconst : (1 / 0.84 : ℝ) ^ 2 * (5 / 4) < 4 := by norm_num
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
      nlinarith
    nlinarith [dist_nonneg (x := x) (y := y)]
  exact ⟨hdpy, hwseg, hdpw, hdxy⟩

/-- Covering impossibility (item (iii) of Section 6.2 Part 1):
if `K₀ > scaleM0 R` points `w_1, …, w_{K₀}` are pairwise `> 2 ε(R) R`-separated, then no
`Finset` of cardinality `≤ scaleM0 R` can cover them by closed balls of radius `ε(R) R`. -/
theorem not_covered_of_separated {X : Type*} [MetricSpace X] {K₀ : ℕ} {r M : ℝ}
    (hK : M < (K₀ : ℝ)) (w : Fin K₀ → X)
    (hsep : ∀ i j : Fin K₀, i ≠ j → 2 * r < dist (w i) (w j)) :
    ¬ ∃ F : Finset X, (F.card : ℝ) ≤ M ∧ ∀ i : Fin K₀, ∃ z ∈ F, dist (w i) z ≤ r := by
  rintro ⟨F, hFcard, hcov⟩
  choose f hfF hfd using hcov
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hlt := hsep i j hne
    have htri : dist (w i) (w j) ≤ dist (w i) (f i) + dist (f i) (w j) := dist_triangle _ _ _
    have hdi := hfd i
    have hdj := hfd j
    rw [hij, dist_comm (f j) (w j)] at htri
    rw [hij] at hdi
    linarith
  have hle : K₀ ≤ F.card := by
    have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin K₀))) f
      (fun i _ => hfF i) (fun i _ j _ h => hinj h)
    simpa using h1
  have hleR : (K₀ : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hle
  linarith

set_option maxHeartbeats 600000 in
/-- **Main Theorem 1.4(b), Part 1 (`thm_1_4_b_naive_overlap_trap`):**
Given a geodesic metric space `Q` with basepoint `q₀`, an isometric group action `Γ₁₃ ↷ Q`
and a geodesic `c₂ ⊆ Q` with:
- exponential orbit growth `≥ c₀ exp(h₀ R)` in `closedBall q₀ R`,
- uniform exponential orbit packing `≤ exp(C_Q (r + 1))`, and
- stabilizer coset bound `≤ 2 R / L₂ + 1` in `closedBall q₀ R`,
then in the product `W₁₃ = Q × ℝ × ℝ`:
1. There exist `c₁, c > 0` (`c = h₀ / 2`) and `R₀ ≥ 16` such that for all `R ≥ R₀`, there exist
   at least `M ≥ c₁ exp(c R)` distinct translates `g_k • c₂` within distance `R` of `q₀`,
2. An explicit finite subset `Y ⊆ W₁₃` with `|Y| ≤ exp(R²)`, `diam Y ≤ Δ = 2 L` (`m = ⌈D(R)⌉`,
   `L = m R`), basepoint `p = (q₀, 0, 0) ∈ Y`, and bad radial point `x = (q₀, L, 0) ∈ badSet R Δ Y p m`,
3. Such that for every `ε₂ ∈ (0, 1]` and every codimension-2 stratum `W₁₂^{(k)}` containing
   `(g_k • c₂) × ℝ × ℝ` with compatible projection `z_k(q₀, t, 0) = (t, z₀)` (as in the metric
   product `W₁ = Q_{W₁}⁴ × ℝ_{W₁}`), the bad point `x` lies simultaneously in
   `naiveStratumSet R Δ ε₂ Y p m projA projB W₁₂^{(k)} z_k` (hence in all `M ≥ c₁ exp(c R)`
   `2R`-neighborhoods `closedNbhd (2 * R)` simultaneously). -/
theorem thm_1_4_b_naive_overlap_trap
    {Q : Type*} [MetricSpace Q] (q₀ : Q)
    (hray : ∀ q : Q, q ≠ q₀ → ∃ σ : ℝ → Q, σ 0 = q₀ ∧ σ (dist q₀ q) = q ∧
      ∀ s ≥ 0, ∀ t ≥ 0, dist (σ s) (σ t) = |s - t|)
    {Γ : Type*} [Group Γ] [MulAction Γ Q]
    (hfree : ∀ g : Γ, g • q₀ = q₀ → g = 1)
    (c₂ : Set Q) (hq₀_c₂ : q₀ ∈ c₂)
    {c₀ h₀ C_Q L₂ : ℝ} (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) (hCQ : 1 ≤ C_Q) (hL₂ : 0 < L₂)
    (hgrowth : ∀ R : ℝ, 1 ≤ R →
      ∃ S : Finset Γ, (∀ g ∈ S, dist q₀ (g • q₀) ≤ R) ∧ c₀ * Real.exp (h₀ * R) ≤ (S.card : ℝ))
    (hpack : ∀ (x : Q) (r : ℝ), 0 ≤ r → ∀ F : Finset Q,
      (∀ q ∈ F, (∃ g : Γ, g • q₀ = q) ∧ dist x q ≤ r) →
      (F.card : ℝ) ≤ Real.exp (C_Q * (r + 1)))
    (hstab_bound : ∀ (R : ℝ), 1 ≤ R → ∀ (S : Finset Γ), (∀ g ∈ S, dist q₀ (g • q₀) ≤ R) →
      ∀ (T : Set Q), (∃ g ∈ S, (fun q => g • q) '' c₂ = T) →
      ((S.filter fun g => (fun q => g • q) '' c₂ = T).card : ℝ) ≤ 2 * R / L₂ + 1) :
    ∃ c₁ > 0, ∃ c > 0, ∃ R₀ : ℝ, 16 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      let m : ℕ := Nat.ceil (scaleD R)
      let L : ℝ := (m : ℝ) * R
      let Δ : ℝ := 2 * L
      let p : ProdW13 Q := mkW13 q₀ 0 0
      let x : ProdW13 Q := mkW13 q₀ L 0
      -- (1) Exponentially many distinct translates g_k • c₂ within distance R of q₀
      (∃ Fs : Finset (Set Q),
        c₁ * Real.exp (c * R) ≤ (Fs.card : ℝ) ∧
        ∀ T ∈ Fs, (∃ g : Γ, T = (fun q => g • q) '' c₂) ∧ Metric.infDist q₀ T ≤ R) ∧
      -- (2) Explicit admissible finite set Y with x ∈ badSet R Δ Y p m
      (∃ Y : Finset (ProdW13 Q),
        p ∈ Y ∧ x ∈ Y ∧
        (Y.card : ℝ) ≤ Real.exp (R ^ 2) ∧
        Metric.diam (Y : Set (ProdW13 Q)) ≤ Δ ∧
        x ∈ badSet R Δ (Y : Set (ProdW13 Q)) p m ∧
        -- (3) x belongs simultaneously to every naive stratum set containing T × ℝ × ℝ
        ∀ (ε₂ : ℝ), 0 < ε₂ → ∀ (T : Set Q), T.Nonempty → Metric.infDist q₀ T ≤ R →
          ∀ (W_str : Set (ProdW13 Q)),
            (∀ q ∈ T, ∀ t₁ t₃ : ℝ, mkW13 q t₁ t₃ ∈ W_str) →
            ∀ (projA projB : ProdW13 Q → ProdW13 Q),
              projA x = mkW13 q₀ (0.92 * L) 0 →
              projB x = mkW13 q₀ (0.98 * L) 0 →
              ∀ (zI : ProdW13 Q → EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ),
                zI (projA x) = !₂[0.92 * L, z₀] →
                zI (projB x) = !₂[0.98 * L, z₀] →
                x ∈ naiveStratumSet R Δ ε₂ (Y : Set (ProdW13 Q)) p m projA projB W_str zI) := by
  classical
  obtain ⟨c₁, hc₁_pos, hcoset_lb⟩ := exp_coset_lower_bound hc₀ hh₀ hL₂
  -- Choose R₀ large enough for:
  -- (a) scaleD R ≥ 3 (so m ≥ 3, u_m = 0.84 L ≥ 2.52 R ≥ 2 R, and Δ = 2 L ≤ R²)
  -- (b) orbit separated count > scaleM0 R (since h₀ R - C_Q (2 ε(R) R + 1) > R / (log R)² + log(2/c₀))
  -- (c) ⌊scaleM0 R⌋₊ + 3 ≤ exp(R²)
  -- First get R₁ where 2 * C_Q / (log R)² + 1 / (log R)² ≤ h₀ / 2 and log R ≥ 2
  have hlog_atTop : Tendsto (fun R : ℝ => Real.log R) atTop atTop := Real.tendsto_log_atTop
  have hloglog_atTop : Tendsto (fun R : ℝ => Real.log (Real.log R)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hscaleD_atTop : Tendsto scaleD atTop atTop := by
    unfold scaleD
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hloglog_atTop
  have heps_tendsto : Tendsto (fun R : ℝ => (2 * C_Q + 1) / Real.log R ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun R : ℝ => Real.log R ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hlog_atTop
    exact tendsto_const_nhds.div_atTop hsq
  have hev1 : ∀ᶠ R : ℝ in atTop, (3 : ℝ) ≤ scaleD R :=
    tendsto_atTop.mp hscaleD_atTop 3
  have hev2 : ∀ᶠ R : ℝ in atTop, (2 * C_Q + 1) / Real.log R ^ 2 ≤ h₀ / 2 :=
    (tendsto_order.mp heps_tendsto).2 (h₀ / 2) (by positivity) |>.mono fun _ h => h.le
  have hev3 : ∀ᶠ R : ℝ in atTop, (C_Q + Real.log (2 / c₀) + 1) * (2 / h₀) + 16 ≤ R :=
    Filter.eventually_ge_atTop _
  have hev4 : ∀ᶠ R : ℝ in atTop, (2 : ℝ) ≤ Real.log R :=
    tendsto_atTop.mp hlog_atTop 2
  obtain ⟨R₀_raw, hR₀_raw⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists_forall_of_atTop
  refine ⟨c₁, hc₁_pos, h₀ / 2, by positivity, max 16 R₀_raw, le_max_left _ _, fun R hR => ?_⟩
  have hR_raw : R₀_raw ≤ R := (le_max_right _ _).trans hR
  obtain ⟨hD3, hlog_eps, hR_big, hlog2⟩ := hR₀_raw R hR_raw
  have hR16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  intro m L Δ p x
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := hD3.trans (Nat.le_ceil _)
  have hLpos : 0 < L := by positivity
  have hu_eq : L - 0.08 * Δ = 0.84 * L := by simp only [Δ]; ring
  have hRu : R ≤ 0.84 * L / 2 := by nlinarith
  constructor
  · -- (1) Exponentially many distinct translates g_k • c₂ within distance R of q₀
    obtain ⟨S, hS_ball, hS_card⟩ := hgrowth R hR1
    let f : Γ → Set Q := fun g => (fun q => g • q) '' c₂
    refine ⟨S.image f, ?_, ?_⟩
    · have hBpos : 0 < 2 * R / L₂ + 1 := by positivity
      have hcard_ge := distinct_cosets_card_ge S f hBpos fun T hT => by
        obtain ⟨g, hgS, rfl⟩ := Finset.mem_image.mp hT
        exact hstab_bound R hR1 S hS_ball (f g) ⟨g, hgS, rfl⟩
      have h1 : c₀ * Real.exp (h₀ * R) / (2 * R / L₂ + 1) ≤ (S.card : ℝ) / (2 * R / L₂ + 1) :=
        div_le_div_of_nonneg_right hS_card hBpos.le
      exact (hcoset_lb R hR1).trans (h1.trans hcard_ge)
    · intro T hT
      obtain ⟨g, hgS, rfl⟩ := Finset.mem_image.mp hT
      refine ⟨⟨g, rfl⟩, ?_⟩
      have hgmem : g • q₀ ∈ (fun q => g • q) '' c₂ := ⟨q₀, hq₀_c₂, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hgmem).trans (hS_ball g hgS)
  · -- (2) Construct explicit finite set Y = {p, x, y₁, …, y_{K₀}}
    obtain ⟨S, hS_ball, hS_card⟩ := hgrowth R hR1
    let orb : Finset Q := (S.image fun g => g • q₀).erase q₀
    -- Maximal (2 ε(R) R)-separated subset of orb via Finset induction
    have hsep_exists : ∀ (P : Finset Q), ∃ A ⊆ P,
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 * scaleEps R * R < dist a b) ∧
        ∀ q ∈ P, ∃ a ∈ A, dist a q ≤ 2 * scaleEps R * R := by
      intro P
      induction P using Finset.induction_on with
      | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
      | insert z P _ ih =>
        obtain ⟨A, hAP, hAsep, hAcov⟩ := ih
        by_cases h : ∃ a ∈ A, dist a z ≤ 2 * scaleEps R * R
        · refine ⟨A, hAP.trans (Finset.subset_insert _ _), hAsep, fun q hq => ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqP
          · exact h
          · exact hAcov q hqP
        · push Not at h
          refine ⟨insert z A, Finset.insert_subset_insert _ hAP, fun a ha b hb hab => ?_, fun q hq => ?_⟩
          · rcases Finset.mem_insert.mp ha with rfl | haA <;>
            rcases Finset.mem_insert.mp hb with rfl | hbA
            · exact absurd rfl hab
            · rw [dist_comm]; exact h b hbA
            · exact h a haA
            · exact hAsep a haA b hbA hab
          · rcases Finset.mem_insert.mp hq with rfl | hqP
            · exact ⟨q, Finset.mem_insert_self _ _, by rw [dist_self]; unfold scaleEps; positivity⟩
            · obtain ⟨a, haA, hda⟩ := hAcov q hqP
              exact ⟨a, Finset.mem_insert_of_mem haA, hda⟩
    obtain ⟨A, hAsub, hAsep, hAcov⟩ := hsep_exists orb
    have hinj_orb : Function.Injective (fun g : Γ => g • q₀) := by
      intro g₁ g₂ h
      dsimp only at h
      have h1 : (g₂⁻¹ * g₁) • q₀ = q₀ := by rw [mul_smul, h, inv_smul_smul]
      have h2 := hfree (g₂⁻¹ * g₁) h1
      calc g₁ = g₂ * (g₂⁻¹ * g₁) := by group
        _ = g₂ * 1 := by rw [h2]
        _ = g₂ := mul_one g₂
    have horb_card : (S.card : ℝ) - 1 ≤ (orb.card : ℝ) := by
      have himg : (S.image fun g => g • q₀).card = S.card :=
        Finset.card_image_of_injective S hinj_orb
      have herase : (S.image fun g => g • q₀).card - 1 ≤ orb.card := by
        simp only [orb]
        by_cases hmem : q₀ ∈ S.image fun g => g • q₀
        · rw [Finset.card_erase_of_mem hmem]
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      have hcast : (S.card : ℝ) - 1 ≤ (orb.card : ℝ) := by
        have hnat : S.card ≤ orb.card + 1 := by omega
        exact_mod_cast (by linarith [show (S.card : ℝ) ≤ (orb.card : ℝ) + 1 by exact_mod_cast hnat] :
          (S.card : ℝ) - 1 ≤ (orb.card : ℝ))
      exact hcast
    -- Cover orb by A-balls of radius 2 ε(R) R, each holding ≤ exp(C_Q (2 ε(R) R + 1)) points
    have horb_le : (orb.card : ℝ) ≤
        (A.card : ℝ) * Real.exp (C_Q * (2 * scaleEps R * R + 1)) := by
      have hsub_biUnion : orb ⊆ A.biUnion fun a => orb.filter fun q => dist a q ≤ 2 * scaleEps R * R := by
        intro q hq
        obtain ⟨a, haA, hda⟩ := hAcov q hq
        exact Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_filter.mpr ⟨hq, hda⟩⟩
      have hcard_le : orb.card ≤ ∑ a ∈ A, (orb.filter fun q => dist a q ≤ 2 * scaleEps R * R).card :=
        (Finset.card_le_card hsub_biUnion).trans Finset.card_biUnion_le
      have hcard_leR : (orb.card : ℝ) ≤
          ∑ a ∈ A, ((orb.filter fun q => dist a q ≤ 2 * scaleEps R * R).card : ℝ) := by
        exact_mod_cast hcard_le
      have hball_le : ∀ a ∈ A, ((orb.filter fun q => dist a q ≤ 2 * scaleEps R * R).card : ℝ) ≤
          Real.exp (C_Q * (2 * scaleEps R * R + 1)) := by
        intro a _
        apply hpack a (2 * scaleEps R * R) (by unfold scaleEps; positivity)
        intro q hq
        obtain ⟨hq_orb, hda⟩ := Finset.mem_filter.mp hq
        have hq_img := Finset.mem_of_mem_erase hq_orb
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hq_img
        exact ⟨⟨g, rfl⟩, hda⟩
      calc (orb.card : ℝ)
          ≤ ∑ a ∈ A, ((orb.filter fun q => dist a q ≤ 2 * scaleEps R * R).card : ℝ) := hcard_leR
        _ ≤ ∑ _a ∈ A, Real.exp (C_Q * (2 * scaleEps R * R + 1)) := Finset.sum_le_sum hball_le
        _ = (A.card : ℝ) * Real.exp (C_Q * (2 * scaleEps R * R + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    -- Show scaleM0 R < A.card using hR_big and hlog_eps
    set K₀ : ℕ := Nat.floor (scaleM0 R) + 1
    have hK₀_gt : scaleM0 R < (K₀ : ℝ) := by
      simp only [K₀, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (scaleM0 R)
    have hA_ge_K₀ : K₀ ≤ A.card := by
      have hM0_lt_A : scaleM0 R + 1 ≤ (A.card : ℝ) := by
        have hexp_pos : 0 < Real.exp (C_Q * (2 * scaleEps R * R + 1)) := Real.exp_pos _
        -- Need (scaleM0 R + 1) * exp(C_Q * (2 ε(R) R + 1)) + 1 ≤ c₀ * exp(h₀ * R)
        -- Since scaleM0 R ≥ 1 (R ≥ 16, log R ≥ 2), scaleM0 R + 1 ≤ 2 * scaleM0 R,
        -- and 1 ≤ 0 (actually 2 * scaleM0 R * exp(...) + 1 ≤ 3 * scaleM0 R * exp(...) ≤ c₀ * exp(h₀ R))
        -- Wait: let's check exp(R / (log R)^2) ≥ 1: R / (log R)^2 ≥ 0 → scaleM0 R ≥ 1!
        have hM0_ge1 : 1 ≤ scaleM0 R := by unfold scaleM0; exact Real.one_le_exp (by positivity)
        have hexp_ge1 : 1 ≤ Real.exp (C_Q * (2 * scaleEps R * R + 1)) :=
          Real.one_le_exp (by unfold scaleEps; positivity)
        -- Exponent comparison:
        -- (h₀/2) * R ≥ C_Q + log(2/c₀) + 1 (from hR_big), and 1 ≥ log(4/2) = log 2? Wait:
        -- Let's check exact arithmetic:
        -- log(2/c₀) + 1 + C_Q ≤ h₀/2 * R; since e ≥ 2.718, 2 * exp(1) > 4 > 3!
        -- So 3 * exp(C_Q) / c₀ ≤ (2/c₀) * exp(C_Q + 1) = exp(log(2/c₀) + C_Q + 1) ≤ exp(h₀/2 * R)!
        -- Hence 3 * scaleM0 R * exp(C_Q * (2 ε(R) R + 1)) ≤ c₀ * exp(h₀ * R)!
        have hsum_exp : R / Real.log R ^ 2 + C_Q * (2 * scaleEps R * R + 1) +
            Real.log (2 / c₀) + 1 ≤ h₀ * R := by
          have h1 : R / Real.log R ^ 2 + C_Q * (2 * scaleEps R * R) =
              ((2 * C_Q + 1) / Real.log R ^ 2) * R := by
            unfold scaleEps; ring
          have h2 : ((2 * C_Q + 1) / Real.log R ^ 2) * R ≤ (h₀ / 2) * R :=
            mul_le_mul_of_nonneg_right hlog_eps hRpos.le
          have h3 : C_Q + Real.log (2 / c₀) + 1 ≤ (h₀ / 2) * R := by
            have hmul := mul_le_mul_of_nonneg_left (by linarith : (C_Q + Real.log (2 / c₀) + 1) * (2 / h₀) ≤ R)
              (by positivity : (0 : ℝ) ≤ h₀ / 2)
            have hsimp : (h₀ / 2) * ((C_Q + Real.log (2 / c₀) + 1) * (2 / h₀)) =
                C_Q + Real.log (2 / c₀) + 1 := by field_simp [hh₀.ne']
            linarith
          linarith
        have h3_le_2e : (3 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hprod_le : (scaleM0 R + 1) * Real.exp (C_Q * (2 * scaleEps R * R + 1)) + 1 ≤
            c₀ * Real.exp (h₀ * R) := by
          have hstep1 : (scaleM0 R + 1) * Real.exp (C_Q * (2 * scaleEps R * R + 1)) + 1 ≤
              3 * scaleM0 R * Real.exp (C_Q * (2 * scaleEps R * R + 1)) := by
            nlinarith
          have hstep2 : 3 * scaleM0 R * Real.exp (C_Q * (2 * scaleEps R * R + 1)) ≤
              (2 / c₀) * Real.exp 1 * c₀ * scaleM0 R * Real.exp (C_Q * (2 * scaleEps R * R + 1)) := by
            have hsimp : (2 / c₀) * Real.exp 1 * c₀ = 2 * Real.exp 1 := by field_simp [hc₀.ne']
            rw [hsimp]
            have hnn : 0 ≤ scaleM0 R * Real.exp (C_Q * (2 * scaleEps R * R + 1)) := by
              unfold scaleM0; positivity
            nlinarith
          have hstep3 : (2 / c₀) * Real.exp 1 * c₀ * scaleM0 R *
              Real.exp (C_Q * (2 * scaleEps R * R + 1)) =
              c₀ * Real.exp (R / Real.log R ^ 2 + C_Q * (2 * scaleEps R * R + 1) +
                Real.log (2 / c₀) + 1) := by
            unfold scaleM0
            rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
            ring
          have hstep4 : c₀ * Real.exp (R / Real.log R ^ 2 + C_Q * (2 * scaleEps R * R + 1) +
              Real.log (2 / c₀) + 1) ≤ c₀ * Real.exp (h₀ * R) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_exp) hc₀.le
          linarith
        have hcomb : (scaleM0 R + 1) * Real.exp (C_Q * (2 * scaleEps R * R + 1)) ≤
            (A.card : ℝ) * Real.exp (C_Q * (2 * scaleEps R * R + 1)) := by linarith
        exact le_of_mul_le_mul_right hcomb hexp_pos
      have hK₀_le : (K₀ : ℝ) ≤ scaleM0 R + 1 := by
        simp only [K₀, Nat.cast_add, Nat.cast_one]
        have hfl : (Nat.floor (scaleM0 R) : ℝ) ≤ scaleM0 R :=
          Nat.floor_le (by unfold scaleM0; positivity)
        linarith
      exact_mod_cast (hK₀_le.trans hM0_lt_A)
    -- Pick K₀ distinct points q_1, ..., q_{K₀} from A
    obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hA_ge_K₀
    let eA : Fin K₀ ≃ A₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA₀_card])).symm
    let qPt : Fin K₀ → Q := fun i => (eA i : Q)
    have hqPt_ne : ∀ i : Fin K₀, qPt i ≠ q₀ := fun i =>
      (Finset.mem_erase.mp (hAsub (hA₀_sub (eA i).2))).1
    have hqPt_dist_le : ∀ i : Fin K₀, dist q₀ (qPt i) ≤ R := by
      intro i
      have hmem := Finset.mem_of_mem_erase (hAsub (hA₀_sub (eA i).2))
      obtain ⟨g, hgS, hgq⟩ := Finset.mem_image.mp hmem
      change dist q₀ (eA i : Q) ≤ R
      rw [← hgq]; exact hS_ball g hgS
    have hqPt_sep : ∀ i j : Fin K₀, i ≠ j → 2 * scaleEps R * R < dist (qPt i) (qPt j) := by
      intro i j hij
      apply hAsep (qPt i) (hA₀_sub (eA i).2) (qPt j) (hA₀_sub (eA j).2)
      intro heq
      apply hij
      exact eA.injective (Subtype.ext heq)
    choose σ hσ0 hσd hσray using fun i : Fin K₀ => hray (qPt i) (hqPt_ne i)
    set u_m : ℝ := L - 0.08 * Δ
    have hRu' : R ≤ u_m / 2 := by rw [hu_eq]; exact hRu
    let wPt : Fin K₀ → ProdW13 Q := fun i =>
      mkW13 (qPt i) (Real.sqrt (u_m ^ 2 - dist q₀ (qPt i) ^ 2)) 0
    let yPt : Fin K₀ → ProdW13 Q := fun i =>
      mkW13 (σ i (L / u_m * dist q₀ (qPt i)))
        (L / u_m * Real.sqrt (u_m ^ 2 - dist q₀ (qPt i) ^ 2)) 0
    have hgeom : ∀ i : Fin K₀,
        dist p (yPt i) = L ∧ wPt i ∈ seg p (yPt i) ∧ dist p (wPt i) = u_m ∧ dist x (yPt i) < 2 * R :=
      fun i => explicit_point_geometry hRpos hLpos hu_eq hRu'
        (dist_pos.mpr (hqPt_ne i).symm) (hqPt_dist_le i) (hσ0 i) (hσd i) (hσray i)
    let Y : Finset (ProdW13 Q) := insert p (insert x (Finset.univ.image yPt))
    have hpY : p ∈ Y := Finset.mem_insert_self _ _
    have hxY : x ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hyY : ∀ i : Fin K₀, yPt i ∈ Y := fun i =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem yPt (Finset.mem_univ i)))
    have hYcard : (Y.card : ℝ) ≤ Real.exp (R ^ 2) := by
      have hc1 : Y.card ≤ K₀ + 2 := by
        calc Y.card ≤ (insert x (Finset.univ.image yPt)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ((Finset.univ.image yPt).card + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ K₀ + 2 := by
                have := Finset.card_image_le (f := yPt) (s := (Finset.univ : Finset (Fin K₀)))
                simp only [Finset.card_univ, Fintype.card_fin] at this
                omega
      have hc2 : (Y.card : ℝ) ≤ scaleM0 R + 3 := by
        have h1 : (Y.card : ℝ) ≤ (K₀ : ℝ) + 2 := by exact_mod_cast hc1
        have h2 : (K₀ : ℝ) ≤ scaleM0 R + 1 := by
          simp only [K₀, Nat.cast_add, Nat.cast_one]
          have hfl : (Nat.floor (scaleM0 R) : ℝ) ≤ scaleM0 R :=
            Nat.floor_le (by unfold scaleM0; positivity)
          linarith
        linarith
      have hM0_ge1 : 1 ≤ scaleM0 R := Real.one_le_exp (by positivity)
      have h4_le_exp : 4 * scaleM0 R ≤ Real.exp (R ^ 2) := by
        have hlog4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num) (Real.exp_nonneg 1)
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have hexp_le : 2 + R / Real.log R ^ 2 ≤ R ^ 2 := by
          have hdiv : R / Real.log R ^ 2 ≤ R := by
            rw [div_le_iff₀ (by positivity)]
            have : (1 : ℝ) ≤ Real.log R ^ 2 := by nlinarith
            nlinarith
          nlinarith
        calc 4 * scaleM0 R ≤ Real.exp 2 * Real.exp (R / Real.log R ^ 2) :=
              mul_le_mul_of_nonneg_right hlog4 (Real.exp_nonneg _)
          _ = Real.exp (2 + R / Real.log R ^ 2) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (R ^ 2) := Real.exp_le_exp.mpr hexp_le
      linarith
    have hpx_dist : dist p x = L := by
      have hsq : dist p x ^ 2 = L ^ 2 := by
        rw [dist_mkW13_sq, dist_self]; ring
      nlinarith [dist_nonneg (x := p) (y := x)]
    have hYdiam : Metric.diam (Y : Set (ProdW13 Q)) ≤ Δ := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb => ?_
      have hdist_p : ∀ z ∈ Y, dist p z ≤ L := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · rw [dist_self]; exact hLpos.le
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact hpx_dist.le
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz''
            exact (hgeom i).1.le
      calc dist a b ≤ dist a p + dist p b := dist_triangle a p b
        _ = dist p a + dist p b := by rw [dist_comm a p]
        _ ≤ L + L := add_le_add (hdist_p a ha) (hdist_p b hb)
        _ = Δ := by simp only [Δ]; ring
    have hxbad : x ∈ badSet R Δ (Y : Set (ProdW13 Q)) p m := by
      refine ⟨hxY, hpx_dist.symm.le, by rw [hpx_dist]; simp only [L]; linarith, ?_⟩
      rintro ⟨F, hFcard, hFcov⟩
      have hw_sep : ∀ i j : Fin K₀, i ≠ j → 2 * (scaleEps R * R) < dist (wPt i) (wPt j) := by
        intro i j hij
        have h1 := hqPt_sep i j hij
        have h2 := dist_mkW13_ge_fst (qPt i) (qPt j)
          (Real.sqrt (u_m ^ 2 - dist q₀ (qPt i) ^ 2))
          (Real.sqrt (u_m ^ 2 - dist q₀ (qPt j) ^ 2)) 0 0
        linarith
      apply not_covered_of_separated hK₀_gt wPt hw_sep
      refine ⟨F, hFcard, fun i => ?_⟩
      exact hFcov (yPt i) (hyY i) (by linarith [(hgeom i).2.2.2]) (wPt i) (hgeom i).2.1 (hgeom i).2.2.1
    refine ⟨Y, hpY, hxY, hYcard, hYdiam, hxbad, ?_⟩
    intro ε₂ hε₂ T hTne hTdist W_str hW_str projA projB hpa hpb zI z₀ hza hzb
    have hinf_le : ∀ t : ℝ, Metric.infDist (mkW13 q₀ t 0) W_str ≤ Metric.infDist q₀ T := by
      intro t
      conv_rhs => rw [Metric.infDist_eq_iInf]
      have : Nonempty T := hTne.to_subtype
      refine le_ciInf fun q => ?_
      have hmem : mkW13 (q : Q) t 0 ∈ W_str := hW_str q.1 q.2 t 0
      have hdist : dist (mkW13 q₀ t 0) (mkW13 (q : Q) t 0) = dist q₀ (q : Q) := by
        have hsq : dist (mkW13 q₀ t 0) (mkW13 (q : Q) t 0) ^ 2 = dist q₀ (q : Q) ^ 2 := by
          rw [dist_mkW13_sq]; ring
        nlinarith [dist_nonneg (x := mkW13 q₀ t 0) (y := mkW13 (q : Q) t 0),
                   dist_nonneg (x := q₀) (y := (q : Q))]
      calc Metric.infDist (mkW13 q₀ t 0) W_str
          ≤ dist (mkW13 q₀ t 0) (mkW13 (q : Q) t 0) := Metric.infDist_le_dist_of_mem hmem
        _ = dist q₀ (q : Q) := hdist
    refine ⟨hxbad, ?_, ?_, ?_⟩
    · rw [hpa]; linarith [hinf_le (0.92 * L)]
    · rw [hpb]; linarith [hinf_le (0.98 * L)]
    · rw [hza, hzb]
      have hnorm : ‖(!₂[0.98 * L, z₀] : EuclideanSpace ℝ (Fin 2)) - !₂[0.92 * L, z₀]‖ = 0.03 * Δ := by
        have hsq : ‖(!₂[0.98 * L, z₀] : EuclideanSpace ℝ (Fin 2)) - !₂[0.92 * L, z₀]‖ ^ 2 =
            (0.03 * Δ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
            zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs, Δ]
          ring
        have hpos : 0 ≤ 0.03 * Δ := by positivity
        nlinarith [norm_nonneg ((!₂[0.98 * L, z₀] : EuclideanSpace ℝ (Fin 2)) - !₂[0.92 * L, z₀])]
      rw [hnorm]
      have hpos : 0 ≤ 0.03 * Δ := by positivity
      nlinarith

end Rank2WallBC.Dim6Trap
