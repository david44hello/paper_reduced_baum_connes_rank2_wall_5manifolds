-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs

/-!
# Section 4 Auxiliary Results: `ℝ³` Packing Bound (Lemma 4.2 Step 3) & Theorem 1.1(d) Assembly

Proves unconditionally:
1. **`r3_euclidean_packing_bound` (Lemma 4.2, Step 3):** Any finite `1/4`-separated subset of a
   closed ball of radius `τ + 3` in `ℝ³` has cardinality at most `⌈(8 (τ + 4))³⌉ = M₁(τ)`.
2. **`two_step_wall_compression` (Proof of Theorem 1.1(d)):** Exact two-step `C_ODH` diameter
   reduction (`D₀ = 4 D₀^W`, `Δ / 3 → Δ / 4`) and lift from `W^*` to `X`
   (`Δ / 4 + 6 √(D(R)) R ≤ Δ / 3` once `18 ≤ √(D(R))`).
3. **`norm_loss_absorption` (Proof of Theorem 1.1(d)):** Polynomial-vs-subexponential norm-loss
   absorption `(3 C₁ R^{β - 1} + 3)^{-1/2} exp(-2 C₂^W R / (log R)²) ≥ exp(-(2 C₂^W + 1) R / (log R)²)`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

namespace Rank2WallBC.Thm11Assembly

/-! ### 1. Exact `ℝ³` volume packing bound `M₁(τ) = ⌈(8(τ + 4))³⌉` (Lemma 4.2, Step 3) -/

/-- **Lemma 4.2, Step 3 (`ℝ³` Euclidean volume packing):**
Any finite `(1/4)`-separated subset `S` of the closed ball `closedBall x₀ (τ + 3)` in
`EuclideanSpace ℝ (Fin 3)` (with `τ ≥ 0`) has cardinality at most `(8 (τ + 4))³`
(hence `S.card ≤ ⌈(8 (τ + 4))³⌉ = M₁(τ)`). -/
theorem r3_euclidean_packing_bound {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (hin : ∀ x ∈ S, dist x x₀ ≤ τ + 3)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) ≤ dist x y) :
    (S.card : ℝ) ≤ (8 * (τ + 4)) ^ 3 ∧ S.card ≤ Nat.ceil ((8 * (τ + 4)) ^ 3) := by
  have h1 : (S.card : ℝ) ≤ (8 * (τ + 4)) ^ 3 := by
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin 3)))
        (fun s => Metric.ball s (1 / 8 : ℝ)) := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      intro z hza hzb
      rw [Metric.mem_ball] at hza hzb
      have hdist := hsep a ha b hb hab
      have htri : dist a b ≤ dist a z + dist z b := dist_triangle a z b
      rw [dist_comm a z] at htri
      linarith
    have hsub : (⋃ s ∈ S, Metric.ball s (1 / 8 : ℝ)) ⊆ Metric.ball x₀ (τ + 4) := by
      intro z hz
      obtain ⟨s, hsS, hzs⟩ := Set.mem_iUnion₂.mp hz
      rw [Metric.mem_ball] at hzs ⊢
      have hsx := hin s hsS
      have htri : dist z x₀ ≤ dist z s + dist s x₀ := dist_triangle z s x₀
      linarith
    have hmeas : ∀ s ∈ S, MeasurableSet (Metric.ball s (1 / 8 : ℝ)) :=
      fun _ _ => Metric.isOpen_ball.measurableSet
    have hvol_sum : ∑ s ∈ S, μ (Metric.ball s (1 / 8 : ℝ)) ≤ μ (Metric.ball x₀ (τ + 4)) := by
      rw [← measure_biUnion_finset hdisj hmeas]
      exact measure_mono hsub
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    have hvol_small : ∀ s : EuclideanSpace ℝ (Fin 3),
        μ (Metric.ball s (1 / 8 : ℝ)) = ENNReal.ofReal (1 / 8 : ℝ) ^ 3 * μ (Metric.ball 0 1) := by
      intro s
      rw [Measure.addHaar_ball (μ := μ) (x := s) (by norm_num : (0 : ℝ) ≤ 1 / 8), hdim,
          ENNReal.ofReal_pow (by norm_num)]
    have hvol_big : μ (Metric.ball x₀ (τ + 4)) =
        ENNReal.ofReal (τ + 4) ^ 3 * μ (Metric.ball 0 1) := by
      rw [Measure.addHaar_ball (μ := μ) (x := x₀) (by linarith : (0 : ℝ) ≤ τ + 4), hdim,
          ENNReal.ofReal_pow (by linarith)]
    simp_rw [hvol_small] at hvol_sum
    rw [Finset.sum_const, nsmul_eq_mul, hvol_big] at hvol_sum
    have hunit_pos : 0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Metric.measure_ball_pos μ 0 zero_lt_one
    have hunit_ne_top : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have hle_enn : (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 8 : ℝ) ^ 3 ≤
        ENNReal.ofReal (τ + 4) ^ 3 := by
      have hmul : ((S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 8 : ℝ) ^ 3) * μ (Metric.ball 0 1) ≤
          ENNReal.ofReal (τ + 4) ^ 3 * μ (Metric.ball 0 1) := by
        rwa [mul_assoc]
      have hcancel := mul_le_mul_left hmul (μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹
      rw [mul_assoc, ENNReal.mul_inv_cancel hunit_pos.ne' hunit_ne_top, mul_one] at hcancel
      rw [mul_assoc, ENNReal.mul_inv_cancel hunit_pos.ne' hunit_ne_top, mul_one] at hcancel
      exact hcancel
    have h18_eq : ENNReal.ofReal (1 / 8 : ℝ) ^ 3 = ENNReal.ofReal ((1 / 8 : ℝ) ^ 3) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
    have htau_eq : ENNReal.ofReal (τ + 4) ^ 3 = ENNReal.ofReal ((τ + 4) ^ 3) := by
      rw [ENNReal.ofReal_pow (by linarith)]
    have hcard_eq : (S.card : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    rw [h18_eq, htau_eq, hcard_eq, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle_enn
    have hreal : (S.card : ℝ) * (1 / 8 : ℝ) ^ 3 ≤ (τ + 4) ^ 3 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    linarith [show (8 * (τ + 4)) ^ 3 = 512 * (τ + 4) ^ 3 by ring,
              show (1 / 8 : ℝ) ^ 3 = 1 / 512 by norm_num]
  refine ⟨h1, ?_⟩
  have hceil := Nat.le_ceil ((8 * (τ + 4)) ^ 3)
  exact_mod_cast h1.trans hceil

/-! ### 2. Operator norm of compressed matrices and submatrices -/

private theorem sum_sq_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (v : V → ℝ) :
    ∑ y, (A.mulVec v) y ^ 2 ≤ ‖A‖ ^ 2 * ∑ x, v x ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

private theorem norm_le_of_forall_sq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : V → ℝ, ∑ y, (A.mulVec v) y ^ 2 ≤ c ^ 2 * ∑ x, v x ^ 2) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply] using h (WithLp.ofLp v)

private theorem norm_compress_eq_submatrix {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) [DecidablePred (· ∈ S)] (A : Matrix V V ℝ) :
    ‖compress S A‖ = ‖Matrix.submatrix A ((↑) : S → V) ((↑) : S → V)‖ := by
  classical
  set B : Matrix S S ℝ := Matrix.submatrix A ((↑) : S → V) ((↑) : S → V)
  have hsum_sub : ∀ (f : V → ℝ), ∑ x : S, f x.1 = ∑ x ∈ Finset.univ.filter (· ∈ S), f x := fun f =>
    (Finset.sum_subtype (Finset.univ.filter (· ∈ S))
      (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) f).symm
  have hcomp_mul : ∀ (v : V → ℝ) (y : V),
      ((compress S A).mulVec v) y =
        if hy : y ∈ S then (B.mulVec (fun x : S => v x.1)) ⟨y, hy⟩ else 0 := by
    intro v y
    unfold compress
    have hcent : ∀ x : V, (Matrix.diagonal (S.indicator (1 : V → ℝ)) * A *
        Matrix.diagonal (S.indicator (1 : V → ℝ))) y x =
        S.indicator (1 : V → ℝ) y * A y x * S.indicator (1 : V → ℝ) x := fun x => by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.mulVec, dotProduct, hcent]
    by_cases hy : y ∈ S
    · rw [dite_eq_left hy]
      simp only [B, Matrix.submatrix_apply, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
      rw [hsum_sub (fun x => A y x * v x), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S <;> simp [hx]
    · rw [dite_eq_right hy]; simp [hy]
  apply le_antisymm
  · refine norm_le_of_forall_sq (norm_nonneg B) fun v => ?_
    have h1 : ∑ y : V, ((compress S A).mulVec v) y ^ 2 =
        ∑ y : S, (B.mulVec (fun x : S => v x.1)) y ^ 2 := by
      simp_rw [hcomp_mul]
      have hsub : ∑ y : S, (B.mulVec (fun x : S => v x.1)) y ^ 2 =
          ∑ y : S, (if hy : y.1 ∈ S then (B.mulVec (fun x : S => v x.1)) ⟨y.1, hy⟩ else 0) ^ 2 :=
        Finset.sum_congr rfl fun y _ => by simp [y.2]
      rw [hsub, hsum_sub (fun y => (if hy : y ∈ S then (B.mulVec (fun x : S => v x.1)) ⟨y, hy⟩ else 0) ^ 2),
          Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S <;> simp [hy]
    have h2 : ∑ x : S, (v x.1) ^ 2 ≤ ∑ x : V, v x ^ 2 := by
      rw [hsum_sub (fun x => v x ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg (v x)
    rw [h1]
    exact (sum_sq_mulVec_le B (fun x : S => v x.1)).trans
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖B‖))
  · refine norm_le_of_forall_sq (norm_nonneg (compress S A)) fun w => ?_
    let v : V → ℝ := fun x => if hx : x ∈ S then w ⟨x, hx⟩ else 0
    have hv_sum : ∑ x : V, v x ^ 2 = ∑ x : S, w x ^ 2 := by
      have hsub : ∑ x : S, w x ^ 2 = ∑ x : S, v x.1 ^ 2 :=
        Finset.sum_congr rfl fun x _ => by simp [v, x.2]
      rw [hsub, hsum_sub (fun x => v x ^ 2), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S <;> simp [v, hx]
    have hmul_sum : ∑ y : V, ((compress S A).mulVec v) y ^ 2 = ∑ y : S, (B.mulVec w) y ^ 2 := by
      simp_rw [hcomp_mul]
      have hbw : ∀ y : S, (B.mulVec (fun x : S => v x.1)) y = (B.mulVec w) y := fun y => by
        congr 1; ext x; simp [v, x.2]
      have hsub : ∑ y : S, (B.mulVec w) y ^ 2 =
          ∑ y : S, (if hy : y.1 ∈ S then (B.mulVec (fun x : S => v x.1)) ⟨y.1, hy⟩ else 0) ^ 2 :=
        Finset.sum_congr rfl fun y _ => by simp [y.2, hbw y]
      rw [hsub, hsum_sub (fun y => (if hy : y ∈ S then (B.mulVec (fun x : S => v x.1)) ⟨y, hy⟩ else 0) ^ 2),
          Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S <;> simp [hy]
    rw [← hmul_sum, ← hv_sum]
    exact sum_sq_mulVec_le (compress S A) v

private theorem norm_compress_image_submatrix {U : Type*} [Fintype U] [DecidableEq U]
    (S : Set U) [DecidablePred (· ∈ S)] (V' : Set S) [DecidablePred (· ∈ V')]
    (T : Matrix U U ℝ) :
    ‖compress V' (Matrix.submatrix T ((↑) : S → U) ((↑) : S → U))‖ =
      ‖compress (((↑) : S → U) '' V') T‖ := by
  classical
  set TS : Matrix S S ℝ := Matrix.submatrix T ((↑) : S → U) ((↑) : S → U)
  set S' : Set U := ((↑) : S → U) '' V'
  have hS'sub : S' ⊆ S := by rintro _ ⟨a, _, rfl⟩; exact a.2
  have hmem_iff : ∀ x : S, x.1 ∈ S' ↔ x ∈ V' := fun x =>
    ⟨fun ⟨a, ha, hax⟩ => (Subtype.ext hax) ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  have hmul_eq : ∀ (v : U → ℝ) (y : S),
      ((compress S' T).mulVec v) y.1 = (compress V' TS).mulVec (fun x : S => v x.1) y := by
    intro v y
    unfold compress
    have hc1 : ∀ x : U, (Matrix.diagonal (S'.indicator (1 : U → ℝ)) * T *
        Matrix.diagonal (S'.indicator (1 : U → ℝ))) y.1 x =
        S'.indicator (1 : U → ℝ) y.1 * T y.1 x * S'.indicator (1 : U → ℝ) x := fun x => by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    have hc2 : ∀ x : S, (Matrix.diagonal (V'.indicator (1 : S → ℝ)) * TS *
        Matrix.diagonal (V'.indicator (1 : S → ℝ))) y x =
        V'.indicator (1 : S → ℝ) y * T y.1 x.1 * V'.indicator (1 : S → ℝ) x := fun x => by
      simp [TS, Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.mulVec, dotProduct, hc1, hc2]
    have hsum_sub : ∀ (f : U → ℝ), ∑ x : S, f x.1 = ∑ x ∈ Finset.univ.filter (· ∈ S), f x := fun f =>
      (Finset.sum_subtype (Finset.univ.filter (· ∈ S))
        (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) f).symm
    have h1 : ∑ x : S, V'.indicator (1 : S → ℝ) y * T y.1 x.1 * V'.indicator (1 : S → ℝ) x * v x.1 =
        ∑ x : S, S'.indicator (1 : U → ℝ) y.1 * T y.1 x.1 * S'.indicator (1 : U → ℝ) x.1 * v x.1 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hy : V'.indicator (1 : S → ℝ) y = S'.indicator (1 : U → ℝ) y.1 := by
        by_cases h : y ∈ V' <;> simp [h, (hmem_iff y).mpr, (hmem_iff y).not]
      have hx : V'.indicator (1 : S → ℝ) x = S'.indicator (1 : U → ℝ) x.1 := by
        by_cases h : x ∈ V' <;> simp [h, (hmem_iff x).mpr, (hmem_iff x).not]
      rw [hy, hx]
    rw [h1, hsum_sub (fun x => S'.indicator (1 : U → ℝ) y.1 * T y.1 x * S'.indicator (1 : U → ℝ) x * v x),
        Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxS : x ∈ S
    · simp [hxS]
    · have hxS' : x ∉ S' := fun h => hxS (hS'sub h)
      simp [hxS, hxS']
  have hmul_zero : ∀ (v : U → ℝ) (y : U), y ∉ S → ((compress S' T).mulVec v) y = 0 := by
    intro v y hy
    have hyS' : y ∉ S' := fun h => hy (hS'sub h)
    unfold compress
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, hyS']
  apply le_antisymm
  · refine norm_le_of_forall_sq (norm_nonneg (compress S' T)) fun w => ?_
    let v : U → ℝ := fun x => if hx : x ∈ S then w ⟨x, hx⟩ else 0
    have hsum_sub : ∀ (f : U → ℝ), ∑ x : S, f x.1 = ∑ x ∈ Finset.univ.filter (· ∈ S), f x := fun f =>
      (Finset.sum_subtype (Finset.univ.filter (· ∈ S))
        (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) f).symm
    have hv_sum : ∑ x : U, v x ^ 2 = ∑ x : S, w x ^ 2 := by
      have h1 : ∑ x : S, w x ^ 2 = ∑ x : S, v x.1 ^ 2 :=
        Finset.sum_congr rfl fun x _ => by simp [v, x.2]
      rw [h1, hsum_sub (fun x => v x ^ 2), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S <;> simp [v, hx]
    have hmy : ∑ y : S, ((compress V' TS).mulVec w) y ^ 2 =
        ∑ y : U, ((compress S' T).mulVec v) y ^ 2 := by
      have h1 : ∑ y : S, ((compress V' TS).mulVec w) y ^ 2 =
          ∑ y : S, ((compress S' T).mulVec v) y.1 ^ 2 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hmul_eq v y]
        congr 2; ext x; simp [v, x.2]
      rw [h1, hsum_sub (fun y => ((compress S' T).mulVec v) y ^ 2), Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · simp [hy]
      · simp [hy, hmul_zero v y hy]
    rw [hmy, ← hv_sum]
    exact sum_sq_mulVec_le (compress S' T) v
  · refine norm_le_of_forall_sq (norm_nonneg (compress V' TS)) fun v => ?_
    have hsum_sub : ∀ (f : U → ℝ), ∑ x : S, f x.1 = ∑ x ∈ Finset.univ.filter (· ∈ S), f x := fun f =>
      (Finset.sum_subtype (Finset.univ.filter (· ∈ S))
        (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) f).symm
    have hmy : ∑ y : U, ((compress S' T).mulVec v) y ^ 2 =
        ∑ y : S, ((compress V' TS).mulVec (fun x : S => v x.1)) y ^ 2 := by
      have h1 : ∑ y : S, ((compress V' TS).mulVec (fun x : S => v x.1)) y ^ 2 =
          ∑ y : S, ((compress S' T).mulVec v) y.1 ^ 2 :=
        Finset.sum_congr rfl fun y _ => by rw [hmul_eq v y]
      rw [h1, hsum_sub (fun y => ((compress S' T).mulVec v) y ^ 2), Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · simp [hy]
      · simp [hy, hmul_zero v y hy]
    have hv_le : ∑ x : S, (v x.1) ^ 2 ≤ ∑ x : U, v x ^ 2 := by
      rw [hsum_sub (fun x => v x ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg (v x)
    rw [hmy]
    exact (sum_sq_mulVec_le (compress V' TS) (fun x : S => v x.1)).trans
      (mul_le_mul_of_nonneg_left hv_le (sq_nonneg _))

/-! ### 3. Exact two-step `C_ODH` diameter halving and lift from `W^*` to `X` (Theorem 1.1(d)) -/

/-- Exact scale-admissibility and two-step compression from `W^* ∈ C_ODH` (Proof of Theorem 1.1(d)):
setting `D₀ := 4 D₀^W`, if `Δ ∈ [D₀ D(R) R, C₁ R^β]`, `W^*` satisfies `ODHBound` with
`(C₂^W, D₀^W, R₀^W)`, `ψ^* = π_{W^*} ∘ ψ` is `1`-Lipschitz into `W^*`, and every `u ∈ U_mid`
satisfies `d(ψ u, ψ^* u) ≤ 3 √(D(R)) R` with `18 ≤ √(D(R))`, then at most two applications of
`ODHBound W^*` yield `U' ⊆ U_mid` with `diam_X(ψ '' U') ≤ Δ / 3` and
`exp(-2 C₂^W R / (log R)²) * ‖P_{U_mid} T P_{U_mid}‖ ≤ ‖P_{U'} T P_{U'}‖`. -/
theorem two_step_wall_compression
    {X Wstar : Type*} [MetricSpace X] [MetricSpace Wstar]
    {β C₁ Ccard C₂W D₀W R₀W R Δ : ℝ}
    (hC₂W : 0 < C₂W) (hD₀W : 1 ≤ D₀W) (hR₀W : 16 ≤ R₀W)
    (hR : R₀W ≤ R) (hD18 : 18 ≤ Real.sqrt (scaleD R))
    (hΔ_lo : 4 * D₀W * scaleD R * R ≤ Δ) (hΔ_hi : Δ ≤ C₁ * R ^ β)
    (hW_odh : ODHBound Wstar β C₁ Ccard C₂W D₀W R₀W)
    {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] [PseudoMetricSpace U]
    (hcard : (Fintype.card U : ℝ) ≤ Real.exp (Ccard * R ^ β))
    {ψ : U → X} (hψ : LipschitzWith 1 ψ) (hdiam : Metric.diam (Set.range ψ) ≤ Δ)
    {πW : X → Wstar} (hπW_lip : LipschitzWith 1 πW)
    {Umid : Set U} (hUmid_ne : Umid.Nonempty)
    {eW : Wstar → X} (heW : Isometry eW)
    (hclose : ∀ u ∈ Umid, dist (ψ u) (eW (πW (ψ u))) ≤ 3 * Real.sqrt (scaleD R) * R)
    (T : Matrix U U ℝ) (hT0 : ∀ y x, 0 ≤ T y x) (hTprop : ∀ y x, R < dist y x → T y x = 0) :
    ∃ U' : Set U, U'.Nonempty ∧ U' ⊆ Umid ∧
      Metric.diam (ψ '' U') ≤ Δ / 3 ∧
      Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) * ‖compress Umid T‖ ≤ ‖compress U' T‖ := by
  classical
  have hR16 : 16 ≤ R := hR₀W.trans hR
  have hRpos : 0 < R := by linarith
  have hD_pos : 0 < scaleD R := Real.sqrt_pos.mp (by linarith)
  have hΔ_pos : 0 < Δ := by
    have : 0 < 4 * D₀W * scaleD R * R := by positivity
    linarith
  have hlift : ∀ U' ⊆ Umid, Metric.diam ((πW ∘ ψ) '' U') ≤ Δ / 4 →
      Metric.diam (ψ '' U') ≤ Δ / 3 := by
    intro U' hsub hdiamW
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 := hclose a (hsub ha)
    have h2 := hclose b (hsub hb)
    have h3 : dist (eW (πW (ψ a))) (eW (πW (ψ b))) ≤ Δ / 4 := by
      rw [heW.dist_eq]
      exact (Metric.dist_le_diam_of_mem (Set.Finite.isBounded (Set.toFinite _))
        (Set.mem_image_of_mem (πW ∘ ψ) ha) (Set.mem_image_of_mem (πW ∘ ψ) hb)).trans hdiamW
    have htri : dist (ψ a) (ψ b) ≤
        dist (ψ a) (eW (πW (ψ a))) + dist (eW (πW (ψ a))) (eW (πW (ψ b))) +
          dist (eW (πW (ψ b))) (ψ b) := by
      calc dist (ψ a) (ψ b)
          ≤ dist (ψ a) (eW (πW (ψ a))) + dist (eW (πW (ψ a))) (ψ b) := dist_triangle _ _ _
        _ ≤ dist (ψ a) (eW (πW (ψ a))) +
            (dist (eW (πW (ψ a))) (eW (πW (ψ b))) + dist (eW (πW (ψ b))) (ψ b)) := by
              gcongr; exact dist_triangle _ _ _
        _ = _ := by ring
    rw [dist_comm (eW (πW (ψ b))) (ψ b)] at htri
    have h6_le : 6 * Real.sqrt (scaleD R) * R ≤ Δ / 12 := by
      have hsq : 18 * Real.sqrt (scaleD R) ≤ scaleD R := by
        have h1 : 18 * Real.sqrt (scaleD R) ≤ Real.sqrt (scaleD R) * Real.sqrt (scaleD R) :=
          mul_le_mul_of_nonneg_right hD18 (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt hD_pos.le] at h1
      have hstep : 6 * Real.sqrt (scaleD R) * R ≤ (1 / 3 : ℝ) * scaleD R * R := by nlinarith
      have hDR_nn : 0 ≤ scaleD R * R := by positivity
      have hstep2 : (1 / 3 : ℝ) * scaleD R * R ≤ (4 * D₀W * scaleD R * R) / 12 := by nlinarith
      linarith
    linarith
  have hstep : ∀ (S : Set U), S.Nonempty →
      ∀ Δs : ℝ, D₀W * scaleD R * R ≤ Δs → Δs ≤ C₁ * R ^ β →
      Metric.diam ((πW ∘ ψ) '' S) ≤ Δs →
      ∃ S' : Set U, S'.Nonempty ∧ S' ⊆ S ∧
        Metric.diam ((πW ∘ ψ) '' S') ≤ Δs / 3 ∧
        Real.exp (-(C₂W * R / Real.log R ^ 2)) * ‖compress S T‖ ≤ ‖compress S' T‖ := by
    intro S hSne Δs hΔs1 hΔs2 hdiamS
    have : Nonempty S := hSne.to_subtype
    have hcardS : (Fintype.card S : ℝ) ≤ Real.exp (Ccard * R ^ β) :=
      (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hcard
    let ψS : S → Wstar := fun x => πW (ψ x.1)
    have hψS_lip : LipschitzWith 1 ψS := by
      have h1 : LipschitzWith 1 (πW ∘ ψ) := by simpa using hπW_lip.comp hψ
      exact LipschitzWith.of_dist_le_mul fun a b => by
        simpa [ψS, Subtype.dist_eq] using h1.dist_le_mul a.1 b.1
    have hψS_diam : Metric.diam (Set.range ψS) ≤ Δs := by
      have hr : Set.range ψS = (πW ∘ ψ) '' S := by ext z; simp [ψS]
      rw [hr]; exact hdiamS
    let TS : Matrix S S ℝ := Matrix.submatrix T ((↑) : S → U) ((↑) : S → U)
    obtain ⟨V', hV'ne, hV'diam, hV'norm⟩ :=
      hW_odh R hR Δs hΔs1 hΔs2 S hcardS ψS hψS_lip hψS_diam TS
        (fun y x => hT0 y.1 x.1) (fun y x hd => hTprop y.1 x.1 hd)
    let S' : Set U := ((↑) : S → U) '' V'
    have hS'sub : S' ⊆ S := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have hS'diam : Metric.diam ((πW ∘ ψ) '' S') ≤ Δs / 3 := by
      have himg : (πW ∘ ψ) '' S' = ψS '' V' := by ext z; simp [S', ψS]
      rw [himg]; exact hV'diam
    have hS'norm : ‖compress V' TS‖ = ‖compress S' T‖ :=
      norm_compress_image_submatrix S V' T
    rw [hS'norm, ← norm_compress_eq_submatrix S T] at hV'norm
    exact ⟨S', hV'ne.image _, hS'sub, hS'diam, hV'norm⟩
  have hdiam_mid : Metric.diam ((πW ∘ ψ) '' Umid) ≤ Δ := by
    refine Metric.diam_le_of_forall_dist_le hΔ_pos.le ?_
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
    have h1 := hπW_lip.dist_le_mul (ψ a) (ψ b)
    simp only [NNReal.coe_one, one_mul] at h1
    have h2 : dist (ψ a) (ψ b) ≤ Δ :=
      (Metric.dist_le_diam_of_mem (Set.Finite.isBounded (Set.toFinite _))
        (Set.mem_range_self a) (Set.mem_range_self b)).trans hdiam
    exact h1.trans h2
  have hΔ_lo1 : D₀W * scaleD R * R ≤ Δ := by
    have : 0 ≤ D₀W * scaleD R * R := by positivity
    linarith
  obtain ⟨U₁, hU₁ne, hU₁sub, hU₁diam, hU₁norm⟩ := hstep Umid hUmid_ne Δ hΔ_lo1 hΔ_hi hdiam_mid
  by_cases hsmall : Metric.diam ((πW ∘ ψ) '' U₁) ≤ D₀W * scaleD R * R
  · have hd4 : Metric.diam ((πW ∘ ψ) '' U₁) ≤ Δ / 4 := by linarith
    refine ⟨U₁, hU₁ne, hU₁sub, hlift U₁ hU₁sub hd4, ?_⟩
    have hexp_le : Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) ≤
        Real.exp (-(C₂W * R / Real.log R ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ C₂W * R / Real.log R ^ 2 := by positivity
      have h2eq : 2 * C₂W * R / Real.log R ^ 2 = 2 * (C₂W * R / Real.log R ^ 2) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans hU₁norm
  · push Not at hsmall
    have hΔ3_lo : D₀W * scaleD R * R ≤ Δ / 3 := by linarith
    have hΔ3_hi : Δ / 3 ≤ C₁ * R ^ β := by linarith
    obtain ⟨U', hU'ne, hU'sub, hU'diam, hU'norm⟩ :=
      hstep U₁ hU₁ne (Δ / 3) hΔ3_lo hΔ3_hi hU₁diam
    have hd4 : Metric.diam ((πW ∘ ψ) '' U') ≤ Δ / 4 := by linarith
    refine ⟨U', hU'ne, hU'sub.trans hU₁sub, hlift U' (hU'sub.trans hU₁sub) hd4, ?_⟩
    have hexp_mul : Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) =
        Real.exp (-(C₂W * R / Real.log R ^ 2)) * Real.exp (-(C₂W * R / Real.log R ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hU₁norm (Real.exp_nonneg _)).trans hU'norm

/-- Polynomial vs. subexponential norm-loss absorption (Proof of Theorem 1.1(d)):
for any `β ≥ 1` and `C₁ ≥ 1`, there exists `R₁ ≥ 16` such that for all `R ≥ R₁`,
`(3 C₁ R^{β - 1} + 3)^{-1/2} * exp(-2 C₂^W R / (log R)²) ≥ exp(-(2 C₂^W + 1) R / (log R)²)`. -/
theorem norm_loss_absorption {β C₁ C₂W : ℝ} (hβ : 1 ≤ β) (hC₁ : 1 ≤ C₁) :
    ∃ R₁ : ℝ, 16 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      Real.exp (-((2 * C₂W + 1) * R / Real.log R ^ 2)) ≤
        (3 * C₁ * R ^ (β - 1) + 3) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) := by
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have hA : 1 ≤ 6 * C₁ := by linarith
  have hq : 0 < (Real.log (6 * C₁) + β + 1)⁻¹ := by
    have := Real.log_nonneg hA
    positivity
  obtain ⟨R₀, hR₀⟩ := (hlim.eventually (gt_mem_nhds hq)).exists_forall_of_atTop
  refine ⟨max 16 R₀, le_max_left _ _, fun R hR => ?_⟩
  have hR16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hlog1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hRpos]; linarith [Real.exp_one_lt_d9]
  have hpoly_le : 6 * C₁ * R ^ β ≤ Real.exp (R / Real.log R ^ 2) := by
    have h3 := hR₀ R ((le_max_right _ _).trans hR)
    rw [one_mul, add_zero, div_lt_iff₀ hRpos, ← div_eq_inv_mul, lt_div_iff₀ (inv_pos.mp hq)] at h3
    have hlog_bound : Real.log (6 * C₁) + β * Real.log R ≤ R / Real.log R ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : Real.log (6 * C₁) ≤ Real.log (6 * C₁) * Real.log R :=
        le_mul_of_one_le_right (Real.log_nonneg hA) hlog1
      calc (Real.log (6 * C₁) + β * Real.log R) * Real.log R ^ 2
          ≤ (Real.log (6 * C₁) * Real.log R + β * Real.log R) * Real.log R ^ 2 := by gcongr
        _ = Real.log R ^ 3 * (Real.log (6 * C₁) + β) := by ring
        _ ≤ Real.log R ^ 3 * (Real.log (6 * C₁) + β + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ R := h3.le
    calc 6 * C₁ * R ^ β = Real.exp (Real.log (6 * C₁) + β * Real.log R) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.rpow_def_of_pos hRpos, mul_comm β]
      _ ≤ Real.exp (R / Real.log R ^ 2) := Real.exp_le_exp.mpr hlog_bound
  have hN_le : 3 * C₁ * R ^ (β - 1) + 3 ≤ 6 * C₁ * R ^ β := by
    have hRge1 : 1 ≤ R := by linarith
    have h1 : R ^ (β - 1) ≤ R ^ β := Real.rpow_le_rpow_of_exponent_le hRge1 (by linarith)
    have h2 : 1 ≤ R ^ β := Real.one_le_rpow hRge1 (by linarith)
    nlinarith
  have hN_pos : 0 < 3 * C₁ * R ^ (β - 1) + 3 := by positivity
  have hN_ge1 : 1 ≤ 3 * C₁ * R ^ (β - 1) + 3 := by
    have : 0 ≤ 3 * C₁ * R ^ (β - 1) := by positivity
    linarith
  have hsqrt_le : (3 * C₁ * R ^ (β - 1) + 3) ^ (1 / 2 : ℝ) ≤ Real.exp (R / Real.log R ^ 2) := by
    have h1 : (3 * C₁ * R ^ (β - 1) + 3) ^ (1 / 2 : ℝ) ≤ (3 * C₁ * R ^ (β - 1) + 3) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact h1.trans (hN_le.trans hpoly_le)
  have hinv : Real.exp (-(R / Real.log R ^ 2)) ≤ (3 * C₁ * R ^ (β - 1) + 3) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (by positivity) hsqrt_le
  calc Real.exp (-((2 * C₂W + 1) * R / Real.log R ^ 2))
      = Real.exp (-(R / Real.log R ^ 2)) * Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ (3 * C₁ * R ^ (β - 1) + 3) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) :=
        mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _)

end Rank2WallBC.Thm11Assembly
