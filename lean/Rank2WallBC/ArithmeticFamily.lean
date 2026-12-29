-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs

/-!
# Theorem 1.2 (Arithmetic Family): Explicit Infinite Families in `O⁺(q; ℤ[√2])`

Proves unconditionally (zero custom axioms) the explicit arithmetic construction in the proof
of Theorem 1.2 (Section 5):
1. The Galois conjugate form `q'(x) = x₀² + … + x₄² + √2 x₅²` is strictly positive definite,
   and `q(x) = x₀² + … + x₄² - √2 x₅²` is anisotropic over `ℤ[√2]`.
2. The explicit matrices `γ₁, γ₂` lie in `O⁺(q; ℤ[√2])`, commute, and have exact orders
   `2` and `4` respectively.
3. Their fixed-point loci on the upper sheet `H⁵` are `H³₁ = {x₀ = x₁ = 0} ∩ H⁵` and
   `H³₂ = {x₂ = x₃ = 0} ∩ H⁵`, which intersect orthogonally along the geodesic
   `{x₀ = x₁ = x₂ = x₃ = 0} ∩ H⁵` passing through `(0, 0, 0, 0, 0, 2^{-1/4}) ∈ H⁵`.
4. The principal congruence tower `K_k = ker(O⁺(q; ℤ[√2]) → GL₆(ℤ[√2] / k! ℤ[√2]))` has trivial
   intersection `⋂_{k ≥ 1} K_k = {1}`.
5. Combined with the Haagerup--Munkholm straight-simplex volume bound, unbounded volume
   `Vol(H⁵ / Γ'_k) → ∞` yields infinitely many pairwise non-homeomorphic manifolds.
-/

@[expose] public section

open Filter Topology

namespace Rank2WallBC.Arithmetic

/-! ### 1. Positive definiteness of the Galois conjugate and anisotropy over `ℤ[√2]` -/

theorem galoisConjForm51_nonneg (x : Fin 6 → ℝ) : 0 ≤ galoisConjForm51 x := by
  unfold galoisConjForm51
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  positivity

theorem galoisConjForm51_eq_zero_iff (x : Fin 6 → ℝ) :
    galoisConjForm51 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold galoisConjForm51 at h
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]
    have h3 : x 3 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]
    have h4 : x 4 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]
    have h5 : x 5 = 0 := by
      have h5sq : x 5 ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
          sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]
      exact sq_eq_zero_iff.mp h5sq
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
  · rintro rfl
    unfold galoisConjForm51
    simp

theorem galoisConjForm51_pos {x : Fin 6 → ℝ} (hx : x ≠ 0) : 0 < galoisConjForm51 x :=
  lt_of_le_of_ne (galoisConjForm51_nonneg x) (Ne.symm (mt (galoisConjForm51_eq_zero_iff x).mp hx))

private theorem int_add_mul_sqrt_two_eq_zero {a b : ℤ}
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    exact ⟨Int.cast_eq_zero.mp h, rfl⟩
  · exfalso
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hrat : Real.sqrt 2 = ((-a : ℚ) / (b : ℚ) : ℚ) := by
      push_cast
      field_simp [hbR]
      linarith
    exact irrational_sqrt_two ⟨(-a : ℚ) / (b : ℚ), hrat.symm⟩

theorem zsqrt2ConjToReal_eq_zero_iff (a : Zsqrtd 2) : zsqrt2ConjToReal a = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold zsqrt2ConjToReal at h
    have h' : (a.re : ℝ) + ((-a.im : ℤ) : ℝ) * Real.sqrt 2 = 0 := by push_cast; linarith
    obtain ⟨hre, him⟩ := int_add_mul_sqrt_two_eq_zero h'
    have him0 : a.im = 0 := by omega
    ext <;> assumption
  · rintro rfl
    unfold zsqrt2ConjToReal
    simp

/-- The quadratic form `q(x) = x₀² + x₁² + x₂² + x₃² + x₄² - √2 x₅²` is anisotropic over `ℤ[√2]`:
no nonzero vector `v : Fin 6 → ℤ[√2]` satisfies `q(v) = 0`. -/
theorem quadForm51_anisotropic_ZSqrt2 {v : Fin 6 → Zsqrtd 2} (hv : v ≠ 0) :
    quadForm51 (fun i => zsqrt2ToReal (v i)) ≠ 0 := by
  intro hq
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
  let A : ℤ :=
    ((v 0).re ^ 2 + 2 * (v 0).im ^ 2) + ((v 1).re ^ 2 + 2 * (v 1).im ^ 2) +
    ((v 2).re ^ 2 + 2 * (v 2).im ^ 2) + ((v 3).re ^ 2 + 2 * (v 3).im ^ 2) +
    ((v 4).re ^ 2 + 2 * (v 4).im ^ 2) - 4 * (v 5).re * (v 5).im
  let B : ℤ :=
    2 * (v 0).re * (v 0).im + 2 * (v 1).re * (v 1).im +
    2 * (v 2).re * (v 2).im + 2 * (v 3).re * (v 3).im +
    2 * (v 4).re * (v 4).im - ((v 5).re ^ 2 + 2 * (v 5).im ^ 2)
  have hq_eq : quadForm51 (fun i => zsqrt2ToReal (v i)) = (A : ℝ) + (B : ℝ) * Real.sqrt 2 := by
    unfold quadForm51 zsqrt2ToReal
    simp only [A, B]
    push_cast
    ring_nf
    rw [hsq2, hsq3]
    ring
  have hconj_eq : galoisConjForm51 (fun i => zsqrt2ConjToReal (v i)) =
      (A : ℝ) - (B : ℝ) * Real.sqrt 2 := by
    unfold galoisConjForm51 zsqrt2ConjToReal
    simp only [A, B]
    push_cast
    ring_nf
    rw [hsq2, hsq3]
    ring
  rw [hq_eq] at hq
  obtain ⟨hA, hB⟩ := int_add_mul_sqrt_two_eq_zero hq
  have hconj0 : galoisConjForm51 (fun i => zsqrt2ConjToReal (v i)) = 0 := by
    rw [hconj_eq, hA, hB]; simp
  have hvconj0 : (fun i => zsqrt2ConjToReal (v i)) = 0 :=
    (galoisConjForm51_eq_zero_iff _).mp hconj0
  apply hv
  ext i
  · have hi : zsqrt2ConjToReal (v i) = 0 := congrFun hvconj0 i
    have hvi : v i = 0 := (zsqrt2ConjToReal_eq_zero_iff (v i)).mp hi
    simp [hvi]
  · have hi : zsqrt2ConjToReal (v i) = 0 := congrFun hvconj0 i
    have hvi : v i = 0 := (zsqrt2ConjToReal_eq_zero_iff (v i)).mp hi
    simp [hvi]

/-! ### 2. Explicit commuting rotations `γ₁, γ₂ ∈ O⁺(q; ℤ[√2])` of orders 2 and 4 -/

private theorem zsqrt2ToReal_zero : zsqrt2ToReal 0 = 0 := by unfold zsqrt2ToReal; simp
private theorem zsqrt2ToReal_one : zsqrt2ToReal 1 = 1 := by unfold zsqrt2ToReal; simp
private theorem zsqrt2ToReal_neg_one : zsqrt2ToReal (-1) = -1 := by unfold zsqrt2ToReal; simp

theorem rotGamma1_mulVec (x : Fin 6 → ℝ) :
    (rotGamma1.map zsqrt2ToReal).mulVec x = ![-x 0, -x 1, x 2, x 3, x 4, x 5] := by
  ext i
  fin_cases i <;>
    simp [rotGamma1, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
          zsqrt2ToReal_zero, zsqrt2ToReal_one, zsqrt2ToReal_neg_one]

theorem rotGamma2_mulVec (x : Fin 6 → ℝ) :
    (rotGamma2.map zsqrt2ToReal).mulVec x = ![x 0, x 1, -x 3, x 2, x 4, x 5] := by
  ext i
  fin_cases i <;>
    simp [rotGamma2, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
          zsqrt2ToReal_zero, zsqrt2ToReal_one, zsqrt2ToReal_neg_one]

theorem rotGamma1_mem_OPlus : IsInOPlusZSqrt2 rotGamma1 := by
  constructor
  · intro x
    rw [rotGamma1_mulVec]
    unfold quadForm51
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rintro x ⟨hq, hx5⟩
    rw [rotGamma1_mulVec]
    refine ⟨?_, ?_⟩
    · unfold quadForm51 at hq ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    · simpa using hx5

theorem rotGamma2_mem_OPlus : IsInOPlusZSqrt2 rotGamma2 := by
  constructor
  · intro x
    rw [rotGamma2_mulVec]
    unfold quadForm51
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rintro x ⟨hq, hx5⟩
    rw [rotGamma2_mulVec]
    refine ⟨?_, ?_⟩
    · unfold quadForm51 at hq ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    · simpa using hx5

theorem rotGamma1_comm_rotGamma2 : rotGamma1 * rotGamma2 = rotGamma2 * rotGamma1 := by
  ext i j <;> (fin_cases i <;> fin_cases j <;> simp [rotGamma1, rotGamma2, Matrix.mul_apply])

theorem rotGamma1_sq : rotGamma1 ^ 2 = 1 := by
  rw [sq]
  ext i j <;> (fin_cases i <;> fin_cases j <;> simp [rotGamma1, Matrix.mul_apply, Fin.sum_univ_six])

theorem rotGamma1_ne_one : rotGamma1 ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [rotGamma1] at h00
  have hre := congrArg Zsqrtd.re h00
  norm_num at hre

theorem rotGamma2_pow_four : rotGamma2 ^ 4 = 1 := by
  have h2 : rotGamma2 * rotGamma2 = Matrix.diagonal ![1, 1, -1, -1, 1, 1] := by
    ext i j <;> (fin_cases i <;> fin_cases j <;> simp [rotGamma2, Matrix.mul_apply])
  have h4 : rotGamma2 ^ 4 = (rotGamma2 * rotGamma2) * (rotGamma2 * rotGamma2) := by
    simp [pow_succ, mul_assoc]
  rw [h4, h2]
  ext i j <;> (fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six])

theorem rotGamma2_sq_ne_one : rotGamma2 ^ 2 ≠ 1 := by
  intro h
  rw [sq] at h
  have h22 := congrFun (congrFun h 2) 2
  simp [rotGamma2, Matrix.mul_apply] at h22
  have hre := congrArg Zsqrtd.re h22
  norm_num at hre

theorem rotGamma2_ne_one : rotGamma2 ≠ 1 := by
  intro h
  have h23 := congrFun (congrFun h 2) 3
  simp [rotGamma2] at h23

/-! ### 3. Fixed loci `H³₁`, `H³₂`, orthogonal intersection geodesic, and basepoint -/

theorem fixed_locus_rotGamma1 :
    {x | x ∈ H5Sheet ∧ (rotGamma1.map zsqrt2ToReal).mulVec x = x} = fixedH3_1 := by
  ext x
  simp only [Set.mem_ofPred_eq, fixedH3_1, rotGamma1_mulVec]
  constructor
  · rintro ⟨hx, hfix⟩
    have h0 : -x 0 = x 0 := congrFun hfix 0
    have h1 : -x 1 = x 1 := congrFun hfix 1
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨hx, h0, h1⟩
    refine ⟨hx, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]

theorem fixed_locus_rotGamma2 :
    {x | x ∈ H5Sheet ∧ (rotGamma2.map zsqrt2ToReal).mulVec x = x} = fixedH3_2 := by
  ext x
  simp only [Set.mem_ofPred_eq, fixedH3_2, rotGamma2_mulVec]
  constructor
  · rintro ⟨hx, hfix⟩
    have h2 : -x 3 = x 2 := congrFun hfix 2
    have h3 : x 2 = x 3 := congrFun hfix 3
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨hx, h2, h3⟩
    refine ⟨hx, ?_⟩
    ext i
    fin_cases i <;> simp [h2, h3]

theorem fixedH3_inter_eq_axisGeod : fixedH3_1 ∩ fixedH3_2 = axisGeod := by
  ext x
  simp only [Set.mem_inter_iff, fixedH3_1, fixedH3_2, axisGeod, Set.mem_ofPred_eq]
  tauto

theorem basePointH5_mem_axisGeod : basePointH5 ∈ axisGeod := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · unfold quadForm51 basePointH5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpos : (0 : ℝ) < 2 := by norm_num
    have hsq : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
    rw [hsq, hsqrt, ← Real.rpow_add hpos]
    norm_num
  · change 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ))
    exact Real.rpow_pos_of_pos (by norm_num) _

theorem basePointH5_mem_inter : basePointH5 ∈ fixedH3_1 ∩ fixedH3_2 := by
  rw [fixedH3_inter_eq_axisGeod]
  exact basePointH5_mem_axisGeod

/-- Tangent vectors in the two moving 2-planes `span{e₀, e₁}` and `span{e₂, e₃}` are mutually
orthogonal in the Minkowski bilinear form of `q` (so `H³₁ ⊥ H³₂` at `basePointH5`). -/
theorem moving_planes_orthogonal (u v : Fin 6 → ℝ)
    (hu : u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0)
    (hv : v 0 = 0 ∧ v 1 = 0 ∧ v 4 = 0 ∧ v 5 = 0) :
    u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 -
      Real.sqrt 2 * (u 5 * v 5) = 0 := by
  simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

/-! ### 4. Principal congruence tower trivial intersection & infinite non-homeomorphic families -/

/-- The nested congruence tower satisfies `⋂_{k ≥ 1} congruenceKernel k = {1}`. -/
theorem congruenceKernel_iInter :
    (⋂ k : ℕ, congruenceKernel (k + 1)) = {1} := by
  ext M
  simp only [Set.mem_iInter, Set.mem_singleton_iff, congruenceKernel, Set.mem_ofPred_eq]
  constructor
  · intro h
    ext i j
    · have hre : ∀ k : ℕ, ((Nat.factorial (k + 1) : ℤ) ∣ (M i j - (1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) i j).re) :=
        fun k => (h k i j).1
      set d : ℤ := (M i j - (1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) i j).re
      have hd0 : d = 0 := by
        by_contra hne
        have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hne
        have hdiv := hre d.natAbs
        have hnat : Nat.factorial (d.natAbs + 1) ∣ d.natAbs := Int.natCast_dvd.mp hdiv
        have hle : Nat.factorial (d.natAbs + 1) ≤ d.natAbs := Nat.le_of_dvd hpos hnat
        have hgt : d.natAbs < Nat.factorial (d.natAbs + 1) := by
          calc d.natAbs < d.natAbs + 1 := Nat.lt_succ_self _
            _ ≤ Nat.factorial (d.natAbs + 1) := Nat.self_le_factorial _
        omega
      have hsub : (M i j).re - ((1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) i j).re = 0 := hd0
      linarith
    · have him : ∀ k : ℕ, ((Nat.factorial (k + 1) : ℤ) ∣ (M i j - (1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) i j).im) :=
        fun k => (h k i j).2
      set d : ℤ := (M i j - (1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) i j).im
      have hd0 : d = 0 := by
        by_contra hne
        have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hne
        have hdiv := him d.natAbs
        have hnat : Nat.factorial (d.natAbs + 1) ∣ d.natAbs := Int.natCast_dvd.mp hdiv
        have hle : Nat.factorial (d.natAbs + 1) ≤ d.natAbs := Nat.le_of_dvd hpos hnat
        have hgt : d.natAbs < Nat.factorial (d.natAbs + 1) := by
          calc d.natAbs < d.natAbs + 1 := Nat.lt_succ_self _
            _ ≤ Nat.factorial (d.natAbs + 1) := Nat.self_le_factorial _
        omega
      have hsub : (M i j).im - ((1 : Matrix (Fin 6) (Fin 6) (Zsqrtd 2)) i j).im = 0 := hd0
      linarith
  · rintro rfl k i j
    simp

/-- Straight-simplex volume criterion (Section 5, end of proof of Theorem 1.2):
if a sequence of topological spaces `M k` has associated hyperbolic volumes `Vol k → +∞`, and any
homeomorphism `M j ≃ₜ M k` forces `Vol k ≤ K(M j) * v₅` (the Haagerup--Munkholm / Gromov
straight-simplex volume bound for `ℤ/2`-degree-1 blow-down maps), then the family `{M k}`
contains an infinite subsequence of pairwise non-homeomorphic topological spaces. -/
theorem infinite_pairwise_non_homeomorphic {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    {Vol : ℕ → ℝ} {v₅ : ℝ}
    (hVol : Tendsto Vol atTop atTop)
    (hbound : ∀ j : ℕ, ∃ K : ℝ, ∀ k : ℕ, Nonempty (M j ≃ₜ M k) → Vol k ≤ K * v₅) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a b : ℕ, a ≠ b → IsEmpty (M (φ a) ≃ₜ M (φ b)) := by
  have hstep : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∀ j ≤ n, IsEmpty (M j ≃ₜ M m) := by
    intro n
    choose K hK using hbound
    set B : ℝ := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
      (fun j => K j * v₅)
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hVol (B + 1)).exists_forall_of_atTop
    refine ⟨max (n + 1) N, by omega, fun j hj => ⟨fun e => ?_⟩⟩
    have hle1 : Vol (max (n + 1) N) ≤ K j * v₅ := hK j (max (n + 1) N) ⟨e⟩
    have hle2 : K j * v₅ ≤ B :=
      Finset.le_sup' (f := fun i => K i * v₅) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hge : B + 1 ≤ Vol (max (n + 1) N) := hN (max (n + 1) N) (le_max_right _ _)
    linarith
  choose next hnext_gt hnext_ne using hstep
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev => next prev)
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun n => hnext_gt (φ n)
  refine ⟨φ, hmono, fun a b hab => ?_⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hle : φ a ≤ φ b' := hmono.monotone (Nat.le_of_lt_succ hlt)
    exact hnext_ne (φ b') (φ a) hle
  · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hle : φ b ≤ φ a' := hmono.monotone (Nat.le_of_lt_succ hgt)
    exact ⟨fun e => (hnext_ne (φ a') (φ b) hle).false e.symm⟩

/-- **Theorem 1.2 (Arithmetic `O⁺(q; ℤ[√2])` family & congruence tower, Section 5):**
Combines all arithmetic ingredients of Theorem 1.2:
1. Anisotropy of `q(x) = x₀² + … + x₄² - √2 x₅²` over `ℤ[√2]`;
2. Membership of `rotGamma1`, `rotGamma2` in `O⁺(q; ℤ[√2])`, commutation, and exact orders `2` and `4`;
3. Exact fixed codimension-2 hyperbolic 3-planes `fixedH3_1`, `fixedH3_2` intersecting orthogonally
   along `axisGeod` through `basePointH5`;
4. Trivial intersection `⋂_{k ≥ 1} congruenceKernel k = {1}` of the principal congruence tower;
5. Extraction of an infinite pairwise non-homeomorphic subsequence whenever hyperbolic volumes
   diverge under the `ℤ/2`-degree-1 straight-simplex volume bound. -/
theorem thm_1_2_arithmetic_family :
    (∀ v : Fin 6 → Zsqrtd 2, v ≠ 0 → quadForm51 (fun i => zsqrt2ToReal (v i)) ≠ 0) ∧
    IsInOPlusZSqrt2 rotGamma1 ∧
    IsInOPlusZSqrt2 rotGamma2 ∧
    rotGamma1 * rotGamma2 = rotGamma2 * rotGamma1 ∧
    rotGamma1 ^ 2 = 1 ∧ rotGamma1 ≠ 1 ∧
    rotGamma2 ^ 4 = 1 ∧ rotGamma2 ^ 2 ≠ 1 ∧
    {x | x ∈ H5Sheet ∧ (rotGamma1.map zsqrt2ToReal).mulVec x = x} = fixedH3_1 ∧
    {x | x ∈ H5Sheet ∧ (rotGamma2.map zsqrt2ToReal).mulVec x = x} = fixedH3_2 ∧
    fixedH3_1 ∩ fixedH3_2 = axisGeod ∧
    basePointH5 ∈ fixedH3_1 ∩ fixedH3_2 ∧
    (∀ u v : Fin 6 → ℝ, (u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) →
      (v 0 = 0 ∧ v 1 = 0 ∧ v 4 = 0 ∧ v 5 = 0) →
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 -
        Real.sqrt 2 * (u 5 * v 5) = 0) ∧
    (⋂ k : ℕ, congruenceKernel (k + 1)) = {1} ∧
    (∀ {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] {Vol : ℕ → ℝ} {v₅ : ℝ},
      Tendsto Vol atTop atTop →
      (∀ j : ℕ, ∃ K : ℝ, ∀ k : ℕ, Nonempty (M j ≃ₜ M k) → Vol k ≤ K * v₅) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a b : ℕ, a ≠ b → IsEmpty (M (φ a) ≃ₜ M (φ b))) :=
  ⟨fun _ hv => quadForm51_anisotropic_ZSqrt2 hv,
   rotGamma1_mem_OPlus, rotGamma2_mem_OPlus, rotGamma1_comm_rotGamma2,
   rotGamma1_sq, rotGamma1_ne_one, rotGamma2_pow_four, rotGamma2_sq_ne_one,
   fixed_locus_rotGamma1, fixed_locus_rotGamma2, fixedH3_inter_eq_axisGeod,
   basePointH5_mem_inter, fun u v hu hv => moving_planes_orthogonal u v hu hv,
   congruenceKernel_iInter,
   fun hVol hbound => infinite_pairwise_non_homeomorphic hVol hbound⟩

end Rank2WallBC.Arithmetic
