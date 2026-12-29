-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs

/-!
# Section 2 `CAT(0)` Sandwich Lemma Corollary & Section 3 Structural Lemmas

Proves unconditionally from `IsCAT0`:
1. Stewart's inequality, geodesic fractions, uniqueness, and convexity of distances in `CAT(0)`
   spaces.
2. Existence, uniqueness, squared-distance contraction, and `1`-Lipschitzness of nearest-point
   projection `projConvex` onto any nonempty closed geodesically convex subset `C` of a complete
   `CAT(0)` space (Bridson--Haefliger Proposition II.2.4, proved from scratch here).
3. **Section 2 Constant-Distance Sandwich Lemma Corollary (`cat0_constant_dist_isometry`):**
   if `C₁, C₂` are nonempty closed convex subsets of a complete `CAT(0)` space `X` with
   `d(x, C₂) = d` for all `x ∈ C₁`, then `π_{C₂}|_{C₁} : C₁ → C₂` is an isometric embedding onto
   a closed convex subset `C'₂ ⊆ C₂` at mutual constant distance `d` from `C₁`, preserving all
   geodesic segments.
4. **Proposition 3.1(3) separation positivity (`prop_3_1_3_positivity`):**
   under a geometric action `Γ ↷ X` and a locally finite `Γ`-invariant family `W` of closed
   subsets, both `d_min^{disj}(W) > 0` and `ε₀ > 0` hold strictly.
5. **Proposition 3.1(3) orthogonal normals & Proposition 3.2(2)--(3) algebraic obstructions:**
   linear independence of 3 pairwise orthogonal unit normals in `ℝ⁵` (ruling out co-axial triple
   intersections), `dim(E₁ ∩ E₂) ≥ 1` for 2-planes in `ℝ³`, and impossibility of embedding
   `F₂ × ℤ` into a solvable group (ruling out Seifert-fibered JSJ pieces over hyperbolic
   2-orbifolds).
-/

@[expose] public section

open Filter Topology

namespace Rank2WallBC.CAT0

section BasicCAT0

variable {X : Type*} [MetricSpace X]

theorem mem_seg_of_isFraction {l : ℝ} {x y q : X} (hq : IsFraction l x y q) : q ∈ seg x y := by
  change dist x q + dist q y = dist x y
  rw [hq.1, hq.2]; ring

theorem isFraction_symm {l : ℝ} {x y q : X} (hq : IsFraction l x y q) :
    IsFraction (1 - l) y x q := by
  refine ⟨?_, ?_⟩
  · rw [dist_comm y q, dist_comm y x, hq.2]
  · rw [dist_comm q x, dist_comm y x, hq.1]; ring

/-- Stewart's inequality in a `CAT(0)` space. -/
theorem stewart (hX : IsCAT0 X) {x y q : X} {l : ℝ} (hq : IsFraction l x y q) (z : X) :
    dist z q ^ 2 ≤ (1 - l) * dist z x ^ 2 + l * dist z y ^ 2 - l * (1 - l) * dist x y ^ 2 := by
  have hcomp := hX.comparison z x y q (mem_seg_of_isFraction hq)
  obtain ⟨hq1, hq2⟩ := hq
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero] at hq1
    obtain rfl : x = y := dist_eq_zero.mp hzero.symm
    obtain rfl : x = q := dist_eq_zero.mp hq1
    rw [dist_self]
    exact le_of_eq (by ring)
  · rw [hq1, hq2] at hcomp
    refine le_of_mul_le_mul_left ?_ hpos
    calc dist x y * dist z q ^ 2 ≤ _ := hcomp
      _ = dist x y * ((1 - l) * dist z x ^ 2 + l * dist z y ^ 2 -
            l * (1 - l) * dist x y ^ 2) := by ring

theorem exists_fraction (hX : IsCAT0 X) (x y : X) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∃ q, IsFraction l x y q := by
  obtain ⟨c, hc0, hc1, hc⟩ := hX.geodesic x y
  have hdist : 0 ≤ dist x y := dist_nonneg
  have hle : l * dist x y ≤ dist x y := mul_le_of_le_one_left hdist h1
  have hmem : l * dist x y ∈ Set.Icc 0 (dist x y) := ⟨mul_nonneg h0 hdist, hle⟩
  refine ⟨c (l * dist x y), ?_, ?_⟩
  · have hleft := hc 0 ⟨le_rfl, hdist⟩ _ hmem
    rw [hc0, zero_sub, abs_neg, abs_of_nonneg hmem.1] at hleft
    exact hleft
  · have hright := hc _ hmem (dist x y) ⟨hdist, le_rfl⟩
    rw [hc1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hright
    rw [hright]; ring

theorem fraction_unique (hX : IsCAT0 X) {x y q q' : X} {l : ℝ}
    (hq : IsFraction l x y q) (hq' : IsFraction l x y q') : q = q' := by
  have hst := stewart hX hq q'
  rw [dist_comm q' x, hq'.1, hq'.2] at hst
  have hsq : dist q' q ^ 2 ≤ 0 := by
    calc dist q' q ^ 2 ≤ _ := hst
      _ = 0 := by ring
  have hzero : dist q' q = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.mp hzero).symm

theorem fraction_le (hX : IsCAT0 X) {p y y' q q' : X} {l : ℝ} (h0 : 0 ≤ l)
    (hq : IsFraction l p y q) (hq' : IsFraction l p y' q') : dist q q' ≤ l * dist y y' := by
  have hst := stewart hX hq q'
  have hst' := stewart hX hq' y
  rw [dist_comm q' p, hq'.1, dist_comm q' y, dist_comm q' q] at hst
  rw [dist_comm y p] at hst'
  have hmul := mul_le_mul_of_nonneg_left hst' h0
  refine le_of_sq_le_sq ?_ (mul_nonneg h0 dist_nonneg)
  linarith

theorem fraction_convex (hX : IsCAT0 X) {x y x' y' q q' : X} {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hq : IsFraction l x y q) (hq' : IsFraction l x' y' q') :
    dist q q' ≤ (1 - l) * dist x x' + l * dist y y' := by
  obtain ⟨m, hm⟩ := exists_fraction hX x y' h0 h1
  have hqm := fraction_le hX h0 hq hm
  have hmq := fraction_le hX (sub_nonneg.mpr h1) (isFraction_symm hm) (isFraction_symm hq')
  linarith [dist_triangle q m q']

/-! ### Nearest-point projection in complete `CAT(0)` spaces -/

/-- Squared-distance projection inequality: if `p` is a nearest point of a geodesically convex set
`C` to `x`, then `d(x, p)² + d(p, z)² ≤ d(x, z)²` for every `z ∈ C`. -/
theorem nearest_sq_add_le (hX : IsCAT0 X) {C : Set X} (hconv : GeodConvex C)
    {x p : X} (hp : IsNearest C x p) {z : X} (hz : z ∈ C) :
    dist x p ^ 2 + dist p z ^ 2 ≤ dist x z ^ 2 := by
  by_contra hlt
  push Not at hlt
  set δ := dist x p ^ 2 + dist p z ^ 2 - dist x z ^ 2
  have hδ : 0 < δ := by linarith
  rcases (dist_nonneg (x := p) (y := z)).eq_or_lt with h0 | hpos
  · have hpx : p = z := dist_eq_zero.mp h0.symm
    subst hpx; simp at hlt
  set l : ℝ := min (1 / 2) (δ / (2 * dist p z ^ 2))
  have hl_pos : 0 < l := lt_min (by norm_num) (by positivity)
  have hl_le1 : l ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hl_bound : l * dist p z ^ 2 ≤ δ / 2 := by
    have : l ≤ δ / (2 * dist p z ^ 2) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right this (sq_nonneg (dist p z))
    have hne : dist p z ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
    have hsimp : δ / (2 * dist p z ^ 2) * dist p z ^ 2 = δ / 2 := by field_simp [hne]
    linarith
  obtain ⟨q, hq⟩ := exists_fraction hX p z hl_pos.le hl_le1
  have hqC : q ∈ C := hconv p hp.1 z hz (mem_seg_of_isFraction hq)
  have hst := stewart hX hq x
  have hmin : dist x p ^ 2 ≤ dist x q ^ 2 := by
    have := hp.2 q hqC
    nlinarith [dist_nonneg (x := x) (y := p)]
  -- hst says: dist x q ^ 2 ≤ dist x p ^ 2 - l * δ + l^2 * dist p z ^ 2
  -- ≤ dist x p ^ 2 - l * (δ - l * dist p z ^ 2) ≤ dist x p ^ 2 - l * (δ / 2) < dist x p ^ 2
  have hcontra : dist x q ^ 2 < dist x p ^ 2 := by
    have h1 : l * (δ - l * dist p z ^ 2) ≥ l * (δ / 2) := by
      have : δ / 2 ≤ δ - l * dist p z ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left this hl_pos.le
    have h2 : 0 < l * (δ / 2) := mul_pos hl_pos (by linarith)
    nlinarith [hst]
  linarith

/-- Uniqueness of nearest point in a `CAT(0)` space. -/
theorem nearest_unique (hX : IsCAT0 X) {C : Set X} (hconv : GeodConvex C)
    {x p q : X} (hp : IsNearest C x p) (hq : IsNearest C x q) : p = q := by
  have h1 := nearest_sq_add_le hX hconv hp hq.1
  have h2 : dist x p = dist x q := le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)
  rw [h2] at h1
  have h3 : dist p q ^ 2 ≤ 0 := by linarith
  exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm h3 (sq_nonneg _)))

/-- Existence of nearest point onto a nonempty closed convex set in a complete `CAT(0)` space. -/
theorem exists_nearest [CompleteSpace X] (hX : IsCAT0 X) {C : Set X}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : GeodConvex C) (x : X) :
    ∃ p, IsNearest C x p := by
  set d := Metric.infDist x C
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have happrox : ∀ n : ℕ, ∃ c ∈ C, dist x c < d + 1 / ((n : ℝ) + 1) := fun n =>
    (Metric.infDist_lt_iff hne).mp (by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change d < d + 1 / ((n : ℝ) + 1)
      linarith)
  choose c hc_mem hc_lt using happrox
  have hcauchy : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * (d + 1) / ε ^ 2 + 4 / ε ^ 2)
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨mid, hmid⟩ := exists_fraction hX (c m) (c n) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmidC : mid ∈ C := hconv (c m) (hc_mem m) (c n) (hc_mem n) (mem_seg_of_isFraction hmid)
    have hd_le : d ≤ dist x mid := Metric.infDist_le_dist_of_mem hmidC
    have hst := stewart hX hmid x
    have hcm := hc_lt m
    have hcn := hc_lt n
    have h1m : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hm 1
    have h1n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hn 1
    set δ := 1 / ((N : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hcm' : dist x (c m) ≤ d + δ := (hcm.le).trans (by linarith)
    have hcn' : dist x (c n) ≤ d + δ := (hcn.le).trans (by linarith)
    have hsq : dist (c m) (c n) ^ 2 ≤ 4 * (2 * d * δ + δ ^ 2) := by
      have h1 : d ^ 2 ≤ dist x mid ^ 2 := by nlinarith
      have h2 : dist x (c m) ^ 2 ≤ (d + δ) ^ 2 := by nlinarith [dist_nonneg (x := x) (y := c m)]
      have h3 : dist x (c n) ^ 2 ≤ (d + δ) ^ 2 := by nlinarith [dist_nonneg (x := x) (y := c n)]
      nlinarith [hst]
    have hbound : 4 * (2 * d * δ + δ ^ 2) < ε ^ 2 := by
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith
      have hle : 4 * (2 * d * δ + δ ^ 2) ≤ (8 * d + 4) * δ := by nlinarith
      have hlt : (8 * d + 4) * δ < ε ^ 2 := by
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hgt : 8 * (d + 1) / ε ^ 2 + 4 / ε ^ 2 < (N : ℝ) + 1 := by linarith
        have hmul := mul_lt_mul_of_pos_right hgt (sq_pos_of_pos hε)
        have hsimp : (8 * (d + 1) / ε ^ 2 + 4 / ε ^ 2) * ε ^ 2 = 8 * (d + 1) + 4 := by
          field_simp [hε.ne']
        rw [hsimp] at hmul
        have : (8 * d + 4) < ((N : ℝ) + 1) * ε ^ 2 := by linarith
        rw [show (8 * d + 4) * δ = (8 * d + 4) / ((N : ℝ) + 1) by ring, div_lt_iff₀ hNpos]
        linarith
      linarith
    have hsq_lt : dist (c m) (c n) ^ 2 < ε ^ 2 := lt_of_le_of_lt hsq hbound
    nlinarith [dist_nonneg (x := c m) (y := c n)]
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp_mem : p ∈ C := hcl.mem_of_tendsto hp_lim (Eventually.of_forall hc_mem)
  refine ⟨p, hp_mem, fun z hz => ?_⟩
  have hdist_lim : Tendsto (fun n => dist x (c n)) atTop (𝓝 (dist x p)) :=
    (continuous_const.dist continuous_id).tendsto p |>.comp hp_lim
  have hbound_lim : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ) + 1)) atTop (𝓝 (d + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  rw [add_zero] at hbound_lim
  have hle_d : dist x p ≤ d :=
    le_of_tendsto_of_tendsto' hdist_lim hbound_lim fun n => (hc_lt n).le
  exact hle_d.trans (Metric.infDist_le_dist_of_mem hz)

/-- The 4-point inequality in any `CAT(0)` space:
`d(x, q)² + d(p, y)² ≤ d(x, p)² + d(q, y)² + d(p, q)² + d(x, y)²`. -/
theorem four_point_ineq (hX : IsCAT0 X) (x y p q : X) :
    dist x q ^ 2 + dist p y ^ 2 ≤ dist x p ^ 2 + dist q y ^ 2 + dist p q ^ 2 + dist x y ^ 2 := by
  obtain ⟨m, hm⟩ := exists_fraction hX p y (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 := stewart hX hm x
  have h2 := stewart hX hm q
  rw [dist_comm q p] at h2
  have htri : dist x q ^ 2 ≤ 2 * dist x m ^ 2 + 2 * dist q m ^ 2 := by
    have ht : dist x q ≤ dist x m + dist m q := dist_triangle x m q
    rw [dist_comm m q] at ht
    nlinarith [sq_nonneg (dist x m - dist q m), dist_nonneg (x := x) (y := q)]
  linarith

/-- Nearest-point projection onto a convex subset of a `CAT(0)` space is `1`-Lipschitz
(Bridson--Haefliger Proposition II.2.4). -/
theorem nearest_lipschitz (hX : IsCAT0 X) {C : Set X} (hconv : GeodConvex C)
    {x y p q : X} (hp : IsNearest C x p) (hq : IsNearest C y q) :
    dist p q ≤ dist x y := by
  have h1 := nearest_sq_add_le hX hconv hp hq.1
  have h2 := nearest_sq_add_le hX hconv hq hp.1
  rw [dist_comm q p] at h2
  have hsq : dist p q ^ 2 ≤ dist x y ^ 2 := by
    have h4' := four_point_ineq hX x y p q
    rw [dist_comm q y, dist_comm p y] at h4'
    linarith
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := x) (y := y)]

/-- **Section 2 Constant-Distance Sandwich Lemma Corollary (`cat0_constant_dist_isometry`):**
Let `C₁, C₂` be nonempty closed convex subsets of a complete `CAT(0)` space `X` such that
`d(x, C₂) = d` for every `x ∈ C₁`. Then the nearest-point projection `π : C₁ → C₂` exists
uniquely and:
1. `π` is an isometric embedding (`d(π x, π y) = d(x, y)` for all `x, y ∈ C₁`);
2. `π` maps every geodesic segment `[x, y]` in `C₁` onto `[π x, π y]` proportionally;
3. `C'₂ := π '' C₁ ⊆ C₂` is closed and geodesically convex in `X`, and every `x' ∈ C'₂` has
   distance `d` to `C₁`. -/
theorem cat0_constant_dist_isometry [CompleteSpace X] (hX : IsCAT0 X)
    {C₁ C₂ : Set X} {d : ℝ}
    (h1_ne : C₁.Nonempty) (h1_cl : IsClosed C₁) (h1_conv : GeodConvex C₁)
    (h2_ne : C₂.Nonempty) (h2_cl : IsClosed C₂) (h2_conv : GeodConvex C₂)
    (hconst : ∀ x ∈ C₁, Metric.infDist x C₂ = d) :
    ∃ π : X → X,
      (∀ x, IsNearest C₂ x (π x)) ∧
      (∀ x ∈ C₁, dist x (π x) = d) ∧
      (∀ x ∈ C₁, ∀ y ∈ C₁, dist (π x) (π y) = dist x y) ∧
      (∀ x ∈ C₁, ∀ y ∈ C₁, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ q,
        IsFraction l x y q → IsFraction l (π x) (π y) (π q)) ∧
      IsClosed (π '' C₁) ∧
      GeodConvex (π '' C₁) ∧
      (∀ x' ∈ π '' C₁, Metric.infDist x' C₁ = d) := by
  choose π hπ using fun x => exists_nearest hX h2_ne h2_cl h2_conv x
  have hdist_d : ∀ x ∈ C₁, dist x (π x) = d := by
    intro x hx
    rw [← hconst x hx]
    apply le_antisymm
    · exact (Metric.le_infDist h2_ne).mpr fun z hz => (hπ x).2 z hz
    · exact Metric.infDist_le_dist_of_mem (hπ x).1
  have hback : ∀ x ∈ C₁, IsNearest C₁ (π x) x := by
    intro x hx
    refine ⟨hx, fun z hz => ?_⟩
    rw [dist_comm (π x) x, hdist_d x hx, ← hconst z hz, dist_comm (π x) z]
    exact Metric.infDist_le_dist_of_mem (hπ x).1
  have hisom : ∀ x ∈ C₁, ∀ y ∈ C₁, dist (π x) (π y) = dist x y := by
    intro x hx y hy
    apply le_antisymm
    · exact nearest_lipschitz hX h2_conv (hπ x) (hπ y)
    · exact nearest_lipschitz hX h1_conv (hback x hx) (hback y hy)
  have hseg : ∀ x ∈ C₁, ∀ y ∈ C₁, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ q,
      IsFraction l x y q → IsFraction l (π x) (π y) (π q) := by
    intro x hx y hy l hl q hq
    have hqC₁ : q ∈ C₁ := h1_conv x hx y hy (mem_seg_of_isFraction hq)
    obtain ⟨q', hq'⟩ := exists_fraction hX (π x) (π y) hl.1 hl.2
    have hq'C₂ : q' ∈ C₂ := h2_conv (π x) (hπ x).1 (π y) (hπ y).1 (mem_seg_of_isFraction hq')
    have hconv_d : dist q q' ≤ d := by
      have hc := fraction_convex hX hl.1 hl.2 hq hq'
      rw [hdist_d x hx, hdist_d y hy] at hc
      linarith
    have hq'_near : IsNearest C₂ q q' := by
      refine ⟨hq'C₂, fun z hz => ?_⟩
      have hge : d ≤ dist q z := by rw [← hconst q hqC₁]; exact Metric.infDist_le_dist_of_mem hz
      exact hconv_d.trans hge
    have heq : q' = π q := nearest_unique hX h2_conv hq'_near (hπ q)
    rwa [← heq]
  have hcl_img : IsClosed (π '' C₁) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hy
    choose a ha_mem ha_eq using hu
    have hcauchy : CauchySeq a := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [← hisom (a m) (ha_mem m) (a n) (ha_mem n), ha_eq m, ha_eq n]
      exact hN m hm n hn
    obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have ha₀_mem : a₀ ∈ C₁ := h1_cl.mem_of_tendsto ha₀ (Eventually.of_forall ha_mem)
    have hπ_cont : Continuous π := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      exact ⟨ε, hε, fun w hw => (nearest_lipschitz hX h2_conv (hπ w) (hπ z)).trans_lt hw⟩
    have hlim : Tendsto (fun n => π (a n)) atTop (𝓝 (π a₀)) :=
      (hπ_cont.tendsto a₀).comp ha₀
    have hlim' : Tendsto u atTop (𝓝 (π a₀)) := by
      convert hlim using 1; ext n; exact (ha_eq n).symm
    have hy_eq : y = π a₀ := tendsto_nhds_unique hy hlim'
    exact ⟨a₀, ha₀_mem, hy_eq.symm⟩
  have hconv_img : GeodConvex (π '' C₁) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    rcases (dist_nonneg (x := π x) (y := π y)).eq_or_lt with h0 | hpos
    · have heq : π x = π y := dist_eq_zero.mp h0.symm
      have hzx : dist (π x) z = 0 := by
        change dist (π x) z + dist z (π y) = dist (π x) (π y) at hz
        rw [← h0] at hz
        linarith [dist_nonneg (x := π x) (y := z), dist_nonneg (x := z) (y := π y)]
      exact ⟨x, hx, dist_eq_zero.mp hzx⟩
    · set l := dist (π x) z / dist (π x) (π y)
      have hl0 : 0 ≤ l := div_nonneg dist_nonneg hpos.le
      have hl1 : l ≤ 1 := by
        rw [div_le_one hpos]
        change dist (π x) z + dist z (π y) = dist (π x) (π y) at hz
        linarith [dist_nonneg (x := z) (y := π y)]
      obtain ⟨q, hq⟩ := exists_fraction hX x y hl0 hl1
      have hqC₁ : q ∈ C₁ := h1_conv x hx y hy (mem_seg_of_isFraction hq)
      have hπq := hseg x hx y hy l ⟨hl0, hl1⟩ q hq
      have hz_frac : IsFraction l (π x) (π y) z := by
        change dist (π x) z + dist z (π y) = dist (π x) (π y) at hz
        refine ⟨?_, ?_⟩
        · simp [l, div_mul_cancel₀ _ hpos.ne']
        · simp only [l]; field_simp [hpos.ne']; linarith
      have heq : z = π q := fraction_unique hX hz_frac hπq
      exact ⟨q, hqC₁, heq.symm⟩
  have hmutual : ∀ x' ∈ π '' C₁, Metric.infDist x' C₁ = d := by
    rintro _ ⟨x, hx, rfl⟩
    apply le_antisymm
    · calc Metric.infDist (π x) C₁ ≤ dist (π x) x := Metric.infDist_le_dist_of_mem hx
        _ = d := by rw [dist_comm, hdist_d x hx]
    · exact (Metric.le_infDist h1_ne).mpr fun z hz => by
        rw [← hdist_d x hx, dist_comm x (π x)]; exact (hback x hx).2 z hz
  exact ⟨π, hπ, hdist_d, hisom, hseg, hcl_img, hconv_img, hmutual⟩

end BasicCAT0

/-! ### Proposition 3.1(3): Separation positivity (`d_min^{disj} > 0` and `ε₀ > 0`) -/

section SeparationPositivity

/-- Infimum distance between two subsets `A, B ⊆ X`. -/
noncomputable def setDist {X : Type*} [MetricSpace X] (A B : Set X) : ℝ :=
  ⨅ a : A, Metric.infDist (a : X) B

/-- **Proposition 3.1(3) (Separation positivity):**
In a proper metric space `X` with a cocompact isometric action `Γ ↷ X` and a locally finite
`Γ`-invariant family `W` of closed subsets, there exists `δ > 0` separating every pair of
disjoint members of `W` (`∀ W₁ ∈ W, ∀ W₂ ∈ W, Disjoint W₁ W₂ → ∀ x ∈ W₁, ∀ y ∈ W₂, δ ≤ dist x y`)
and every crossing pair from a disjoint third member (`∀ W₁ W₂ W₃ ∈ W, Disjoint (W₁ ∩ W₂) W₃ →
∀ x ∈ W₁ ∩ W₂, ∀ y ∈ W₃, δ ≤ dist x y`). -/
theorem prop_3_1_3_positivity {X Γ : Type*} [MetricSpace X] [ProperSpace X]
    [Group Γ] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (W : Set (Set X)) (hclosed : ∀ w ∈ W, IsClosed w)
    (hinv : ∀ g : Γ, ∀ w ∈ W, (fun x => g • x) '' w ∈ W)
    (hloc : ∀ K : Set X, IsCompact K → {w ∈ W | (K ∩ w).Nonempty}.Finite) :
    (∃ δ > 0, ∀ w₁ ∈ W, ∀ w₂ ∈ W, Disjoint w₁ w₂ → ∀ x ∈ w₁, ∀ y ∈ w₂, δ ≤ dist x y) ∧
    (∃ ε₀ > 0, ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ w₃ ∈ W, Disjoint (w₁ ∩ w₂) w₃ →
      ∀ x ∈ w₁ ∩ w₂, ∀ y ∈ w₃, ε₀ ≤ dist x y) := by
  classical
  obtain ⟨K₀, hK₀_comp, hK₀_cov⟩ := hact.cocompact
  -- The closed 1-neighborhood K₁ = cthickening 1 K₀ is compact in a ProperSpace
  have hK₁_comp : IsCompact (Metric.cthickening 1 K₀) := hK₀_comp.cthickening
  have hfin₁ : {w ∈ W | (Metric.cthickening 1 K₀ ∩ w).Nonempty}.Finite := hloc _ hK₁_comp
  have hpair_pos : ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ∃ c > 0, ∀ x ∈ K₀ ∩ A, ∀ y ∈ Metric.cthickening 1 K₀ ∩ B, c ≤ dist x y := by
    intro A B hA hB hdisj
    by_cases hneA : (K₀ ∩ A).Nonempty
    · by_cases hneB : (Metric.cthickening 1 K₀ ∩ B).Nonempty
      · have hcompA : IsCompact (K₀ ∩ A) := hK₀_comp.inter_right hA
        have hcompB : IsCompact (Metric.cthickening 1 K₀ ∩ B) := hK₁_comp.inter_right hB
        have hcompP : IsCompact ((K₀ ∩ A) ×ˢ (Metric.cthickening 1 K₀ ∩ B)) := hcompA.prod hcompB
        obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
          hcompP.exists_isMinOn (hneA.prod hneB)
            (continuous_fst.dist continuous_snd).continuousOn
        have hne : x₀ ≠ y₀ := fun h => Set.disjoint_left.mp hdisj hx₀.2 (h ▸ hy₀.2)
        refine ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy => ?_⟩
        exact hmin (Set.mk_mem_prod hx hy)
      · refine ⟨1, zero_lt_one, fun x _ y hy => absurd ⟨y, hy⟩ hneB⟩
    · refine ⟨1, zero_lt_one, fun x hx _ _ => absurd ⟨x, hx⟩ hneA⟩
  constructor
  · -- First part: disjoint pairs
    let S := hfin₁.toFinset
    let P := (S ×ˢ S).filter fun p => Disjoint p.1 p.2
    have hc : ∀ p ∈ P, ∃ c > 0, ∀ x ∈ K₀ ∩ p.1, ∀ y ∈ Metric.cthickening 1 K₀ ∩ p.2, c ≤ dist x y := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, S, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp
      exact hpair_pos p.1 p.2 (hclosed p.1 hp.1.1.1) (hclosed p.2 hp.1.2.1) hp.2
    choose f hf_pos hf_le using hc
    let vals : Finset ℝ := insert 1 (P.attach.image fun p => f p.1 p.2)
    have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    refine ⟨vals.min' hvals_ne, ?_, ?_⟩
    · show 0 < vals.min' hvals_ne
      rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact zero_lt_one
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv'
        exact hf_pos p.1 p.2
    · intro w₁ hw₁ w₂ hw₂ hdisj x hx y hy
      obtain ⟨g, k, hk, hxk⟩ := hK₀_cov x
      -- Translate by g⁻¹ so g⁻¹ • x = k ∈ K₀
      set w₁' := (fun z => g⁻¹ • z) '' w₁
      set w₂' := (fun z => g⁻¹ • z) '' w₂
      have hw₁' : w₁' ∈ W := hinv g⁻¹ w₁ hw₁
      have hw₂' : w₂' ∈ W := hinv g⁻¹ w₂ hw₂
      have hk_w₁' : k ∈ w₁' := ⟨x, hx, by simp [hxk]⟩
      have hgy_w₂' : g⁻¹ • y ∈ w₂' := ⟨y, hy, rfl⟩
      have hdist_eq : dist x y = dist k (g⁻¹ • y) := by
        have := hact.isometric g⁻¹ x y
        simpa [hxk] using this.symm
      rw [hdist_eq]
      by_cases hlt1 : dist k (g⁻¹ • y) ≤ 1
      · have hk_K₁ : k ∈ Metric.cthickening 1 K₀ :=
          Metric.mem_cthickening_iff.mpr (by
            calc Metric.infEDist k K₀ ≤ edist k k := Metric.infEDist_le_edist_of_mem hk
              _ = 0 := edist_self k
              _ ≤ ENNReal.ofReal 1 := zero_le)
        have hgy_K₁ : g⁻¹ • y ∈ Metric.cthickening 1 K₀ := by
          rw [Metric.mem_cthickening_iff]
          calc Metric.infEDist (g⁻¹ • y) K₀ ≤ edist (g⁻¹ • y) k := Metric.infEDist_le_edist_of_mem hk
            _ = ENNReal.ofReal (dist (g⁻¹ • y) k) := edist_dist _ _
            _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by rwa [dist_comm])
        have hw₁'_S : w₁' ∈ S := hfin₁.mem_toFinset.mpr ⟨hw₁', ⟨k, hk_K₁, hk_w₁'⟩⟩
        have hw₂'_S : w₂' ∈ S := hfin₁.mem_toFinset.mpr ⟨hw₂', ⟨g⁻¹ • y, hgy_K₁, hgy_w₂'⟩⟩
        have hdisj' : Disjoint w₁' w₂' := by
          rw [Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
          have hab' : a = b := by
            have := congrArg (fun z => g • z) hab
            simpa using this.symm
          exact Set.disjoint_left.mp hdisj ha (hab' ▸ hb)
        have hpP : (w₁', w₂') ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁'_S, hw₂'_S⟩, hdisj'⟩
        have hmin_le : vals.min' hvals_ne ≤ f (w₁', w₂') hpP :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨(w₁', w₂'), hpP⟩, Finset.mem_attach _ _, rfl⟩))
        exact hmin_le.trans (hf_le (w₁', w₂') hpP k ⟨hk, hk_w₁'⟩ (g⁻¹ • y) ⟨hgy_K₁, hgy_w₂'⟩)
      · have hmin_le1 : vals.min' hvals_ne ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
        linarith
  · -- Second part: triples (w₁ ∩ w₂, w₃)
    let S := hfin₁.toFinset
    let T := ((S ×ˢ S) ×ˢ S).filter fun t => Disjoint (t.1.1 ∩ t.1.2) t.2
    have hc : ∀ t ∈ T, ∃ c > 0, ∀ x ∈ K₀ ∩ (t.1.1 ∩ t.1.2),
        ∀ y ∈ Metric.cthickening 1 K₀ ∩ t.2, c ≤ dist x y := by
      intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_product, S, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at ht
      exact hpair_pos (t.1.1 ∩ t.1.2) t.2
        ((hclosed t.1.1 ht.1.1.1.1).inter (hclosed t.1.2 ht.1.1.2.1))
        (hclosed t.2 ht.1.2.1) ht.2
    choose f hf_pos hf_le using hc
    let vals : Finset ℝ := insert 1 (T.attach.image fun t => f t.1 t.2)
    have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    refine ⟨vals.min' hvals_ne, ?_, ?_⟩
    · show 0 < vals.min' hvals_ne
      rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact zero_lt_one
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv'
        exact hf_pos t.1 t.2
    · intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hdisj x hx y hy
      obtain ⟨g, k, hk, hxk⟩ := hK₀_cov x
      set w₁' := (fun z => g⁻¹ • z) '' w₁
      set w₂' := (fun z => g⁻¹ • z) '' w₂
      set w₃' := (fun z => g⁻¹ • z) '' w₃
      have hw₁' : w₁' ∈ W := hinv g⁻¹ w₁ hw₁
      have hw₂' : w₂' ∈ W := hinv g⁻¹ w₂ hw₂
      have hw₃' : w₃' ∈ W := hinv g⁻¹ w₃ hw₃
      have hk_w₁' : k ∈ w₁' := ⟨x, hx.1, by simp [hxk]⟩
      have hk_w₂' : k ∈ w₂' := ⟨x, hx.2, by simp [hxk]⟩
      have hgy_w₃' : g⁻¹ • y ∈ w₃' := ⟨y, hy, rfl⟩
      have hdist_eq : dist x y = dist k (g⁻¹ • y) := by
        have := hact.isometric g⁻¹ x y
        simpa [hxk] using this.symm
      rw [hdist_eq]
      by_cases hlt1 : dist k (g⁻¹ • y) ≤ 1
      · have hk_K₁ : k ∈ Metric.cthickening 1 K₀ :=
          Metric.mem_cthickening_iff.mpr (by
            calc Metric.infEDist k K₀ ≤ edist k k := Metric.infEDist_le_edist_of_mem hk
              _ = 0 := edist_self k
              _ ≤ ENNReal.ofReal 1 := zero_le)
        have hgy_K₁ : g⁻¹ • y ∈ Metric.cthickening 1 K₀ := by
          rw [Metric.mem_cthickening_iff]
          calc Metric.infEDist (g⁻¹ • y) K₀ ≤ edist (g⁻¹ • y) k := Metric.infEDist_le_edist_of_mem hk
            _ = ENNReal.ofReal (dist (g⁻¹ • y) k) := edist_dist _ _
            _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by rwa [dist_comm])
        have hw₁'_S : w₁' ∈ S := hfin₁.mem_toFinset.mpr ⟨hw₁', ⟨k, hk_K₁, hk_w₁'⟩⟩
        have hw₂'_S : w₂' ∈ S := hfin₁.mem_toFinset.mpr ⟨hw₂', ⟨k, hk_K₁, hk_w₂'⟩⟩
        have hw₃'_S : w₃' ∈ S := hfin₁.mem_toFinset.mpr ⟨hw₃', ⟨g⁻¹ • y, hgy_K₁, hgy_w₃'⟩⟩
        have hdisj' : Disjoint (w₁' ∩ w₂') w₃' := by
          rw [Set.disjoint_left]
          rintro z ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ ⟨c, hc, hac⟩
          have hab' : a = b := by
            have := congrArg (fun u => g • u) hab; simpa using this.symm
          have hac' : a = c := by
            have := congrArg (fun u => g • u) hac; simpa using this.symm
          exact Set.disjoint_left.mp hdisj ⟨ha, hab' ▸ hb⟩ (hac' ▸ hc)
        have htT : ((w₁', w₂'), w₃') ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨hw₁'_S, hw₂'_S⟩, hw₃'_S⟩, hdisj'⟩
        have hmin_le : vals.min' hvals_ne ≤ f ((w₁', w₂'), w₃') htT :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨((w₁', w₂'), w₃'), htT⟩, Finset.mem_attach _ _, rfl⟩))
        exact hmin_le.trans (hf_le ((w₁', w₂'), w₃') htT k ⟨hk, hk_w₁', hk_w₂'⟩
          (g⁻¹ • y) ⟨hgy_K₁, hgy_w₃'⟩)
      · have hmin_le1 : vals.min' hvals_ne ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
        linarith

end SeparationPositivity

/-! ### Proposition 3.1(3) & Proposition 3.2(2)--(3) linear-algebraic and group obstructions -/

/-- **Proposition 3.1(3) (Co-axial triple exclusion):**
In `ℝ⁵`, three pairwise orthogonal unit normals `ν₁, ν₂, ν₃` are linearly independent, so their
orthogonal complements cannot share a common `3`-dimensional intersection (`W₁ ∩ W₂ = W₁ ∩ W₃` is
impossible) and `dim ({ν₁, ν₂, ν₃}⊥) = 2`. -/
theorem prop_3_1_3_orthogonal_normals (ν : Fin 3 → EuclideanSpace ℝ (Fin 5))
    (hnorm : ∀ i, ‖ν i‖ = 1) (horth : Pairwise fun i j => inner ℝ (ν i) (ν j) = 0) :
    LinearIndependent ℝ ν ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range ν))ᗮ = 2 := by
  have hon : Orthonormal ℝ ν := ⟨hnorm, horth⟩
  have hli : LinearIndependent ℝ ν := hon.linearIndependent
  refine ⟨hli, ?_⟩
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ (Set.range ν)) = 3 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range ν))
  rw [hdim_span, finrank_euclideanSpace_fin] at hsum
  omega

/-- **Proposition 3.2(2) (Dimension intersection in `ℝ³`):**
Any two `2`-dimensional subspaces `E₁, E₂` of `ℝ³` intersect in a subspace of dimension at least
`1` (containing a nonzero vector / line). -/
theorem prop_3_2_flat_dim_inter (E₁ E₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (h1 : Module.finrank ℝ E₁ = 2) (h2 : Module.finrank ℝ E₂ = 2) :
    1 ≤ Module.finrank ℝ (E₁ ⊓ E₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq E₁ E₂
  have hle : Module.finrank ℝ (E₁ ⊔ E₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤ 3 := by
    calc Module.finrank ℝ (E₁ ⊔ E₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.finrank_le _
      _ = 3 := finrank_euclideanSpace_fin
  omega

/-- **Proposition 3.2(3) (Exclusion of Seifert-fibered JSJ pieces over hyperbolic 2-orbifolds):**
The free group `F₂ = FreeGroup (Fin 2)` is not solvable (hence `F₂ × ℤ` cannot embed into the
solvable group `Isom(𝔼²)`). -/
theorem prop_3_2_freeGroup_not_solvable : ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  intro hsol
  have _ := hsol
  let s : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![s, c]
  let H : Subgroup (Equiv.Perm (Fin 5)) := Subgroup.closure {s, c}
  have hs : s ∈ H := Subgroup.subset_closure (by simp)
  have hc : c ∈ H := Subgroup.subset_closure (by simp)
  have hsub : H ≤ φ.range := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨FreeGroup.of 0, by simp [φ]⟩
    · exact ⟨FreeGroup.of 1, by simp [φ]⟩
  -- Adjacent transpositions (0 1), (1 2), (2 3), (3 4) lie in H via conjugation by c
  have h01 : Equiv.swap (0 : Fin 5) 1 ∈ H := hs
  have h12 : Equiv.swap (1 : Fin 5) 2 ∈ H := by
    have heq : Equiv.swap (1 : Fin 5) 2 = c * s * c⁻¹ := by decide
    rw [heq]; exact H.mul_mem (H.mul_mem hc hs) (H.inv_mem hc)
  have h23 : Equiv.swap (2 : Fin 5) 3 ∈ H := by
    have heq : Equiv.swap (2 : Fin 5) 3 = c * Equiv.swap 1 2 * c⁻¹ := by decide
    rw [heq]; exact H.mul_mem (H.mul_mem hc h12) (H.inv_mem hc)
  have h34 : Equiv.swap (3 : Fin 5) 4 ∈ H := by
    have heq : Equiv.swap (3 : Fin 5) 4 = c * Equiv.swap 2 3 * c⁻¹ := by decide
    rw [heq]; exact H.mul_mem (H.mul_mem hc h23) (H.inv_mem hc)
  -- Every swap of Fin 5 lies in H by conjugating adjacent transpositions
  have hconj : ∀ {a b : Equiv.Perm (Fin 5)}, a ∈ H → b ∈ H → a * b * a ∈ H :=
    fun ha hb => H.mul_mem (H.mul_mem ha hb) ha
  have h02 : Equiv.swap (0 : Fin 5) 2 ∈ H := by
    have : Equiv.swap (0 : Fin 5) 2 = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
    rw [this]; exact hconj h12 h01
  have h13 : Equiv.swap (1 : Fin 5) 3 ∈ H := by
    have : Equiv.swap (1 : Fin 5) 3 = Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 2 3 := by decide
    rw [this]; exact hconj h23 h12
  have h24 : Equiv.swap (2 : Fin 5) 4 ∈ H := by
    have : Equiv.swap (2 : Fin 5) 4 = Equiv.swap 3 4 * Equiv.swap 2 3 * Equiv.swap 3 4 := by decide
    rw [this]; exact hconj h34 h23
  have h03 : Equiv.swap (0 : Fin 5) 3 ∈ H := by
    have : Equiv.swap (0 : Fin 5) 3 = Equiv.swap 2 3 * Equiv.swap 0 2 * Equiv.swap 2 3 := by decide
    rw [this]; exact hconj h23 h02
  have h14 : Equiv.swap (1 : Fin 5) 4 ∈ H := by
    have : Equiv.swap (1 : Fin 5) 4 = Equiv.swap 3 4 * Equiv.swap 1 3 * Equiv.swap 3 4 := by decide
    rw [this]; exact hconj h34 h13
  have h04 : Equiv.swap (0 : Fin 5) 4 ∈ H := by
    have : Equiv.swap (0 : Fin 5) 4 = Equiv.swap 3 4 * Equiv.swap 0 3 * Equiv.swap 3 4 := by decide
    rw [this]; exact hconj h34 h03
  have hall_swaps : ∀ i j : Fin 5, Equiv.swap i j ∈ H := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [Equiv.swap_self]; exact H.one_mem)
      | exact h01 | (rw [Equiv.swap_comm]; exact h01)
      | exact h02 | (rw [Equiv.swap_comm]; exact h02)
      | exact h03 | (rw [Equiv.swap_comm]; exact h03)
      | exact h04 | (rw [Equiv.swap_comm]; exact h04)
      | exact h12 | (rw [Equiv.swap_comm]; exact h12)
      | exact h13 | (rw [Equiv.swap_comm]; exact h13)
      | exact h14 | (rw [Equiv.swap_comm]; exact h14)
      | exact h23 | (rw [Equiv.swap_comm]; exact h23)
      | exact h24 | (rw [Equiv.swap_comm]; exact h24)
      | exact h34 | (rw [Equiv.swap_comm]; exact h34)
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro σ ⟨i, j, _, rfl⟩
    exact hall_swaps i j
  have hsurj : Function.Surjective φ := fun g => hsub (htop ▸ Subgroup.mem_top g)
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective hsurj)

end Rank2WallBC.CAT0
