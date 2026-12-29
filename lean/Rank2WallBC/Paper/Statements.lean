-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs
public import Rank2WallBC.CAT0Sandwich
public import Rank2WallBC.Thm11Assembly
public import Rank2WallBC.ArithmeticFamily
public import Rank2WallBC.ChamberReduction
public import Rank2WallBC.Dim6Trap
public import Rank2WallBC.H3Locking

/-!
# Compared Paper Statements for `Rank2WallBC`

Exports the nine top-level compared statements matching `RegistryChallenge.lean` and
`comparator.json` (each with zero custom axioms; all geometric, group-action, and cited
hypotheses are stated explicitly below):
1. `Rank2WallBC.cat0_constant_dist_isometry` — Section 2 Constant-Distance Sandwich Lemma Corollary.
2. `Rank2WallBC.prop_3_1_3_positivity` — Proposition 3.1(3) separation positivity (`d_min^{disj} > 0, ε₀ > 0`).
3. `Rank2WallBC.r3_euclidean_packing_bound` — Lemma 4.2, Step 3 `ℝ³` volume packing bound `M₁(τ)`.
4. `Rank2WallBC.two_step_wall_compression` — Theorem 1.1(d) two-step `C_ODH` wall compression.
5. `Rank2WallBC.norm_loss_absorption` — Theorem 1.1(d) polynomial-vs-subexponential norm-loss absorption.
6. `Rank2WallBC.thm_1_2_arithmetic_family` — Theorem 1.2 explicit `O⁺(q; ℤ[√2])` arithmetic families & congruence tower.
7. `Rank2WallBC.thm_1_4_a` — Theorem 1.4(a) `N`-fold `CAT(0)` tree-of-spaces chamber reduction (`n ≥ 4`).
8. `Rank2WallBC.thm_1_4_b_naive_overlap_trap` — Theorem 1.4(b), Part 1 exponential naive overlap trap (`c₁ exp(cR)`).
9. `Rank2WallBC.thm_1_4_c` — Theorem 1.4(c) explicit `ℍ³` right-angled convex-chamber semicircle locking counterexample.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

universe u

namespace Rank2WallBC

/-- **Section 2 Constant-Distance Sandwich Lemma Corollary:**
Let `X` be a complete `CAT(0)` metric space (`IsCAT0 X`), and let `C₁, C₂ ⊆ X` be nonempty, closed,
geodesically convex subsets such that `d(x, C₂) = d` for every `x ∈ C₁`. Then there exists a
nearest-point projection `π : X → X` onto `C₂` such that: `π(x)` is a nearest point of `C₂` to `x`
for every `x ∈ X`; `dist x (π x) = d` for all `x ∈ C₁`; `π` restricts to an isometric embedding on
`C₁` preserving all geodesic fractions `IsFraction l x y q` (`l ∈ [0, 1]`); and the image `π '' C₁`
is closed, geodesically convex, and at mutual constant distance `d` from `C₁`. -/
theorem cat0_constant_dist_isometry {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : IsCAT0 X)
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
      (∀ x' ∈ π '' C₁, Metric.infDist x' C₁ = d) :=
  CAT0.cat0_constant_dist_isometry hX h1_ne h1_cl h1_conv h2_ne h2_cl h2_conv hconst

/-- **Proposition 3.1(3) (Separation positivity):**
Let `X` be a proper metric space with a geometric action `IsGeometricAction Γ X` of a group `Γ`,
and let `W` be a `Γ`-invariant locally finite family of closed subsets of `X`. Then there exists
`δ > 0` separating every pair of disjoint members `w₁, w₂ ∈ W`, and there exists `ε₀ > 0`
separating every pairwise intersection `w₁ ∩ w₂` from any disjoint third member `w₃ ∈ W`. -/
theorem prop_3_1_3_positivity {X Γ : Type*} [MetricSpace X] [ProperSpace X]
    [Group Γ] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (W : Set (Set X)) (hclosed : ∀ w ∈ W, IsClosed w)
    (hinv : ∀ g : Γ, ∀ w ∈ W, (fun x => g • x) '' w ∈ W)
    (hloc : ∀ K : Set X, IsCompact K → {w ∈ W | (K ∩ w).Nonempty}.Finite) :
    (∃ δ > 0, ∀ w₁ ∈ W, ∀ w₂ ∈ W, Disjoint w₁ w₂ → ∀ x ∈ w₁, ∀ y ∈ w₂, δ ≤ dist x y) ∧
    (∃ ε₀ > 0, ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ w₃ ∈ W, Disjoint (w₁ ∩ w₂) w₃ →
      ∀ x ∈ w₁ ∩ w₂, ∀ y ∈ w₃, ε₀ ≤ dist x y) :=
  CAT0.prop_3_1_3_positivity hact W hclosed hinv hloc

/-- **Lemma 4.2, Step 3 (`ℝ³` Euclidean volume packing bound `M₁(τ)`):**
For any `τ ≥ 0`, any center `x₀ ∈ EuclideanSpace ℝ (Fin 3)`, and any finite `(1/4)`-separated
subset `S` of the closed ball of radius `τ + 3` centered at `x₀`, the cardinality of `S` satisfies
`(S.card : ℝ) ≤ (8 * (τ + 4)) ^ 3` and `S.card ≤ Nat.ceil ((8 * (τ + 4)) ^ 3)`. -/
theorem r3_euclidean_packing_bound {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (hin : ∀ x ∈ S, dist x x₀ ≤ τ + 3)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) ≤ dist x y) :
    (S.card : ℝ) ≤ (8 * (τ + 4)) ^ 3 ∧ S.card ≤ Nat.ceil ((8 * (τ + 4)) ^ 3) :=
  Thm11Assembly.r3_euclidean_packing_bound hτ x₀ S hin hsep

/-- **Theorem 1.1(d) (Two-step `C_ODH` wall compression):**
For metric spaces `X, Wstar`, parameters `C₂W > 0`, `1 ≤ D₀W`, `16 ≤ R₀W ≤ R` with
`18 ≤ √(scaleD R)`, `4 D₀W scaleD R * R ≤ Δ ≤ C₁ R^β`, `ODHBound Wstar β C₁ Ccard C₂W D₀W R₀W`,
finite nonempty pseudometric space `U` with `|U| ≤ exp(Ccard R^β)`, `1`-Lipschitz `ψ : U → X`
with `diam (range ψ) ≤ Δ`, `1`-Lipschitz `πW : X → Wstar`, nonempty `Umid ⊆ U`, isometry
`eW : Wstar → X` with `dist (ψ u) (eW (πW (ψ u))) ≤ 3 √(scaleD R) R` for all `u ∈ Umid`, and
entrywise nonnegative matrix `T` on `U` of propagation `≤ R`, there exists nonempty `U' ⊆ Umid`
with `diam (ψ '' U') ≤ Δ / 3` and `exp(-2 C₂W R / (log R)²) * ‖compress Umid T‖ ≤ ‖compress U' T‖`. -/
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
      Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) * ‖compress Umid T‖ ≤ ‖compress U' T‖ :=
  Thm11Assembly.two_step_wall_compression hC₂W hD₀W hR₀W hR hD18 hΔ_lo hΔ_hi hW_odh
    hcard hψ hdiam hπW_lip hUmid_ne heW hclose T hT0 hTprop

/-- **Theorem 1.1(d) (Polynomial-vs-subexponential norm-loss absorption):**
For all real `β ≥ 1`, `C₁ ≥ 1`, and `C₂W`, there exists `R₁ ≥ 16` such that for all `R ≥ R₁`,
`exp(-((2 C₂W + 1) R / (log R)²)) ≤ (3 C₁ R^{β - 1} + 3)^{-1/2} * exp(-(2 C₂W R / (log R)²))`. -/
theorem norm_loss_absorption {β C₁ C₂W : ℝ} (hβ : 1 ≤ β) (hC₁ : 1 ≤ C₁) :
    ∃ R₁ : ℝ, 16 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      Real.exp (-((2 * C₂W + 1) * R / Real.log R ^ 2)) ≤
        (3 * C₁ * R ^ (β - 1) + 3) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) :=
  Thm11Assembly.norm_loss_absorption hβ hC₁

/-- **Theorem 1.2 (Explicit `O⁺(q; ℤ[√2])` arithmetic families and congruence tower):**
Unconditionally establishes all arithmetic and congruence-tower properties of Section 5:
anisotropy of `quadForm51` over `ℤ[√2]`; membership of `rotGamma1`, `rotGamma2` in
`IsInOPlusZSqrt2`, commutation, and exact orders `2` and `4`; exact fixed loci `fixedH3_1`,
`fixedH3_2` intersecting along `axisGeod` at `basePointH5` with Minkowski-orthogonal moving
2-planes; trivial congruence intersection `⋂_{k ≥ 1} congruenceKernel k = {1}`; and extraction
of an infinite pairwise non-homeomorphic subsequence from diverging volumes under a
straight-simplex volume bound. -/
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
  Arithmetic.thm_1_2_arithmetic_family

/-- **Theorem 1.4(a) (Abstract `N`-fold `CAT(0)` tree-of-spaces chamber reduction, all `n ≥ 4`):**
For any `N`-family `WallCutSystem X Γ N` on a proper `CAT(0)` metric space `X` (packaging `N`
locally finite families of pairwise disjoint `SeparatingWall`s that separate `X` into open
convex half-spaces with convex closures, together with an isometric `Γ`-action preserving each
family and having finitely many `Γ`-orbits of chambers at each cut depth `0 ≤ k ≤ N`), given the
cited `CAT(0)` tree-of-spaces closure theorem `CAT0TreeOfSpacesClosure` (`[Goel 2026, Thm. 4.4(1)]`),
if every closed convex stage-`N` chamber `C ∈ S.stageChambers N` belongs to `MemODH`, then
`MemODH X`. -/
theorem thm_1_4_a {X Γ : Type u} [MetricSpace X] [Group Γ] [MulAction Γ X] {N : ℕ}
    (S : WallCutSystem X Γ N) (hGoe26 : CAT0TreeOfSpacesClosure.{u})
    (hchambers : ∀ C ∈ S.stageChambers N, MemODH (C : Type u)) :
    MemODH X :=
  S.thm_1_4_a hGoe26 hchambers

/-- **Theorem 1.4(b), Part 1 (Explicit exponential naive overlap trap in dimension 6):**
Let `Q` be a metric space with basepoint `q₀` admitting unit-speed geodesic rays from `q₀` through
every `q ≠ q₀`, a group `Γ` acting on `Q` freely at `q₀`, a subset `c₂ ⊆ Q` with `q₀ ∈ c₂`, and
parameters `c₀, h₀, L₂ > 0`, `C_Q ≥ 1` such that `Γ`-balls around `q₀` have exponential growth
`≥ c₀ exp(h₀ R)`, orbit points in every `r`-ball have packing bound `≤ exp(C_Q (r + 1))`, and at
most `2 R / L₂ + 1` elements in any `R`-ball map `c₂` to the same translate. Then there exist
`c₁, c > 0` and `R₀ ≥ 16` such that for every `R ≥ R₀`, with `m = ⌈scaleD R⌉`, `L = m R`,
`Δ = 2 L`, `p = mkW13 q₀ 0 0`, and `x = mkW13 q₀ L 0`: (1) at least `c₁ exp(c R)` distinct
translates `g • c₂` meet the closed `R`-ball around `q₀`; (2) there is an explicit finite set
`Y ⊆ ProdW13 Q` containing `p, x` with `|Y| ≤ exp(R²)`, `diam Y ≤ Δ`, and `x ∈ badSet R Δ Y p m`;
and (3) for every `ε₂ > 0`, every nonempty `T ⊆ Q` with `infDist q₀ T ≤ R`, every subset
`W_str ⊆ ProdW13 Q` assumed to contain `T × ℝ × ℝ`, and every choice of maps `projA`, `projB`,
and `zI` assumed to satisfy `projA x = mkW13 q₀ (0.92 * L) 0`, `projB x = mkW13 q₀ (0.98 * L) 0`,
`zI (projA x) = !₂[0.92 * L, z₀]`, and `zI (projB x) = !₂[0.98 * L, z₀]`, we have
`x ∈ naiveStratumSet R Δ ε₂ Y p m projA projB W_str zI`. -/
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
      (∃ Fs : Finset (Set Q),
        c₁ * Real.exp (c * R) ≤ (Fs.card : ℝ) ∧
        ∀ T ∈ Fs, (∃ g : Γ, T = (fun q => g • q) '' c₂) ∧ Metric.infDist q₀ T ≤ R) ∧
      (∃ Y : Finset (ProdW13 Q),
        p ∈ Y ∧ x ∈ Y ∧
        (Y.card : ℝ) ≤ Real.exp (R ^ 2) ∧
        Metric.diam (Y : Set (ProdW13 Q)) ≤ Δ ∧
        x ∈ badSet R Δ (Y : Set (ProdW13 Q)) p m ∧
        ∀ (ε₂ : ℝ), 0 < ε₂ → ∀ (T : Set Q), T.Nonempty → Metric.infDist q₀ T ≤ R →
          ∀ (W_str : Set (ProdW13 Q)),
            (∀ q ∈ T, ∀ t₁ t₃ : ℝ, mkW13 q t₁ t₃ ∈ W_str) →
            ∀ (projA projB : ProdW13 Q → ProdW13 Q),
              projA x = mkW13 q₀ (0.92 * L) 0 →
              projB x = mkW13 q₀ (0.98 * L) 0 →
              ∀ (zI : ProdW13 Q → EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ),
                zI (projA x) = !₂[0.92 * L, z₀] →
                zI (projB x) = !₂[0.98 * L, z₀] →
                x ∈ naiveStratumSet R Δ ε₂ (Y : Set (ProdW13 Q)) p m projA projB W_str zI) :=
  Dim6Trap.thm_1_4_b_naive_overlap_trap q₀ hray hfree c₂ hq₀_c₂ hc₀ hh₀ hCQ hL₂
    hgrowth hpack hstab_bound

/-- **Theorem 1.4(c) (Explicit `ℍ³` right-angled convex-chamber locking obstruction):**
Unconditionally constructs the sequence of complete unit-speed semicircle geodesics
`α_k = H3.semicircle (1 / (k + 2))` inside the closed convex right-angled chamber `H3.chamber`
bounded by `H3.wall1` and `H3.wall2` in `H3`, satisfying `sup_t infDist (α_k t) chamberBoundary → 0`
(pointwise bounded by `arsinh(√(δ_k / (1 + δ_k²))) < √δ_k`) while attaining `≥ arsinh 1` and
diverging to `+∞` from `wall2` as `t → -∞` and from `wall1` as `t → +∞`. -/
theorem thm_1_4_c :
    let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
    let α : ℕ → ℝ → H3 := fun k => H3.semicircle (δ k)
    (∀ k, Isometry (α k)) ∧
    (∀ k t, α k t ∈ H3.chamber) ∧
    (∀ k t, Metric.infDist (α k t) H3.chamberBoundary ≤ Real.arsinh (Real.sqrt (δ k / (1 + δ k ^ 2))) ∧
            Real.arsinh (Real.sqrt (δ k / (1 + δ k ^ 2))) < Real.sqrt (δ k)) ∧
    Tendsto (fun k => ⨆ t : ℝ, Metric.infDist (α k t) H3.chamberBoundary) atTop (𝓝 0) ∧
    (∀ k, ∀ t ≤ -(1 / 2 : ℝ) * Real.log (1 + δ k ^ 2),
      Real.arsinh 1 ≤ Metric.infDist (α k t) H3.wall2) ∧
    (∀ k, Tendsto (fun t => Metric.infDist (α k t) H3.wall2) atBot atTop) ∧
    (∀ k, ∀ t ≥ Real.log (Real.sqrt (1 + δ k ^ 2) / δ k),
      Real.arsinh 1 ≤ Metric.infDist (α k t) H3.wall1) ∧
    (∀ k, Tendsto (fun t => Metric.infDist (α k t) H3.wall1) atTop atTop) :=
  H3.thm_1_4_c

end Rank2WallBC
