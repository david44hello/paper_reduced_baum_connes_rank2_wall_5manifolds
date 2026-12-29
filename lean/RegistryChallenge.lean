-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Compared Statements for `Rank2WallBC`

Self-contained statement file for `lake comparator` (all definitions from `Rank2WallBC.Defs`
followed by the 9 compared paper statements; all 14 proof bodies are left open here and proved
in `Rank2WallBC`).
-/

@[expose] public section

open Filter Topology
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

/-- Used in the definition of `H3.instMetricSpace`: reflexivity of `hypDist`. -/
theorem hypDist_self (p : H3) : hypDist p p = 0 := by sorry

/-- Used in the definition of `H3.instMetricSpace`: symmetry of `hypDist`. -/
theorem hypDist_comm (p q : H3) : hypDist p q = hypDist q p := by sorry

/-- Used in the definition of `H3.instMetricSpace`: separation of points by `hypDist`. -/
theorem hypDist_eq_zero {p q : H3} (h : hypDist p q = 0) : p = q := by sorry

/-- Used in the definition of `H3.instMetricSpace`: triangle inequality for `hypDist`. -/
theorem hypDist_triangle (p q r : H3) : hypDist p r ≤ hypDist p q + hypDist q r := by sorry

/-- Exact hyperbolic metric space instance on the upper half-space model `ℍ³`. -/
noncomputable instance instMetricSpace : MetricSpace H3 where
  dist := hypDist
  dist_self := hypDist_self
  dist_comm := hypDist_comm
  dist_triangle := hypDist_triangle
  eq_of_dist_eq_zero := hypDist_eq_zero

/-- Orthogonal totally geodesic hyperbolic plane `W₁ = {y = 0, z > 0} ⊂ ℍ³`. -/
def wall1 : Set H3 := {p | p.y = 0}

/-- Orthogonal totally geodesic hyperbolic plane `W₂ = {x = 0, z > 0} ⊂ ℍ³`. -/
def wall2 : Set H3 := {p | p.x = 0}

/-- Closed convex right-angled chamber `C = {x ≥ 0, y ≥ 0, z > 0} ⊂ ℍ³`. -/
def chamber : Set H3 := {p | 0 ≤ p.x ∧ 0 ≤ p.y}

/-- Boundary `∂C = (W₁ ∩ C) ∪ (W₂ ∩ C)` of the right-angled chamber `C ⊂ ℍ³`. -/
def chamberBoundary : Set H3 := (wall1 ∩ chamber) ∪ (wall2 ∩ chamber)

/-- Used in the definition of `H3.semicircle`: positivity of the vertical coordinate. -/
theorem semicircle_hz (δ t : ℝ) : 0 < Real.sqrt (1 + δ ^ 2) / (2 * Real.cosh t) := by sorry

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

/-! ## 6. Compared Paper Statements -/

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
      (∀ x' ∈ π '' C₁, Metric.infDist x' C₁ = d) := by sorry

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
      ∀ x ∈ w₁ ∩ w₂, ∀ y ∈ w₃, ε₀ ≤ dist x y) := by sorry

/-- **Lemma 4.2, Step 3 (`ℝ³` Euclidean volume packing bound `M₁(τ)`):**
For any `τ ≥ 0`, any center `x₀ ∈ EuclideanSpace ℝ (Fin 3)`, and any finite `(1/4)`-separated
subset `S` of the closed ball of radius `τ + 3` centered at `x₀`, the cardinality of `S` satisfies
`(S.card : ℝ) ≤ (8 * (τ + 4)) ^ 3` and `S.card ≤ Nat.ceil ((8 * (τ + 4)) ^ 3)`. -/
theorem r3_euclidean_packing_bound {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (hin : ∀ x ∈ S, dist x x₀ ≤ τ + 3)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) ≤ dist x y) :
    (S.card : ℝ) ≤ (8 * (τ + 4)) ^ 3 ∧ S.card ≤ Nat.ceil ((8 * (τ + 4)) ^ 3) := by sorry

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
      Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) * ‖compress Umid T‖ ≤ ‖compress U' T‖ := by sorry

/-- **Theorem 1.1(d) (Polynomial-vs-subexponential norm-loss absorption):**
For all real `β ≥ 1`, `C₁ ≥ 1`, and `C₂W`, there exists `R₁ ≥ 16` such that for all `R ≥ R₁`,
`exp(-((2 C₂W + 1) R / (log R)²)) ≤ (3 C₁ R^{β - 1} + 3)^{-1/2} * exp(-(2 C₂W R / (log R)²))`. -/
theorem norm_loss_absorption {β C₁ C₂W : ℝ} (hβ : 1 ≤ β) (hC₁ : 1 ≤ C₁) :
    ∃ R₁ : ℝ, 16 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      Real.exp (-((2 * C₂W + 1) * R / Real.log R ^ 2)) ≤
        (3 * C₁ * R ^ (β - 1) + 3) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(2 * C₂W * R / Real.log R ^ 2)) := by sorry

/-- **Theorem 1.2 (Explicit `O⁺(q; ℤ[√2])` arithmetic families and congruence tower):**
Establishes the arithmetic, congruence-tower, and abstract topological-extraction ingredients of
Section 5: anisotropy of `quadForm51` over `ℤ[√2]`; membership of `rotGamma1`, `rotGamma2` in
`IsInOPlusZSqrt2`, commutation, and exact orders `2` and `4`; exact fixed loci `fixedH3_1`,
`fixedH3_2` intersecting along `axisGeod` at `basePointH5` with Minkowski-orthogonal moving
2-planes; trivial congruence intersection `⋂_{k ≥ 1} congruenceKernel k = {1}`; and extraction
of an infinite pairwise non-homeomorphic (`IsEmpty (M (φ a) ≃ₜ M (φ b))`) subsequence of
topological spaces from assumed diverging volumes (`Tendsto Vol atTop atTop`) and an assumed
volume bound `∀ j, ∃ K, ∀ k, Nonempty (M j ≃ₜ M k) → Vol k ≤ K * v₅`. -/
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a b : ℕ, a ≠ b → IsEmpty (M (φ a) ≃ₜ M (φ b))) := by sorry

/-- **Theorem 1.4(a) (Abstract `N`-fold `CAT(0)` tree-of-spaces chamber reduction, all `n ≥ 4`):**
For any `N`-family `WallCutSystem X Γ N` on a proper `CAT(0)` metric space `X` (packaging `N`
locally finite families of pairwise disjoint `SeparatingWall`s that separate `X` into open
convex half-spaces with convex closures, together with an isometric `Γ`-action preserving each
family and having finitely many `Γ`-orbits of chambers at each cut depth `0 ≤ k ≤ N`), given the
cited `CAT(0)` tree-of-spaces closure theorem `CAT0TreeOfSpacesClosure` (`[Goel 2026, Thm. 4.4(1)]`),
if every closed convex stage-`N` chamber `C ∈ S.stageChambers N` belongs to `MemODH`, then
`MemODH X`. -/
theorem thm_1_4_a.{u} {X Γ : Type u} [MetricSpace X] [Group Γ] [MulAction Γ X] {N : ℕ}
    (S : WallCutSystem X Γ N) (hGoe26 : CAT0TreeOfSpacesClosure.{u})
    (hchambers : ∀ C ∈ S.stageChambers N, MemODH (C : Type u)) :
    MemODH X := by sorry

/-- **Theorem 1.4(b), Part 1 (Abstract metric/counting core of the exponential naive overlap trap):**
Let `Q` be a metric space with basepoint `q₀` assumed to have unit-speed geodesic rays from `q₀`
through every `q ≠ q₀` (`hray`), a group `Γ` acting on `Q` freely at `q₀` (`hfree`), a subset
`c₂ ⊆ Q` with `q₀ ∈ c₂`, and parameters `c₀, h₀, L₂ > 0`, `C_Q ≥ 1` such that `Γ`-balls around
`q₀` satisfy exponential growth `≥ c₀ exp(h₀ R)` (`hgrowth`), orbit points in every `r`-ball
satisfy uniform packing `≤ exp(C_Q (r + 1))` (`hpack`), and at most `2 R / L₂ + 1` elements in any
`R`-ball map `c₂` to the same translate (`hstab_bound`). Then there exist `c₁, c > 0` and
`R₀ ≥ 16` such that for every `R ≥ R₀`, with `m = ⌈scaleD R⌉`, `L = m R`, `Δ = 2 L`,
`p = mkW13 q₀ 0 0`, and `x = mkW13 q₀ L 0`: (1) at least `c₁ exp(c R)` distinct translates
`g • c₂` meet the closed `R`-ball around `q₀`; (2) there is an explicit finite set
`Y ⊆ ProdW13 Q` containing `p, x` with `|Y| ≤ exp(R²)`, `diam Y ≤ Δ`, and
`x ∈ badSet R Δ Y p m`; and (3) for every `ε₂ > 0`, every nonempty `T ⊆ Q` with
`infDist q₀ T ≤ R`, every subset `W_str ⊆ ProdW13 Q` assumed to contain `T × ℝ × ℝ`, and every
choice of maps `projA`, `projB`, and `zI` assumed to satisfy `projA x = mkW13 q₀ (0.92 * L) 0`,
`projB x = mkW13 q₀ (0.98 * L) 0`, `zI (projA x) = !₂[0.92 * L, z₀]`, and
`zI (projB x) = !₂[0.98 * L, z₀]`, we have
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
                x ∈ naiveStratumSet R Δ ε₂ (Y : Set (ProdW13 Q)) p m projA projB W_str zI) := by sorry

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
    (∀ k, Tendsto (fun t => Metric.infDist (α k t) H3.wall1) atTop atTop) := by sorry

end Rank2WallBC
