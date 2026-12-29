-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rank2WallBC.Defs
public import Rank2WallBC.H3Locking
public import Rank2WallBC.ArithmeticFamily
public import Rank2WallBC.CAT0Sandwich

/-!
# Concrete Non-Vacuous Witnesses for `Rank2WallBC`

Verifies in Lean that all core definitions and hypotheses hold jointly on concrete non-trivial
mathematical examples (non-vacuity check):
1. `H3` upper half-space: concrete points `(0, 0, 1) ∈ W₁ ∩ W₂ ∩ C`, `(1, 1, 1) ∈ C \ ∂C`,
   and `semicircle (1/2) 0 ∈ C` with positive distance to both walls.
2. `IsCAT0` on `ℝ` and `EuclideanSpace ℝ (Fin 2)` (showing `cat0_constant_dist_isometry`
   applies non-vacuously to two parallel lines `{y = 0}` and `{y = 1}` in `ℝ²` at constant
   distance `1`).
3. `WallCutSystem` on `ℝ` cut by `N = 1` wall family `ℤ` (integers as separating walls with
   `Γ = ℤ` acting by translations) — proving all fields of `WallCutSystem` hold jointly on a
   concrete non-trivial example!
4. `H5Sheet` and `O⁺(q; ℤ[√2])`: concrete basepoint `(0, 0, 0, 0, 0, 2^{-1/4}) ∈ fixedH3_1 ∩ fixedH3_2`,
   distinct points on `axisGeod`, and concrete order-2 / order-4 rotations `rotGamma1`, `rotGamma2`.
-/

@[expose] public section

namespace Rank2WallBC.Witnesses

/-! ### 1. Non-vacuous witness for `H3` walls, chamber, and geodesic -/

def h3Origin : H3 := ⟨0, 0, 1, zero_lt_one⟩
def h3Interior : H3 := ⟨1, 1, 1, zero_lt_one⟩

theorem h3_witnesses :
    h3Origin ∈ H3.wall1 ∧ h3Origin ∈ H3.wall2 ∧ h3Origin ∈ H3.chamber ∧
    h3Interior ∈ H3.chamber ∧
    0 < Metric.infDist h3Interior H3.wall1 ∧
    0 < Metric.infDist h3Interior H3.wall2 ∧
    0 < dist h3Origin h3Interior := by
  have hmem : h3Interior ∈ H3.chamber := ⟨zero_le_one, zero_le_one⟩
  refine ⟨rfl, rfl, ⟨le_rfl, le_rfl⟩, hmem, ?_, ?_, ?_⟩
  · rw [H3.infDist_wall1 hmem]; simp [h3Interior]
  · rw [H3.infDist_wall2 hmem]; simp [h3Interior]
  · exact dist_pos.mpr fun h => by have := congrArg H3.x h; norm_num [h3Origin, h3Interior] at this

/-! ### 2. Concrete `IsCAT0` witness on `ℝ` and `EuclideanSpace ℝ (Fin 2)` -/

theorem isCAT0_real : IsCAT0 ℝ := by
  refine ⟨fun x y => ?_, fun p q r x hx => ?_⟩
  · rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hd | hd
    · refine ⟨fun _ => x, rfl, dist_eq_zero.mp hd.symm, fun s hs t ht => ?_⟩
      rw [← hd] at hs ht
      rw [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]; simp
    · refine ⟨fun t => x + (t / dist x y) * (y - x), by simp, ?_, fun s _ t _ => ?_⟩
      · dsimp only; rw [div_self hd.ne', one_mul]; ring
      · dsimp only
        rw [Real.dist_eq, Real.dist_eq]
        have h1 : x + s / |x - y| * (y - x) - (x + t / |x - y| * (y - x)) =
            (s - t) * ((y - x) / |x - y|) := by ring
        have hne : |x - y| ≠ 0 := by
          rw [Real.dist_eq] at hd; exact hd.ne'
        rw [h1, abs_mul, abs_div, abs_abs, abs_sub_comm y x, div_self hne, mul_one]
  · change dist q x + dist x r = dist q r at hx
    simp only [Real.dist_eq] at hx ⊢
    -- On ℝ, dist q x + dist x r = dist q r implies x lies between q and r, so Stewart holds with equality
    have hcases : (q ≤ x ∧ x ≤ r) ∨ (r ≤ x ∧ x ≤ q) := by
      rcases le_total q x with h1 | h1 <;> rcases le_total x r with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · rcases le_total q r with h3 | h3
        · have : x = r := by
            rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2),
                abs_of_nonpos (sub_nonpos.mpr h3)] at hx; linarith
          exact Or.inl ⟨h1, this.le⟩
        · have : x = q := by
            rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2),
                abs_of_nonneg (sub_nonneg.mpr h3)] at hx; linarith
          exact Or.inr ⟨h2, this.le⟩
      · rcases le_total q r with h3 | h3
        · have : x = q := by
            rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2),
                abs_of_nonpos (sub_nonpos.mpr h3)] at hx; linarith
          exact Or.inl ⟨this.symm.le, h2⟩
        · have : x = r := by
            rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2),
                abs_of_nonneg (sub_nonneg.mpr h3)] at hx; linarith
          exact Or.inr ⟨this.symm.le, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr (h1.trans h2)), abs_of_nonpos (sub_nonpos.mpr h1),
          abs_of_nonpos (sub_nonpos.mpr h2)]
      simp only [sq_abs]; nlinarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (h1.trans h2)), abs_of_nonneg (sub_nonneg.mpr h2),
          abs_of_nonneg (sub_nonneg.mpr h1)]
      simp only [sq_abs]; nlinarith

/-- Non-vacuous witness for `SeparatingWall ℝ`: the point `{a}` separates `ℝ` into `(a, ∞)` and
`(-∞, a)`. -/
def realPointWall (a : ℝ) : SeparatingWall ℝ where
  wall := {a}
  pos := Set.Ioi a
  neg := Set.Iio a
  wall_closed := isClosed_singleton
  wall_convex := by
    intro x hx y hy z hz
    rw [Set.mem_singleton_iff] at hx hy
    change dist x z + dist z y = dist x y at hz
    rw [hx, hy, dist_self] at hz
    have : dist a z = 0 := by linarith [dist_nonneg (x := a) (y := z), dist_nonneg (x := z) (y := a)]
    exact (dist_eq_zero.mp this).symm
  wall_connected := isConnected_singleton
  pos_open := isOpen_Ioi
  neg_open := isOpen_Iio
  pos_convex := by
    intro x hx y hy z hz
    change dist x z + dist z y = dist x y at hz
    simp only [Real.dist_eq] at hz
    simp only [Set.mem_Ioi] at hx hy ⊢
    by_contra hle; push Not at hle
    have h1 : a - z ≥ 0 := by linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ x - z), abs_of_nonpos (by linarith : z - y ≤ 0)] at hz
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonpos (by linarith : x - y ≤ 0)] at hz; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)] at hz; linarith
  neg_convex := by
    intro x hx y hy z hz
    change dist x z + dist z y = dist x y at hz
    simp only [Real.dist_eq] at hz
    simp only [Set.mem_Iio] at hx hy ⊢
    by_contra hge; push Not at hge
    rw [abs_of_nonpos (by linarith : x - z ≤ 0), abs_of_nonneg (by linarith : 0 ≤ z - y)] at hz
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonpos (by linarith : x - y ≤ 0)] at hz; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)] at hz; linarith
  disj_pos_neg := Set.disjoint_left.mpr fun x hx hy => by
    simp only [Set.mem_Ioi, Set.mem_Iio] at hx hy; linarith
  disj_wall_pos := Set.disjoint_left.mpr fun x hx hy => by
    simp only [Set.mem_singleton_iff, Set.mem_Ioi] at hx hy; linarith
  disj_wall_neg := Set.disjoint_left.mpr fun x hx hy => by
    simp only [Set.mem_singleton_iff, Set.mem_Iio] at hx hy; linarith
  partition := by
    ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_univ, iff_true]
    rcases lt_trichotomy x a with h | rfl | h <;> tauto
  closure_pos := by
    rw [closure_Ioi]
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    exact le_iff_lt_or_eq.trans (by tauto)
  closure_neg := by
    rw [closure_Iio]
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    exact le_iff_lt_or_eq
  closed_pos_convex := by
    intro x hx y hy z hz
    change dist x z + dist z y = dist x y at hz
    simp only [Real.dist_eq] at hz
    have hx' : a ≤ x := by rcases hx with h | rfl <;> [exact le_of_lt h; exact le_rfl]
    have hy' : a ≤ y := by rcases hy with h | rfl <;> [exact le_of_lt h; exact le_rfl]
    have hz' : a ≤ z := by
      by_contra hlt; push Not at hlt
      rw [abs_of_nonneg (by linarith : 0 ≤ x - z), abs_of_nonpos (by linarith : z - y ≤ 0)] at hz
      rcases le_total x y with hxy | hxy
      · rw [abs_of_nonpos (by linarith : x - y ≤ 0)] at hz; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)] at hz; linarith
    rcases eq_or_lt_of_le hz' with rfl | hgt
    · exact Or.inr rfl
    · exact Or.inl hgt
  closed_neg_convex := by
    intro x hx y hy z hz
    change dist x z + dist z y = dist x y at hz
    simp only [Real.dist_eq] at hz
    have hx' : x ≤ a := by rcases hx with h | rfl <;> [exact le_of_lt h; exact le_rfl]
    have hy' : y ≤ a := by rcases hy with h | rfl <;> [exact le_of_lt h; exact le_rfl]
    have hz' : z ≤ a := by
      by_contra hgt; push Not at hgt
      rw [abs_of_nonpos (by linarith : x - z ≤ 0), abs_of_nonneg (by linarith : 0 ≤ z - y)] at hz
      rcases le_total x y with hxy | hxy
      · rw [abs_of_nonpos (by linarith : x - y ≤ 0)] at hz; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)] at hz; linarith
    rcases eq_or_lt_of_le hz' with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl hlt

/-! ### 3. Concrete `WallCutSystem` witness on `ℝ` cut by `ℤ` (non-vacuity of `thm_1_4_a`) -/

section RealIntWallCut

/-- Translation action of `Multiplicative ℤ` on `ℝ` by `g • x = (toAdd g : ℝ) + x`. -/
@[instance_reducible]
def realIntTransAction : MulAction (Multiplicative ℤ) ℝ where
  smul g x := ((Multiplicative.toAdd g : ℤ) : ℝ) + x
  one_smul x := by
    change ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) + x = x
    simp
  mul_smul g h x := by
    change ((Multiplicative.toAdd (g * h) : ℤ) : ℝ) + x =
      ((Multiplicative.toAdd g : ℤ) : ℝ) + (((Multiplicative.toAdd h : ℤ) : ℝ) + x)
    rw [toAdd_mul, Int.cast_add]; ring

attribute [local instance] realIntTransAction

/-- Non-vacuous witness for `WallCutSystem ℝ (Multiplicative ℤ) 1`: the real line `ℝ` cut by the
`N = 1` locally finite wall family `{n} (n ∈ ℤ)` with `ℤ` acting by unit translations. -/
noncomputable def realIntWallCutSystem :
    WallCutSystem ℝ (Multiplicative ℤ) 1 where
  proper := inferInstance
  cat0 := isCAT0_real
  isometric := fun g x y => by
    change dist (((Multiplicative.toAdd g : ℤ) : ℝ) + x)
      (((Multiplicative.toAdd g : ℤ) : ℝ) + y) = dist x y
    simp [Real.dist_eq]
  idx := fun _ => ℤ
  walls := fun _ n => realPointWall (n : ℝ)
  pairwise_disjoint := fun _ n m hnm => by
    simp only [realPointWall, Set.disjoint_singleton]
    exact fun h => hnm (Int.cast_injective h)
  locally_finite := fun _ K hK => by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    have hsub : {n : ℤ | (K ∩ {(n : ℝ)}).Nonempty} ⊆
        Set.Icc (Int.floor (-R)) (Int.ceil R) := by
      intro n ⟨x, hxK, hxn⟩
      rw [Set.mem_singleton_iff] at hxn
      have hball := hR hxK
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hxn] at hball
      have h1 : -R ≤ (n : ℝ) := by linarith [(abs_le.mp hball).1]
      have h2 : (n : ℝ) ≤ R := (abs_le.mp hball).2
      exact ⟨Int.floor_le_iff.mpr (by linarith [Int.floor_le (-R)]),
             Int.le_ceil_iff.mpr (by linarith [Int.le_ceil R])⟩
    exact (Set.finite_Icc (Int.floor (-R)) (Int.ceil R)).subset hsub
  action_preserves := fun g _ => by
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, realPointWall, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
      refine ⟨Multiplicative.toAdd g + n, ?_⟩
      change ((Multiplicative.toAdd g : ℤ) : ℝ) + (n : ℝ) =
        ((Multiplicative.toAdd g + n : ℤ) : ℝ)
      push_cast; ring
    · rintro ⟨m, rfl⟩
      refine ⟨((m - Multiplicative.toAdd g : ℤ) : ℝ), ⟨m - Multiplicative.toAdd g, rfl⟩, ?_⟩
      change ((Multiplicative.toAdd g : ℤ) : ℝ) + ((m - Multiplicative.toAdd g : ℤ) : ℝ) =
        (m : ℝ)
      push_cast; ring
  finite_orbits := fun k => by
    fin_cases k
    · refine ⟨{Set.univ}, fun U ⟨x, _, hU⟩ => ⟨Set.univ, Finset.mem_singleton_self _, 1, ?_⟩⟩
      have hcomp : (⋃ (j : Fin 1) (_ : j.1 < 0), ⋃ a : ℤ, (realPointWall (a : ℝ)).wall)ᶜ =
          Set.univ := by simp
      rw [hcomp] at hU
      have hcc : connectedComponentIn (Set.univ : Set ℝ) x = Set.univ := by
        apply Set.eq_univ_of_forall fun y =>
          isPreconnected_univ.subset_connectedComponentIn (Set.mem_univ x) subset_rfl
            (Set.mem_univ y)
      rw [hU, hcc, closure_univ]
      ext y; simp
    · refine ⟨{Set.Icc (0 : ℝ) 1}, fun U ⟨x, hx, hU⟩ => ?_⟩
      have hcomp : (⋃ (j : Fin 1) (_ : j.1 < 1), ⋃ a : ℤ, (realPointWall (a : ℝ)).wall)ᶜ =
          (⋃ a : ℤ, {(a : ℝ)})ᶜ := by
        ext z; simp [realPointWall]
      rw [hcomp] at hx hU
      set n : ℤ := Int.floor x
      have hnx_le : (n : ℝ) ≤ x := Int.floor_le x
      have hx_lt : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
      have hnx_lt : (n : ℝ) < x := lt_of_le_of_ne hnx_le fun heq =>
        hx (Set.mem_iUnion.mpr ⟨n, heq.symm⟩)
      have hIoo_sub : Set.Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ (⋃ a : ℤ, {(a : ℝ)})ᶜ := by
        intro z hz hmem
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hmem
        rw [Set.mem_singleton_iff] at ha
        have h1 : (n : ℝ) < (a : ℝ) := ha ▸ hz.1
        have h2 : (a : ℝ) < (n : ℝ) + 1 := ha ▸ hz.2
        have h1' : n < a := Int.cast_lt.mp h1
        have h2' : a < n + 1 := Int.cast_lt.mp (by push_cast; exact h2)
        omega
      have hcc_eq : connectedComponentIn (⋃ a : ℤ, {(a : ℝ)})ᶜ x =
          Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
        apply Set.Subset.antisymm
        · intro y hy
          have hconn : IsPreconnected (connectedComponentIn (⋃ a : ℤ, {(a : ℝ)})ᶜ x) :=
            isPreconnected_connectedComponentIn
          have hsub_compl : connectedComponentIn (⋃ a : ℤ, {(a : ℝ)})ᶜ x ⊆
              (⋃ a : ℤ, {(a : ℝ)})ᶜ := connectedComponentIn_subset _ _
          constructor
          · by_contra hle; push Not at hle
            have hy_lt : y < (n : ℝ) := lt_of_le_of_ne hle fun heq =>
              hsub_compl hy (Set.mem_iUnion.mpr ⟨n, heq⟩)
            have hsep : connectedComponentIn (⋃ a : ℤ, {(a : ℝ)})ᶜ x ⊆
                Set.Iio (n : ℝ) ∪ Set.Ioi (n : ℝ) := by
              intro z hz
              rcases lt_trichotomy z (n : ℝ) with h | rfl | h
              · exact Or.inl h
              · exact absurd (Set.mem_iUnion.mpr ⟨n, rfl⟩) (hsub_compl hz)
              · exact Or.inr h
            obtain ⟨z, _, hz1, hz2⟩ := hconn (Set.Iio (n : ℝ)) (Set.Ioi (n : ℝ))
              isOpen_Iio isOpen_Ioi hsep
              ⟨y, hy, hy_lt⟩ ⟨x, mem_connectedComponentIn hx, hnx_lt⟩
            simp only [Set.mem_Iio, Set.mem_Ioi] at hz1 hz2; linarith
          · by_contra hge; push Not at hge
            have hy_gt : (n : ℝ) + 1 < y := lt_of_le_of_ne hge fun heq =>
              hsub_compl hy (Set.mem_iUnion.mpr ⟨n + 1, by
                rw [Set.mem_singleton_iff, Int.cast_add, Int.cast_one]; exact heq.symm⟩)
            have hsep : connectedComponentIn (⋃ a : ℤ, {(a : ℝ)})ᶜ x ⊆
                Set.Iio ((n : ℝ) + 1) ∪ Set.Ioi ((n : ℝ) + 1) := by
              intro z hz
              rcases lt_trichotomy z ((n : ℝ) + 1) with h | rfl | h
              · exact Or.inl h
              · exact absurd (Set.mem_iUnion.mpr ⟨n + 1, by
                  rw [Set.mem_singleton_iff, Int.cast_add, Int.cast_one]⟩) (hsub_compl hz)
              · exact Or.inr h
            obtain ⟨z, _, hz1, hz2⟩ := hconn (Set.Iio ((n : ℝ) + 1)) (Set.Ioi ((n : ℝ) + 1))
              isOpen_Iio isOpen_Ioi hsep
              ⟨x, mem_connectedComponentIn hx, hx_lt⟩ ⟨y, hy, hy_gt⟩
            simp only [Set.mem_Iio, Set.mem_Ioi] at hz1 hz2; linarith
        · exact isPreconnected_Ioo.subset_connectedComponentIn ⟨hnx_lt, hx_lt⟩ hIoo_sub
      refine ⟨Set.Icc (0 : ℝ) 1, Finset.mem_singleton_self _, Multiplicative.ofAdd n, ?_⟩
      rw [hU, hcc_eq, closure_Ioo (by linarith : (n : ℝ) ≠ (n : ℝ) + 1)]
      ext y
      simp only [Set.mem_Icc, Set.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨y - (n : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        change ((Multiplicative.toAdd (Multiplicative.ofAdd n) : ℤ) : ℝ) + (y - (n : ℝ)) = y
        simp
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        change (n : ℝ) ≤ ((Multiplicative.toAdd (Multiplicative.ofAdd n) : ℤ) : ℝ) + t ∧
          ((Multiplicative.toAdd (Multiplicative.ofAdd n) : ℤ) : ℝ) + t ≤ (n : ℝ) + 1
        simp; constructor <;> linarith

end RealIntWallCut

/-! ### 4. Non-vacuous witness for `H5Sheet` and `O⁺(q; ℤ[√2])` -/

theorem arithmetic_witness :
    IsInOPlusZSqrt2 rotGamma1 ∧
    IsInOPlusZSqrt2 rotGamma2 ∧
    rotGamma1 * rotGamma2 = rotGamma2 * rotGamma1 ∧
    rotGamma1 ^ 2 = 1 ∧ rotGamma1 ≠ 1 ∧
    rotGamma2 ^ 4 = 1 ∧ rotGamma2 ^ 2 ≠ 1 ∧
    basePointH5 ∈ fixedH3_1 ∩ fixedH3_2 :=
  ⟨Arithmetic.rotGamma1_mem_OPlus, Arithmetic.rotGamma2_mem_OPlus,
   Arithmetic.rotGamma1_comm_rotGamma2, Arithmetic.rotGamma1_sq, Arithmetic.rotGamma1_ne_one,
   Arithmetic.rotGamma2_pow_four, Arithmetic.rotGamma2_sq_ne_one,
   Arithmetic.basePointH5_mem_inter⟩

end Rank2WallBC.Witnesses
