import Three.Levels.Budget
import P.M52114
import P.M11882
import P.M45441
import P.M81101

/-!
# Truncating the assembled row with its moment bound

The rank of the sum of elementary lifts can be much larger than the
root-mean-square size of its Gaussian reference. Clip just once, after
addition. Nonexpansiveness leaves only the tail of the reference row,
which we control by the 220th moment.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w982958
variable {A : v746865} {d : v622112 A} {S : w361980 d 2} {J t : ℝ}

private theorem clipped_tail {L : Type} [w694147 L] (x : w560912 L) (r : ℝ≥0)
    (hx : w080701.w523772 x) (ht : 10^9 ≤ t) (hr : t^54/2 ≤ (r:ℝ))
    (hr' : (r:ℝ) ≤ t^54) (hσ : w225675 x^2 ≤ 50000*t^106) :
    dist x (x.v311397 r) ≤ 1 := by
  have tp : 0 < t := by linarith
  have rp : 0 < r := NNReal.coe_pos.mp ((by positivity : 0 < t^54/2).trans_le hr)
  have q : 2*((110:ℕ):ℝ)*w225675 x^2/(r:ℝ)^2 ≤ t⁻¹ := by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ tp]
    calc
      _ ≤ 2*((110:ℕ):ℝ)*(50000*t^106)*t := by gcongr
      _ = 11000000*t^107 := by norm_num; ring
      _ ≤ (t/4)*t^107 := by gcongr; linarith
      _ = (t^54/2)^2 := by ring
      _ ≤ _ := by gcongr
  refine (pow_le_pow_iff_left₀ dist_nonneg zero_le_one two_ne_zero).mp ?_
  refine (hx.w386026 le_rfl rp (by decide : 1≤110)).trans ?_
  calc
    _ ≤ (t^54)^2 * (t⁻¹)^110 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hr' 2)
        (pow_le_pow_left₀ (by positivity) q 110) (by positivity) (by positivity)
    _ ≤ 1^2 := by
      rw [one_pow, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by decide)

private theorem row_tail {σ : Type} [Fintype σ] [DecidableEq σ] {P : Nat.Primes}
    (hN : Budget S 51 J t) (ht : 10^9 ≤ t) (hP : P ∈ S.w473136)
    (E : σ → w131897 → ZMod ((P:ℕ)^2)) (a : σ × Fin 2 → ℝ≥0)
    (hE : w369767 fun ω α => E α ω) (ha : ∑ x, (a x:ℝ) ≤ 106*t^2) :
    dist (S.w515110 P E a) ((S.w515110 P E a).v311397 (⌊t^54⌋₊ : ℝ≥0)) ≤ 1 := by
  have tp : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hL : (S.lam:ℝ) ≤ 2*t^51 := by
    rw [hN.lam]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ t^51), one_le_pow₀ ht1 (n:=51)]
  have hκ := hN.w001460.2.1.trans hN.w001460.2.2.2
  have entry (x y : σ × Fin 2) : v376252 σ 2 S.κ x y ≤ (S.lam:ℝ)^2 := by
    unfold v376252
    split
    · have hi : ((min (x.2:ℕ) y.2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast (min_le_left (x.2:ℕ) (y.2:ℕ)).trans (show (x.2:ℕ) ≤ 1 by omega)
      linarith only [hκ, mul_le_mul_of_nonneg_right hi S.w963999, sq_nonneg (S.lam:ℝ)]
    · exact sq_nonneg _
  apply clipped_tail _ _ (hN.moment P hP E a hE) ht
  · rw [NNReal.coe_natCast]
    linarith only [Nat.lt_floor_add_one (t^54), le_self_pow₀ ht1 (by decide : 54 ≠ 0), ht]
  · rw [NNReal.coe_natCast]
    exact Nat.floor_le (by positivity)
  rw [← w539883.w206583, (S.w026591 P hP).gram E a a hE]
  calc
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (S.lam:ℝ)^2 * (a y:ℝ) := by
      gcongr with x _ y _
      exact entry x y
    _ = (∑ x,(a x:ℝ)) * (S.lam:ℝ)^2 * ∑ y,(a y:ℝ) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ (106*t^2) * (2*t^51)^2 * (106*t^2) := by gcongr
    _ = 44944*t^106 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem clip_row {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370}
    {a : σ × Fin 2 → ℝ≥0} {y : A.M.F} {e p m : ℝ}
    (hN : Budget S 51 J t) (ht : 10^9 ≤ t) (ha : ∑ x, (a x:ℝ) ≤ 106*t^2)
    (hrep : w660772 S Z a y e p m) :
    w660772 S Z a (y.v311397 (⌊t^54⌋₊ : ℝ≥0)) (e + 1) p m := by
  rcases hrep with ⟨B,hB,hq⟩
  refine ⟨B,hB,fun P hP hp E hE => ?_⟩
  dsimp only
  rw [v746865.w757567]
  have hip := (w560912.w743507 (⌊t^54⌋₊ : ℝ≥0)).dist_le_mul
    (A.w420401 P y) (S.w515110 P E a)
  rw [NNReal.coe_one, one_mul] at hip
  refine (dist_triangle _ ((S.w515110 P E a).v311397 (⌊t^54⌋₊ : ℝ≥0)) _).trans ?_
  exact add_le_add (hip.trans (hq P hP hp E hE))
    ((dist_comm _ _).trans_le (row_tail hN ht hP E a hE.1 ha))

end ErdosWoods.Three.Levels
