import Three.Simplex.Pool
import Three.Simplex.Pieces
import Three.Simplex.Zone

/-! # Inner and outer approximations to the common sum constraint -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
open MeasureTheory Set
noncomputable section
namespace ErdosWoods.Three.Simplex
open w357961.w560388.w779380 (w478944 v080436 w340883)

variable {B : Type} [Fintype B] [DecidableEq B] {P : w478944} {h : B → ℝ} {D : Finset B}

/-- The gain from a narrower region after rescaling its linear size.
In both cases the same twelve cuts are made in a 28-dimensional simplex. -/
theorem pooled_gain :
    36 * (∑ k ∈ Finset.range (12+1), (12:ℕ).choose k •
      ((-1:ℝ)^k * ((28-(k:ℝ))^28 / (Nat.factorial 28:ℝ)))) <
    (32/17)^32 * pooledCost := by
  norm_num [pooledCost, sectionCost, Finset.sum_range_succ, Nat.choose, Nat.factorial]

private theorem pool_sum (q : ℝ) (ω : v080436 B) (b : B → ℝ) (hD : D.card = 12)
    (fit : ∀ i ∈ D, q = b i + P.Δ) :
    (∑ i, if i ∈ D then q - (ω i).1 else b i - (ω i).1) =
      ∑ i, (b i - (ω i).1) + 12*P.Δ := by
  have e (i : B) : (if i ∈ D then q - (ω i).1 else b i - (ω i).1) =
      (b i - (ω i).1) + if i ∈ D then P.Δ else 0 := by
    split
    · rename_i hi
      linarith only [fit i hi]
    · ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,hD,Nat.cast_ofNat]

theorem inside (hB : Fintype.card B = 16) (hD : D.card = 12) (hd : 6 ≤ P.Δ)
    (hr : 32*P.Δ ≤ P.R) :
    pool (P.A+P.Δ-6) (P.Δ-20) (fun _ : B => P.A-6) D ⊆ chamber P 6 0 D := by
  rintro ω ⟨pos,strip',bound⟩
  rw [pool_sum (P := P) _ _ _ hD (by intros; ring)] at bound
  have costs : (∑ i, (P.y ω i - (0 : B → ℝ) i)) ≤ Fintype.card B * (17/16*P.Δ-3-6) := by
    simp only [w478944.y,Pi.zero_apply,sub_zero,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hB,Nat.cast_ofNat] at bound ⊢
    linarith only [bound]
  have base : ω ∈ {ω : v080436 B | P.y ω ∈ zone P 6 0 D} := by
    refine ⟨fun i => ?_,costs⟩
    have k := pos i
    simp only [w478944.y,Pi.zero_apply,sub_zero]
    split_ifs at k ⊢ <;> linarith only [k,(strip' i).1]
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,base⟩
  · simp only [w340883]
    constructor <;> linarith only [(strip' i).1,(strip' i).2]
  have t := (local_bounds (P := P) (c := 6) (h := 0) (D := D) (z := P.y ω)
    base (by linarith) (by norm_num) i).2
  simp only [w478944.y,Pi.zero_apply,sub_zero,hB,Nat.cast_ofNat] at t
  have k := pos i
  split_ifs at k <;> constructor <;> linarith only [k,(strip' i).1,(strip' i).2,t,hr]

theorem outside (P : w478944) (hB : Fintype.card B = 16) (hD : D.card = 12)
    (hh : ∀ i ∈ D, h i = 0) :
    chamber P 0 h D ⊆ pool (P.A+P.Δ) (P.Δ+6) (fun i => P.A-h i) D := by
  intro ω hω
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · have k := hω.2.1 i
    simp only [w478944.y] at k
    split_ifs at k ⊢
    · exact (hω.1.2 i).1
    · linarith only [k]
  · have k := hω.1.1 i
    simp only [w340883] at k
    constructor <;> linarith only [k]
  rw [pool_sum (P := P) _ _ _ hD (by intro i hi; rw [hh i hi];ring)]
  have u := hω.2.2
  simp only [w478944.y,Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hB,Nat.cast_ofNat] at u ⊢
  linarith only [u]

end ErdosWoods.Three.Simplex
