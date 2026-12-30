import Three.BeneluxEndsPolynomials
import Three.BeneluxEndsCeiling
import Mathlib.Data.Nat.Sqrt

/-!
# A short discriminant test for low endpoint multipliers

For 1155 ≤ s ≤ 4000 and Z ≥ 10⁹ the equation BQ = bn forces
9152 < sB < 9552. Thus 3 ≤ B ≤ 8 and s is within 134 of ⌊9152/B⌋.
Each of the resulting six intervals is tested by integer square root.
Any integer root of the quadratic in Z would make its discriminant
a square.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private def quad (s B : ℤ) := 32+9152*s-B*s^2

private def lin (s B : ℤ) := 15904+100672*s-109592*s^2+22480*s^3-4*B*s+B*s^2

private def disc (s B : ℤ) :=
  (lin s B)^2-4*quad s B*(143712-81440*s+856*s^2+48*s^3-4*B)

private theorem square {Z s B : ℤ} (b : B*Q Z s=bn Z s) :
    disc s B = (2*quad s B*Z+lin s B)^2 := by
  have e := congrArg (fun x : ℤ => 4*quad s B*x) b
  unfold disc
  unfold quad lin
  unfold quad bn Q at e
  linarith only [e]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem disc_test : ∀ i : Fin 6, ∀ j : Fin 134,
    let B := 3+(i.val:ℤ)
    let s := 9152/B+1+j.val
    let D := (disc s B).natAbs
    D.sqrt^2≠D := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem tight {Z s B : ℤ} (high : 1000000000≤Z) (lo : 1155≤s)
    (up : s≤4000) (b : B*Q Z s=bn Z s) : 9152<s*B ∧ s*B<9552 := by
  have zp : 0<Z := by omega
  have sp : 0<s := by omega
  have qp : 0<Q Z s := by
    have : 0<Z-1 := by omega
    unfold Q
    positivity
  have bound : 0 < s*bn Z s-9152*Q Z s ∧
      0 < 9552*Q Z s-s*bn Z s-(4000^2-s^2)*(22480*Z+48)*s^2 := by
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le high
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le lo
    unfold bn Q
    constructor <;> ring_nf <;> positivity
  have correction : 0≤(4000^2-s^2)*(22480*Z+48)*s^2 := by
    have := sub_nonneg.mpr (pow_le_pow_left₀ sp.le up 2)
    positivity
  rw [←b,←mul_assoc s] at bound
  constructor
  · exact lt_of_mul_lt_mul_right (sub_pos.mp bound.1) qp.le
  exact lt_of_mul_lt_mul_right (sub_pos.mp (correction.trans_lt (sub_pos.mp bound.2))) qp.le

theorem low_impossible {Z s B : ℤ} (high : 1000000000≤Z) (lo : 1155≤s)
    (up : s≤4000) (b : B*Q Z s=bn Z s) (pos : 3≤B) : False := by
  obtain ⟨l,r⟩ := tight high lo up b
  have bp : 0<B := by omega
  have small : B≤8 := by have := mul_le_mul_of_nonneg_right lo bp.le;omega
  have left := (Int.ediv_lt_iff_lt_mul bp).mpr l
  have right : s-134 ≤ 9152/B := (Int.le_ediv_iff_mul_le bp).mpr (by linarith only [pos,r])
  obtain ⟨i,hi⟩ : ∃ i : Fin 6, B=3+(i.val:ℤ) := ⟨⟨(B-3).toNat,by omega⟩,by simp;omega⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin 134, s=9152/B+1+j.val :=
    ⟨⟨(s-9152/B-1).toNat,by omega⟩,by simp;omega⟩
  have h := disc_test i j
  dsimp only at h
  rw [←hi,←hj,square b,Int.natAbs_pow,Nat.sqrt_eq'] at h
  exact h rfl

/-- The bound on B also follows from the short interval alone. -/
theorem low_ne {Z s B : ℤ} (high : 1000000000≤Z) (lo : 1155≤s)
    (up : s≤4000) : B*Q Z s ≠ bn Z s := by
  intro b
  have h := (tight high lo up b).1
  apply low_impossible high lo up b
  by_contra! g
  have := mul_le_mul_of_nonneg_left (show B≤2 by omega) (show 0≤s by omega)
  omega

#print axioms low_impossible
#print axioms low_ne
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
