import Three.BeneluxEightTables

/-! # Negative values of the third remainder in the ninth-power test -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private def reject (b d : ℤ) : Bool :=
  let k := 256-b*d
  let n := (b+8)^4-16*k
  let s := n/(b*k)
  let m := 16*s-8*(b+16)-d
  let A := m/b
  let h := (A+8)*s-b-24
  n != s*(b*k) || m != A*b || h != (Int.sqrt (h/8))^2*8 || decide (s < 74)

private theorem table :
    ∀ i : Fin 255, ∀ v : Fin (255/(i.val+1)), reject (i.val+1) (v.val+1) = true := by
  decide +kernel

theorem negative {X A b d s : ℤ} (bp : 0<b) (dp : 0<d) (lo : 74≤s)
    (small : b*d<256) (eq : (b*s+16)*(256-b*d)=(b+8)^4)
    (m : 16*s-8*(b+16)-d=A*b) (h : (A+8)*s-b-24=X^2*8) : False := by
  have top : b≤255 := by nlinarith only [small,bp,show 1≤d by omega]
  let i : Fin 255 := ⟨(b-1).toNat,by omega⟩
  have ei : (i.val:ℤ)+1=b := by dsimp [i];omega
  have l : d.toNat ≤ 255/(i.val+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    zify
    rw [Int.toNat_of_nonneg dp.le,ei,mul_comm]
    omega
  have e := table i ⟨(d-1).toNat,by omega⟩
  change reject (i.val+1) (((d-1).toNat:ℤ)+1) = true at e
  rw [ei,show ((d-1).toNat:ℤ)+1=d by omega] at e
  have n : (b+8)^4-16*(256-b*d)=s*(b*(256-b*d)) := by linarith only [eq]
  have kp : 0<b*(256-b*d) := mul_pos bp (by omega)
  unfold reject at e
  dsimp only at e
  rw [n,Int.mul_ediv_cancel _ kp.ne',m,Int.mul_ediv_cancel _ bp.ne',h,
    Int.mul_ediv_cancel _ (by decide : (8:ℤ)≠0),sq,Int.sqrt_eq,Int.natAbs_sq] at e
  simp [sq,lo.not_gt] at e

#print axioms negative
end ErdosWoods.Three.Benelux.Dividing.Nine
