import Three.BeneluxSixthCheck
import Mathlib.Data.Int.ModEq

/-!
# Large arguments in the sixth-degree approximation

Write 14336 A = u + j h. The upper bound A < 8 h restricts j to
[0, 114688). Odd h is invertible modulo 16384, and A ≡ 1 modulo 8
determines j modulo 16384. Thus each possible h dividing u² gives at
most seven candidates. The enumeration uses divisor pairs of u.
-/

set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 400000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

private def start (u h : ℤ) : ℤ :=
  let r := 1-h^2
  (14336-u)*h*(1+r+r^2+r^3+r^4)%16384

private def test (u A : ℤ) : Bool :=
  8*A^12 % (A^12+16*A^11-(polynomial A-2*u)^2) != 0

private def probe (u h j : ℤ) : Bool :=
  let t := u+j*h
  t%14336 != 0 || decide (t < 16385*14336) || test u (t/14336)

private def group (u h : ℤ) : Bool :=
  let j := start u h
  probe u h j && probe u h (j+16384) && probe u h (j+32768) &&
    probe u h (j+49152) && probe u h (j+65536) &&
    probe u h (j+81920) && probe u h (j+98304)

private def row (u : ℕ) : Bool :=
  Turn.fourth (fun h => h%2 != 1 || decide (h < 2049) || group u h) u 2

private theorem rows0 : block row 171730 60 = true := by decide +kernel
private theorem rows1 : block row 171790 60 = true := by decide +kernel
private theorem rows2 : block row 171850 60 = true := by decide +kernel
private theorem rows3 : block row 171910 60 = true := by decide +kernel
private theorem rows4 : block row 171970 60 = true := by decide +kernel
private theorem rows5 : block row 172030 60 = true := by decide +kernel
private theorem rows6 : block row 172090 60 = true := by decide +kernel
private theorem rows7 : block row 172150 41 = true := by decide +kernel

private theorem row_at {u : ℕ} (lo : 171730≤u) (hi : u≤172190) : row u = true := by
  by_cases u0 : u < 171790
  · exact block_at (by omega) u0 rows0
  by_cases u1 : u < 171850
  · exact block_at (by omega) u1 rows1
  by_cases u2 : u < 171910
  · exact block_at (by omega) u2 rows2
  by_cases u3 : u < 171970
  · exact block_at (by omega) u3 rows3
  by_cases u4 : u < 172030
  · exact block_at (by omega) u4 rows4
  by_cases u5 : u < 172090
  · exact block_at (by omega) u5 rows5
  by_cases u6 : u < 172150
  · exact block_at (by omega) u6 rows6
  exact block_at (by omega) (by omega) rows7

private theorem inverse {u h A j : ℤ} (res : A%8=1) (odd : h%2=1)
    (eq : 14336*A=u+j*h) : j%16384=start u h := by
  have d : (8:ℤ)∣1-h^2 := by
    have r : (h^2)%8=1 := by
      rw [sq,Int.mul_emod]
      rcases (show h%8=1 ∨ h%8=3 ∨ h%8=5 ∨ h%8=7 by omega) with a|a|a|a <;> rw [a] <;> decide
    omega
  let b := h*(1+(1-h^2)+(1-h^2)^2+(1-h^2)^3+(1-h^2)^4)
  have t : (16384:ℤ)∣(1-h^2)^5 := (by decide : (16384:ℤ)∣8^5).trans (pow_dvd_pow_of_dvd d _)
  have r : (16384:ℤ)∣14336-14336*A := by omega
  have g : (16384:ℤ)∣(14336-u)*b-j := by
    obtain ⟨a,ha⟩ := r
    obtain ⟨c,hc⟩ := t
    refine ⟨a*b-c*j,?_⟩
    have w := congrArg (fun v => v*b) eq
    have y := congrArg (fun v => v*b) ha
    have l := congrArg (fun v => v*j) hc
    unfold b at *
    linarith only [w,y,l]
  simp only [start]
  rw [mul_assoc (14336-u)]
  exact Int.modEq_iff_dvd.mpr g

theorem wide {u A h : ℤ} (lo : 171730≤u) (hi : u≤172190) (ap : 16385≤A)
    (res : A%8=1) (odd : h%2=1) (bound : A<8*h) (dv : h∣u^2) (mod : h∣14336*A-u) :
    ¬ A^12+16*A^11-(polynomial A-2*u)^2 ∣ 8*A^12 := by
  have d : h.toNat∣u.toNat^2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_pow,Int.toNat_of_nonneg (by omega : 0≤h),Int.toNat_of_nonneg (by omega : 0≤u)]
    exact dv
  have f := row_at (by omega : 171730≤u.toNat) (by omega)
  have t := Turn.fourth_at (by omega : 0<u.toNat) d f
  have p : group u.toNat h.toNat = true := by
    simpa [show h.toNat%2=1 by omega,show ¬h.toNat<2049 by omega] using t
  rw [Int.toNat_of_nonneg (by omega : 0≤u),Int.toNat_of_nonneg (by omega : 0≤h)] at p
  obtain ⟨j,e⟩ := mod
  have eq : 14336*A=u+j*h := by rw [mul_comm j];omega
  have jp : 0≤j := by
    by_contra! neg
    have := mul_neg_of_neg_of_pos neg (show 0<h by omega)
    omega
  have jl : j<114688 := by
    by_contra! large
    have := mul_le_mul_of_nonneg_right large (show 0≤h by omega)
    omega
  have jv := inverse res odd eq
  let a := start u h
  have val : j=a ∨ j=a+16384 ∨ j=a+32768 ∨ j=a+49152 ∨
      j=a+65536 ∨ j=a+81920 ∨ j=a+98304 := by unfold a;omega
  have g : probe u h j = true := by
    simp only [group,Bool.and_eq_true] at p
    rcases val with h|h|h|h|h|h|h <;> rw [h] <;> tauto
  unfold probe at g
  rw [←eq] at g
  have t : test u A = true := by
    simpa [show ¬14336*A < 234895360 by omega] using g
  intro div
  unfold test at t
  rw [Int.emod_eq_zero_of_dvd div] at t
  contradiction

#print axioms wide
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
