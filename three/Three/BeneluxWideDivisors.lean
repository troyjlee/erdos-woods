import Three.BeneluxFifthDivisors
import Mathlib.Data.Int.ModEq

/-!
# Divisors in the nineteenth-power comparison

Write P for mainPart. The gcd h of A² and P(A)+2u divides u², and
1280 A = u + j h. When A < 8 h this leaves 0 ≤ j < 10240.
Since A ≡ 1 mod 8 and h is odd, j is fixed modulo 2048.
-/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 10000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Fifth

private def start (u h : ℤ) : ℤ :=
  let r := 1-h^2
  (1280-u)*h*(1+r+r^2+r^3)%2048

private def probe (u h j : ℤ) : Bool :=
  let t := u+j*h
  t%1280 != 0 || decide (t < 129*1280) || test u (t/1280)

private def group (u h : ℤ) : Bool :=
  let j := start u h
  probe u h j && probe u h (j+2048) && probe u h (j+4096) &&
    probe u h (j+6144) && probe u h (j+8192)

private def outer (u g : ℕ) : Bool :=
  g%2 == 0 || decide (g < 5) || dividesAll (fun c => group u (g*c : ℕ)) g

private def wideRows : ℕ → Bool
  | 0 => true
  | j+1 =>
    let u := 12950+j
    ((u%4 != 1 && u%4 != 2) || dividesAll (outer u) u) && wideRows j

private theorem wideChecked : wideRows 1551 = true := by decide +kernel

private theorem wideAt {N u : ℕ} (lo : 12950≤u) (le : u<12950+N)
    (par : u%4=1 ∨ u%4=2) (h : wideRows N = true) : dividesAll (outer u) u = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [wideRows,Bool.and_eq_true] at h
    by_cases e : u=12950+n
    · rw [←e] at h
      rcases par with p|p <;> simpa [p] using h.1
    exact ih (by omega) h.2

private theorem groupAt {u h : ℕ} (lo : 12950≤u) (le : u≤14500)
    (par : u%4=1 ∨ u%4=2) (hp : 17≤h) (odd : h%2=1) (dv : h∣u^2) :
    group u h = true := by
  let g := h.gcd u
  have gd : g∣h := Nat.gcd_dvd_left _ _
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have d : h∣g^2 := by
    unfold g
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) dv
  have lg : 5≤g := by
    have n := Nat.le_of_dvd (Nat.pow_pos gp) d
    by_contra! bad
    linarith only [hp,n,Nat.pow_le_pow_left (show g≤4 by omega) 2]
  have og : ¬g%2=0 := by
    intro h
    have := dvd_trans (show 2∣g by omega) gd
    omega
  have f := divides_at (by omega : 0<u) (show g∣u from Nat.gcd_dvd_right _ _)
    (wideAt lo (by omega) par wideChecked)
  unfold outer at f
  rw [show g%2=1 by omega] at f
  simp [lg.not_gt] at f
  obtain ⟨c,hc⟩ := gd
  rw [hc,sq] at d
  have m := divides_at gp (Nat.dvd_of_mul_dvd_mul_left gp d) f
  rwa [hc,Nat.cast_mul]

private theorem inverse {u h A j : ℤ} (res : A%8=1) (odd : h%2=1)
    (eq : 1280*A=u+j*h) : j%2048=start u h := by
  have d : (8:ℤ)∣1-h^2 := by
    have r : (h^2)%8=1 := by
      rw [sq,Int.mul_emod]
      rcases (show h%8=1 ∨ h%8=3 ∨ h%8=5 ∨ h%8=7 by omega) with a|a|a|a <;> rw [a] <;> decide
    omega
  let b := h*(1+(1-h^2)+(1-h^2)^2+(1-h^2)^3)
  have t : (2048:ℤ)∣(1-h^2)^4 := (by decide : (2048:ℤ)∣8^4).trans (pow_dvd_pow_of_dvd d _)
  have r : (2048:ℤ)∣1280-1280*A := by omega
  have g : (2048:ℤ)∣(1280-u)*b-j := by
    obtain ⟨a,ha⟩ := r
    obtain ⟨c,hc⟩ := t
    refine ⟨a*b-c*j,?_⟩
    have w := congrArg (fun v => v*b) eq
    have y := congrArg (fun v => v*b) ha
    have l := congrArg (fun v => v*j) hc
    unfold b at *
    linarith only [w,y,l]
  simp only [start]
  rw [mul_assoc (1280-u)]
  exact Int.modEq_iff_dvd.mpr g

theorem wide {u A h : ℤ} (lo : 12950≤u) (le : u≤14500)
    (par : u%4=1 ∨ u%4=2) (ap : 129≤A) (res : A%8=1) (big : A<8*h)
    (odd : h%2=1) (dv : h∣u^2) (e : h∣1280*A-u) : test u A = true := by
  have d : h.toNat∣u.toNat^2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_pow,Int.toNat_of_nonneg (by omega : 0≤h),Int.toNat_of_nonneg (by omega : 0≤u)]
    exact dv
  have p := groupAt (by omega : 12950≤u.toNat) (by omega) (by omega) (by omega) (by omega) d
  rw [Int.toNat_of_nonneg (by omega : 0≤u),Int.toNat_of_nonneg (by omega : 0≤h)] at p
  obtain ⟨j,e⟩ := e
  have eq : 1280*A=u+j*h := by rw [mul_comm j];omega
  have jp : 0≤j := by
    by_contra! neg
    have := mul_neg_of_neg_of_pos neg (show 0<h by omega)
    omega
  have jl : j<10240 := by
    by_contra! large
    have := mul_le_mul_of_nonneg_right large (show 0≤h by omega)
    omega
  have jv := inverse res odd eq
  let a := start u h
  have val : j=a ∨ j=a+2048 ∨ j=a+4096 ∨ j=a+6144 ∨ j=a+8192 := by unfold a;omega
  have g : probe u h j = true := by
    simp only [group,Bool.and_eq_true] at p
    rcases val with h|h|h|h|h <;> rw [h] <;> tauto
  unfold probe at g
  rw [←eq] at g
  simpa [show ¬1280*A < 165120 by omega] using g

#print axioms wide
end ErdosWoods.Three.Benelux.Dividing.Nine.Fifth
