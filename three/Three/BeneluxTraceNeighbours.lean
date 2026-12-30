import Three.BeneluxTraceTriple

/-!
# Splitting at the square root of the neighbouring difference

At m = 2k+1 write S = U(k+1)+U(k), and suppose
U(m)−U(m−1) = b². Then S divides (|b|−1)(|b|+1).
Neither sign can account for all but a small factor of S:
|b| lies strictly between U(k+1)−U(k) and U(k+1).
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

namespace U

private theorem grows {z : ℤ} (pos : 0<z) (k : ℕ) (kp : 0<k) :
    (z+1)*U z k < U z (k+1) ∧ 1≤U z k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  have g := U.growth (z:=z) (by omega) k
  have a := U.cast z pos k
  have b := U.cast z pos (k+1)
  rw [U.eq_3]
  rw [Nat.succ_eq_add_one,add_mul,add_mul]
  omega

theorem neighbours {z b : ℤ} {k : ℕ} (pos : 0<z) (kp : 0<k)
    (sq : U z (2*k+1)-U z (2*k)=b^2) :
    U z (k+1)-U z k < |b| ∧ |b| < U z (k+1) ∧
    b^2-1=z*U z k*(U z (k+1)+U z k) := by
  rw [(U.doubling z k).1,(U.doubling z k).2] at sq
  obtain ⟨a,p⟩ := grows pos k kp
  have lo : 0<U z k := by omega
  have d : U z k < U z (k+1) :=
    lt_trans (by nlinarith : U z k < (z+1)*U z k) a
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have j := pow_le_pow_left₀ (abs_nonneg b) h 2
    rw [sq_abs] at j
    nlinarith only [sq,j,show 0<z*(U z k)^2 by positivity]
  · by_contra! h
    have j := pow_le_pow_left₀ (show 0≤U z (k+1) by omega) h 2
    rw [sq_abs] at j
    nlinarith only [sq,j,mul_lt_mul_of_pos_right a lo,mul_pos lo (lo.trans d)]
  linear_combination -sq + U.pell z k

theorem split_neighbours {z b : ℤ} {k : ℕ} (pos : 0<z) (ev : 2∣z) (kp : 0<k)
    (sq : U z (2*k+1)-U z (2*k)=b^2) :
    ∃ g h : ℕ, (↑(g*h):ℤ)=U z (k+1)+U z k ∧ g.Coprime h ∧
      (g:ℤ)∣|b|-1 ∧ (h:ℤ)∣|b|+1 ∧ z<2*(g:ℤ) ∧ z<2*(h:ℤ) := by
  obtain ⟨lower,upper,e⟩ := neighbours pos kp sq
  obtain ⟨l,p⟩ := grows pos k kp
  let S := U z (k+1)+U z k
  have ds : S∣(|b|-1)*(|b|+1) := by
    rw [mul_comm,←sq_sub_sq,sq_abs,one_pow,e]
    exact dvd_mul_left _ _
  obtain ⟨G,H,g1,h1,prod⟩ := Int.dvd_mul.mp ds
  let g := G.natAbs
  let h := H.natAbs
  have g1' : (g:ℤ)∣|b|-1 := Int.natAbs_dvd.mpr g1
  have h1' : (h:ℤ)∣|b|+1 := Int.natAbs_dvd.mpr h1
  have sg : z*U z k < S := by unfold S;linarith
  have sp : 0<S := lt_trans (mul_pos pos (by omega)) sg
  have gh : (↑(g*h):ℤ)=S := by
    rw [show g*h=(G*H).natAbs by rw [Int.natAbs_mul],prod,Int.natCast_natAbs,
      abs_of_pos sp]
  have sg1 : (g:ℤ)∣S := by rw [←gh];push_cast;exact dvd_mul_right _ _
  have sh1 : (h:ℤ)∣S := by rw [←gh];push_cast;exact dvd_mul_left _ _
  have lg : (g:ℤ)≤2*U z k := by
    have j := dvd_sub sg1 g1'
    unfold S at j
    exact (Int.le_of_dvd (by omega) j).trans (by omega)
  have lh : (h:ℤ)≤2*U z k := by
    have j := dvd_sub sh1 h1'
    unfold S at j
    exact (Int.le_of_dvd (by omega) j).trans (by omega)
  refine ⟨g,h,gh,?_,g1',h1',?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro q hq qg qh
    have dl := dvd_sub ((by exact_mod_cast qh : (q:ℤ)∣h).trans h1')
      ((by exact_mod_cast qg : (q:ℤ)∣g).trans g1')
    have d2 : (q:ℤ)∣2 := by convert dl using 1;ring
    have dt := dvd_sub ((by exact_mod_cast qg : (q:ℤ)∣g).trans sg1)
      ((d2.trans ev).trans (U.residue z k))
    have one : (q:ℤ)∣1 := by
      convert dvd_sub dt (dvd_mul_of_dvd_left d2 (U z k)) using 1
      unfold S;ring
    exact hq.not_dvd_one (by exact_mod_cast one)
  · push_cast at gh
    by_contra! bad
    nlinarith only [sg,gh,mul_le_mul_of_nonneg_left lh (Int.natCast_nonneg g),
      mul_le_mul_of_nonneg_right bad (show 0≤U z k by omega)]
  push_cast at gh
  by_contra! bad
  nlinarith only [sg,gh,mul_le_mul_of_nonneg_left lg (Int.natCast_nonneg h),
    mul_le_mul_of_nonneg_right bad (show 0≤U z k by omega)]

#print axioms split_neighbours
end U
end ErdosWoods.Three.Benelux.Vieta
