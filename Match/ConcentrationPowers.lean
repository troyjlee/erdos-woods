import Match.ConcentrationScaled

/-! # Centers that are sums or differences of two powers of one prime -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1200
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders

private theorem cofactor_size {R X M : ℕ} (rp : 0<R) (mp : 0<M)
    (large : 2^454≤X) (u : X≤2*R*M) (small : R^5<2^59*X) : X^2≤M^3 := by
  have xp : 0<X := by omega
  have l := log_le_log (by positivity : (0:ℝ)<2^454) (show (2:ℝ)^454≤X by exact_mod_cast large)
  have a := log_le_log (by positivity : (0:ℝ)<X) (show (X:ℝ)≤2*R*M by exact_mod_cast u)
  have c := log_lt_log (by positivity : (0:ℝ)<(R:ℝ)^5)
    (show (R:ℝ)^5<2^59*X by exact_mod_cast small)
  rw [log_pow] at l
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at a
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at c
  have goal : (X:ℝ)^2≤(M:ℝ)^3 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow]
    norm_num only [Nat.cast_ofNat] at l c ⊢
    linarith only [a,c,l,log_two_gt_d9]
  exact_mod_cast goal

private theorem selected_size {x y q b : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (qr : q.Prime) (dx : q^b∣x+1)
    (sel : 10*(x+1).factorization q ≤ (y+1).factorization q) :
    (q^b)^5 < 2^59*(x+1) := by
  have d := highPart_full qr sel
  have k := (qr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp dx
  have le := Nat.le_of_dvd (highPart_pos _ _) ((Nat.pow_dvd_pow _ k).trans d)
  exact (Nat.pow_le_pow_left le 5).trans_lt (match_high_upper lt same div).2

theorem match_concentration_cofactor {x y p a k L : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (ap : 0<a)
    (center : x+1=p^a*L) (large : (x+1)^2≤(p^k)^3)
    (cong : L^2 ≡ 1 [MOD p^k]) :
    let E := tenExcess (x+1) (y+1)
    x+1 < 2^454*(E/p^(E.factorization p))^5 := by
  have pp : 0<p^a := Nat.pow_pos pr.pos
  have ple : 2≤p^a := pr.two_le.trans (Nat.le_self_pow ap.ne' _)
  have dx : p^a∣x+1 := ⟨L,center⟩
  have ve := (pr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp dx
  apply match_concentration_scaled lt same div pr (r:=a*2+k) (a:=p^a) (by decide : 0<1)
  · rw [max_eq_left (by omega : 1≤p^a)]
    calc
      _ ≤ (p^a)^7*(p^a)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ple 7)
      _ = p^(9*a) := by rw [←pow_add,←pow_mul,Nat.mul_comm a]
      _ ≤ _ := Nat.pow_le_pow_right pr.pos (by omega)
  · rw [max_eq_left (by omega : 1≤p^a),pow_add,pow_mul,mul_pow,mul_comm ((x+1)^2)]
    exact Nat.mul_le_mul_left _ large
  · rw [one_mul,center,mul_pow,pow_add,pow_mul]
    simpa only [mul_one] using cong.mul_left' ((p^a)^2)

theorem match_concentration_powers {x y p a k L : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (ap : 0<a)
    (center : x+1=p^a*L) (neighbor : L=p^k+1 ∨ L+1=p^k) :
    let E := tenExcess (x+1) (y+1)
    x+1 < 2^454*(E/p^(E.factorization p))^5 := by
  intro E
  by_contra! big
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨nz,_,_⟩ := SinglePrime.strong lt same div pr gap (by omega) big
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  have ep : 0<E := tenExcess_pos yp
  have e : 0<E.factorization p :=
    Nat.pos_of_ne_zero (fun h => by change 1<p^(E.factorization p) at nz;rw [h,pow_zero] at nz;omega)
  unfold E at e
  rw [tenExcess_factorization xp yp] at e
  have small := selected_size lt same div pr (show p^a∣x+1 from ⟨L,center⟩) (by omega)
  have large : 2^454≤x+1 := by
    have d := (pr.pow_dvd_iff_le_factorization ep.ne').mpr (le_refl (E.factorization p))
    have f := Nat.div_pos (Nat.le_of_dvd ep d) (Nat.pow_pos pr.pos)
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos f)) big
  have mp : 0<p^k := Nat.pow_pos pr.pos
  have u : x+1≤2*p^a*p^k := by
    rw [center,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have high := cofactor_size (Nat.pow_pos pr.pos) mp large u small
  apply (match_concentration_cofactor lt same div pr ap center high _).not_ge big
  rcases neighbor with h|h
  · apply (show L ≡ 1 [MOD p^k] by rw [h];simp [Nat.ModEq]).pow 2 |>.trans
    simp [Nat.ModEq]
  apply Nat.ModEq.add_right_cancel' L
  rw [pow_two,show L*L+L=L*(L+1) by ring,add_comm 1,h]
  simp [Nat.ModEq]

#print axioms match_concentration_cofactor
#print axioms match_concentration_powers
end ErdosWoods.Three
