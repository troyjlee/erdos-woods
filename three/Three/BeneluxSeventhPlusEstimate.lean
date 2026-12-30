import Three.BeneluxTurnLimits
import Three.BeneluxSeventhCheck

/-! # Uniform rational approximation at exponent 27 -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Plus

private def Bounds (A C R : ℤ) : Prop :=
  let P := (A+13)*(polynomial A+2*2162688)-2*28114944
  let W := (A+13)^2*(A^14+16*A^13)
  let E := 4*C*A^7*(A+13)
  4*2^32*(A+13)^2 < C^2*A^3 ∧ 0 < P-2*R ∧
    (P-2*R)^2 < W-E ∧ W+E < (P+2*R)^2

private theorem bounds129 {A : ℤ} (ap : 129≤A) : Bounds A 12710 75000 := by
  let q := A-129
  have qp : 0≤q := by unfold q;omega
  unfold Bounds
  dsimp only
  unfold polynomial
  rw [show A=q+129 by unfold q;ring]
  refine ⟨sub_pos.mp ?_,?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

private theorem bounds65537 {A : ℤ} (ap : 65537≤A) : Bounds A 514 710 := by
  let q := A-65537
  have qp : 0≤q := by unfold q;omega
  unfold Bounds
  dsimp only
  unfold polynomial
  rw [show A=q+65537 by unfold q;ring]
  refine ⟨sub_pos.mp ?_,?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity


private theorem estimate {A C R z k : ℤ} (ap : 0<A) (cp : 0<C) (rp : 0<R)
    (bound : Bounds A C R) (small : k^2 < 2^32*A^11)
    (eq : z^2=A^14+16*A^13-8*k) :
    let P := (A+13)*(polynomial A+2*2162688)-2*28114944
    P-2*R < (A+13)*|z| ∧ (A+13)*|z| < P+2*R := by
  obtain ⟨h,lp,lo,hi⟩ := bound
  let P := (A+13)*(polynomial A+2*2162688)-2*28114944
  have lim : 2*|k| *(A+13)<C*A^7 := by
    by_contra! bad
    have a := pow_le_pow_left₀ (by positivity) bad 2
    rw [mul_pow (2*|k|),mul_pow 2,sq_abs] at a
    linarith only [a,mul_lt_mul_of_pos_right h (show 0<A^11 by positivity),
      mul_lt_mul_of_pos_right small (show 0<(A+13)^2 by positivity)]
  have l : -2*k*(A+13)<C*A^7 := by
    linarith only [lim,mul_le_mul_of_nonneg_right (neg_le_abs k) (show 0≤A+13 by positivity)]
  have u : 2*k*(A+13)<C*A^7 := by
    linarith only [lim,mul_le_mul_of_nonneg_right (le_abs_self k) (show 0≤A+13 by positivity)]
  have e := congrArg (fun v : ℤ => (A+13)^2*v) eq
  have g : 0<A+13 := by omega
  constructor
  · by_contra! bad
    have a := pow_le_pow_left₀ (by positivity) bad 2
    rw [mul_pow (A+13),sq_abs] at a
    linarith only [e,lo,a,mul_lt_mul_of_pos_left u g]
  by_contra! bad
  have upper : 0<P+2*R := by
    unfold P
    linarith only [lp,rp]
  have a := pow_le_pow_left₀ upper.le bad 2
  rw [mul_pow (A+13),sq_abs] at a
  unfold P at a
  linarith only [e,hi,a,mul_lt_mul_of_pos_left l g]

theorem bracket {A z k : ℤ} (ap : 129≤A) (res : A%8=1) (small : k^2 < 2^32*A^11)
    (eq : z^2=A^14+16*A^13-8*k) :
    ∃ d : ℤ, |z|=polynomial A+2*(2162688-d) ∧
      28039944≤(A+13)*d ∧ (A+13)*d≤28189944 ∧
      (65537≤A → 28114234≤(A+13)*d ∧ (A+13)*d≤28115654) := by
  have a : A%2=1 := by omega
  have p (n : ℕ) : A^n%2=1 := by
    induction n with
    | zero => rw [pow_zero];decide
    | succ n ih => rw [pow_succ,Int.mul_emod,a,ih];decide
  have even : (|z|^2)%2=1 := by rw [sq_abs,eq];have := p 14;omega
  have odd : |z|%2=1 := by
    rw [sq,Int.mul_emod] at even
    by_contra h
    rw [show |z|%2=0 by omega] at even
    contradiction
  obtain ⟨d,h⟩ : (2:ℤ) ∣ polynomial A+2*2162688-|z| := by
    unfold polynomial; have := p 7; omega
  have e : |z|=polynomial A+2*(2162688-d) := by omega
  obtain ⟨l,u⟩ := estimate (by omega) (by decide) (by decide) (bounds129 ap) small eq
  rw [e] at l u
  refine ⟨d,e,by linarith only [u],by linarith only [l],?_⟩
  intro ha
  obtain ⟨l,u⟩ := estimate (by omega) (by decide) (by decide) (bounds65537 ha) small eq
  rw [e] at l u
  exact ⟨by linarith only [u],by linarith only [l]⟩

#print axioms bracket
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Plus
