import Three.BeneluxSixthCheck

/-!
# A narrow interval for the sixth-degree quotient

Put d = 172032 − u. The two leading terms of the loss polynomial
are 2162688 (A − 5) A⁴. The correction +13 cancels the next term
when comparing (A + 13) times this loss with the sixth-degree
polynomial, whose leading terms are (A + 8) A⁵.

This places (A + 13) d in a fixed interval of 37 integers. Enumerate
those integers and their small divisors d, checking the quotient
only after testing integrality and the residue of A.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

private def loss (A : ℤ) : ℤ :=
  2162688*A^5-10813440*A^4+80740352*A^3-645922816*A^2+4932501504*A-29595009024

private theorem estimates {A u : ℤ} (ap : 16385≤A) (lo : 171730≤u) (hi : u≤172190) :
    let P := polynomial A - 172032 - u
    A^6 ≤ P ∧ 2162688*P ≤ (A+13)*loss A ∧ (A+13)*loss A ≤ 2162689*P := by
  let v := A-16385
  have vp : 0≤v := by unfold v;omega
  dsimp only
  unfold polynomial loss
  rw [show A=v+16385 by unfold v;ring]
  constructor
  · apply le_trans _ (sub_le_sub_left hi _)
    apply sub_nonneg.mp; ring_nf; positivity
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left lo _) (by decide : (0:ℤ)≤2162688))
    apply sub_nonneg.mp; ring_nf; positivity
  · apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hi _) (by decide : (0:ℤ)≤2162689))
    apply sub_nonneg.mp; ring_nf; positivity

private theorem window {A u k : ℤ} (ap : 16385≤A) (lo : 171730≤u) (hi : u≤172190)
    (ne : u≠172032) (small : 262144*|k|≤A^6)
    (eq : (polynomial A-2*u)^2=A^12+16*A^11-8*k) :
    let d := 172032-u
    1≤d ∧ d≤131 ∧ 2162670≤(A+13)*d ∧ (A+13)*d≤2162706 := by
  let d := 172032-u
  let P := polynomial A - 172032 - u
  obtain ⟨l,m,h⟩ := estimates ap lo hi
  have e : d*P=loss A-2*k := by
    unfold d P loss polynomial
    unfold polynomial at eq
    linarith only [eq]
  have p : 0<P := lt_of_lt_of_le (pow_pos (by omega : 0<A) 6) l
  have q : 0<A+13 := by omega
  have low : 131072*2162688 ≤ 131072*((A+13)*d)+(A+13) := by
    apply le_of_mul_le_mul_right _ p
    have le : 262144*k≤P := le_trans (mul_le_mul_of_nonneg_left (le_abs_self k)
      (by decide : (0:ℤ)≤262144)) (small.trans l)
    change 2162688*P≤(A+13)*loss A at m
    linarith only [m,mul_le_mul_of_nonneg_left le q.le,
      congrArg (fun v : ℤ => (A+13)*v) e]
  have high : 131072*((A+13)*d) ≤ 131072*2162689+(A+13) := by
    apply le_of_mul_le_mul_right _ p
    have le : 262144*(-k)≤P := le_trans (mul_le_mul_of_nonneg_left (neg_le_abs k)
      (by decide : (0:ℤ)≤262144)) (small.trans l)
    change (A+13)*loss A≤2162689*P at h
    linarith only [h,mul_le_mul_of_nonneg_left le q.le,
      congrArg (fun v : ℤ => (A+13)*v) e]
  have pos : 1≤d := by
    by_contra! bad
    have t : d≤ -1 := by unfold d at *;omega
    have := mul_le_mul_of_nonneg_left t q.le
    omega
  have t := le_mul_of_one_le_right q.le pos
  have b := mul_le_mul_of_nonneg_right (show 16398≤A+13 by omega) (by omega : 0≤d)
  change 1≤d ∧ d≤131 ∧ 2162670≤(A+13)*d ∧ (A+13)*d≤2162706
  omega

private def entry (c d : ℕ) : Bool :=
  let A := c/d-13
  c%d != 0 || A%8 != 1 || check (172032-d) A

private theorem table : block (fun c => block (entry c) 1 131) 2162670 37 = true := by
  decide +kernel

private theorem checked {A d : ℕ} (res : A%8=1) (p : 1≤d) (h : d≤131)
    (l : 2162670≤(A+13)*d) (u : (A+13)*d≤2162706) :
    check (172032-d) A = true := by
  have r := block_at (i:=(A+13)*d) l (by omega) table
  have t := block_at (i:=d) p (by omega) r
  simpa [entry,Nat.mul_div_cancel _ p,res] using t

theorem narrow {A u k : ℤ} (ap : 16385≤A) (res : A%8=1) (lo : 171730≤u) (hi : u≤172190)
    (ne : u≠172032) (small : 262144*|k|≤A^6) (dvd : k∣A^12)
    (eq : (polynomial A-2*u)^2=A^12+16*A^11-8*k) : False := by
  obtain ⟨p,h,l,r⟩ := window ap lo hi ne small eq
  let d := 172032-u
  have ha : (A.toNat:ℤ)=A := by omega
  have hd : (d.toNat:ℤ)=172032-u := by unfold d;omega
  have t := checked (A:=A.toNat) (d:=d.toNat) (by omega) (by omega) (by omega)
    (by zify;rw [ha,hd];exact l) (by zify;rw [ha,hd];exact r)
  have hu : (↑(172032-d.toNat:ℕ):ℤ)=u := by omega
  unfold check at t
  rw [ha,hu,show A^12+16*A^11-(polynomial A-2*u)^2=8*k by linarith only [eq],
    Int.emod_eq_zero_of_dvd (mul_dvd_mul_left 8 dvd)] at t
  contradiction

#print axioms narrow
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
