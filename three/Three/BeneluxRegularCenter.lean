import Three.BeneluxRegularThree
import Three.BeneluxRegularSupport

/-! # Every even center on the regular branch is divisible by sixty -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Regular

private theorem at_one (t k : ℕ) :
    (pair t 1 k).1 ≡ 1 [MOD t] ∧ (pair t 1 k).2 ≡ 1 [MOD t] := by
  induction k with
  | zero => exact ⟨.refl _,.refl _⟩
  | succ k h =>
    rw [pair_step]
    constructor
    · exact (Nat.ModEq.add (Nat.ModEq.refl _) (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_right _ _))).trans h.1
    exact (Nat.ModEq.add (Nat.ModEq.refl _) (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_right _ _))).trans h.2

private theorem first_seed {R S t : ℕ} (rp : 1<R) (sp : 1<S) (cop : R.Coprime S)
    (even : 2∣R*S) (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) :
    12∣R*S ∧ t%2=1 ∧ (t:ℤ)∣((R*S:ℕ):ℤ)^2-1 := by
  have a := Nat.prime_two.dvd_mul.mp even
  have b : ¬(2∣R ∧ 2∣S) := fun h =>
    Nat.prime_two.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
  have odd : t%2=1 := by
    by_contra h
    have c : (R^2)^2%2=(S^2)^2%2 := by
      have d : 2∣t*R^2*S^2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _
      omega
    rcases (show R%2=0 ∧ S%2=1 ∨ R%2=1 ∧ S%2=0 by omega) with ⟨u,v⟩|⟨u,v⟩ <;>
      rw [Nat.pow_mod,Nat.pow_mod R,Nat.pow_mod (S^2),Nat.pow_mod S,u,v] at c <;> contradiction
  obtain ⟨d,k,e,alt⟩ := parity odd rp sp cop eq
  have seed : 4∣R*S ∧ d=1 ∧ k%2=1 := by
    rcases alt with h|h|h
    · exact ⟨dvd_mul_of_dvd_right h.2.2.1 _,h.2.2.2,by omega⟩
    · exact ⟨dvd_mul_of_dvd_left h.2.2.1 _,h.2.2.2,by omega⟩
    have hh := h.2.2.1
    have u : R^2%2=S^2%2 := by omega
    rw [Nat.pow_mod,Nat.pow_mod S] at u
    rcases (show R%2=0 ∧ S%2=1 ∨ R%2=1 ∧ S%2=0 by omega) with ⟨i,j⟩|⟨i,j⟩ <;>
      rw [i,j] at u <;> contradiction
  rcases seed with ⟨div,rfl,ko⟩
  have pr : (pair t 1 k).1*(pair t 1 k).2=(R*S)^2 := by rw [e,mul_pow]
  have := trace_three odd ko pr
  have u : (R*S)^2 ≡ 1 [MOD t] := by
    rw [←pr];simpa using (at_one t k).1.mul (at_one t k).2
  refine ⟨by omega,odd,?_⟩
  simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr u.symm)

theorem even_multiple {R S : ℕ} {t : ℤ} (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (even : 2∣R*S)
    (eq : (R:ℤ)^4-S^4=t*(((R*S:ℕ):ℤ)^2-1)) :
    12∣R*S ∧ t%2=1 ∧ t∣((R*S:ℕ):ℤ)^2-1 := by
  rcases le_total 0 t with p|p
  · have h := first_seed (t:=t.natAbs) rp sp cop even (by
      push_cast at eq;zify; rw [abs_of_nonneg p];linarith only [eq])
    rw [Int.natCast_natAbs,abs_of_nonneg p] at h
    exact ⟨h.1,by omega,h.2.2⟩
  have h := first_seed (t:=t.natAbs) sp rp cop.symm ((mul_comm R S) ▸ even) (by
    push_cast at eq;zify;rw [abs_of_nonpos p];linarith only [eq])
  rw [mul_comm S R,Int.natCast_natAbs,abs_of_nonpos p,neg_dvd] at h
  exact ⟨h.1,by omega,h.2.2⟩

theorem sixty {x y R S s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x∣y) (right : x+2∣y+2)
    (ex : x+1=R*S) (cop : R.Coprime S) (rp : 1<R) (sp : 1<S)
    (mid : y+1=(x+1)*R^8) (gap : y-x=x*(x+1)*(x+2)*s) (even : 2∣x+1) :
    60∣x+1 := by
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  obtain ⟨t,e,rad,_⟩ := support hx lt same l r ex mid rfl gap
  have id : ((x+1:ℕ):ℤ)^2-1=(x:ℤ)*(x+2) := by push_cast;ring
  rw [←id] at e
  have k := even_multiple (t:=t) rp sp cop (ex ▸ even) (by rw [←ex];exact e)
  rw [←ex] at k
  have me : U*W*(x*(x+2))+1=R^16*(x+1)^2 := by
    rw [show 16=8*2 by rfl,pow_mul]
    calc
      _ = (y+1)^2 := by
        have p := congrArg₂ (fun a b : ℕ => a*b) l r
        linarith only [p]
      _ = _ := by rw [mid];ring
  have five : (5:ℤ)∣((x+1:ℕ):ℤ) := by
    apply forced_five (S:=S) (M:=U*W) (by exact_mod_cast ex)
      (by rw [id];positivity) (by omega) k.2.1 k.2.2 e
    · rw [id];zify at me;push_cast;linarith only [me]
    intro p h
    have d : p∣x*(x+2) := (Finset.dvd_prod_of_mem (fun q : ℕ => q) h).trans
      (rad.trans (Nat.gcd_dvd_right _ _))
    rw [id]
    exact_mod_cast d
  omega

#print axioms sixty
end ErdosWoods.Three.Benelux.Regular
