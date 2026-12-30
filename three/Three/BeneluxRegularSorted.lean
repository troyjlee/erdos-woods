import Three.BeneluxRegularEleven
import Three.BeneluxRegularRatio
import Three.BeneluxRegularDoubleJumps

/-! # A common index lower bound in the regular case -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Regular

private theorem reduce_five (t a k : ℕ) :
    (pair t a k).1 ≡ (pair (t%5) (a%5) k).1 [MOD 5] ∧
    (pair t a k).2 ≡ (pair (t%5) (a%5) k).2 [MOD 5] := by
  induction k with
  | zero => exact ⟨(Nat.mod_modEq a 5).symm,.refl _⟩
  | succ k h =>
    rw [pair_step,pair_step (t%5)]
    have u := (Nat.mod_modEq t 5).symm
    exact ⟨h.1.add (u.mul (h.2.add (u.mul h.1))),h.2.add (u.mul h.1)⟩

private theorem outside13 {R S a t : ℕ} (e : a+1=t) (low : t%8=1)
    (f : (R*S)^2 ≡ 1 [MOD 5]) (b : pair t a 13=(R^2,S^2)) : False := by
  obtain ⟨p,q⟩ := reduce_five t a 13
  rw [b] at p q
  rw [mul_pow] at f
  have u : (pair (t%5) (a%5) 13).1 * (pair (t%5) (a%5) 13).2 ≡ 1 [MOD 5] :=
    (p.mul q).symm.trans f
  have j : R^2 ≡ (pair (t%5) (a%5) 13).1 [MOD 5] := p
  rw [Nat.ModEq,Nat.pow_mod] at j
  have h : t%5=4 := by
    have check : ∀ v w : Fin 5,
        (pair ((v.val+1)%5) v.val 13).1 * (pair ((v.val+1)%5) v.val 13).2 ≡ 1 [MOD 5] →
        w.val^2%5=(pair ((v.val+1)%5) v.val 13).1%5 → (v.val+1)%5=4 := by decide +kernel
    rw [show t%5=(a%5+1)%5 by omega] at j u ⊢
    exact check ⟨a%5,by omega⟩ ⟨R%5,by omega⟩ u j
  exact no_thirteen (S:=S) e (by omega) (by rw [b])

theorem sorted_index {R S t : ℕ} (tp : 0<t) (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2)
    (ev : 2∣R*S → 10∣R*S)
    (od : (R*S)%2=1 → t%2=1 → (R*S)^2 ≡ 1 [MOD 5]) :
    ∃ a k : ℕ, 1≤a ∧ pair t a k=(R^2,S^2) ∧ 17≤k ∧
      (t%2=1 → 19≤k) := by
  by_cases te : t%2=0
  · obtain ⟨a,k,p,b,l,_⟩ := even_orbit tp te rp sp cop eq
    exact ⟨a,k,p,b,l,by omega⟩
  by_cases x : 2∣R*S
  · obtain ⟨k,b,l,j⟩ := long_index (by omega) rp sp cop (ev x) eq
    have ne : k≠11 := by
      rintro rfl;exact eleven_odd (by omega) (congrArg Prod.fst b)
    exact ⟨1,k,by decide,b,by omega,by omega⟩
  obtain ⟨low,_,a,k,e,b,index,l⟩ := second_seed (by omega) rp sp cop (by omega) eq
  have ne : k≠13 := by
    rintro rfl;exact outside13 e low (od (by omega) (by omega)) b
  have ap : 1≤a := by
    by_contra! h
    rw [show a=0 by omega,show t=1 by omega] at b
    have u (n : ℕ) : pair 1 0 (n+1)=pair 1 1 n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pair_step,ih,pair_step 1 1 n]
    rw [show k=k-1+1 by omega,u] at b
    have j := index_odd (t:=1) (a:=1) (k:=k-1) (S:=S) (by decide) (by omega) (by rw [b])
    omega
  exact ⟨a,k,ap,b,by omega,by omega⟩

theorem regular_orbit {x y R S s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (ex : x+1=R*S) (cop : R.Coprime S)
    (rp : 1<R) (sp : 1<S) (mid : y+1=(x+1)*R^8)
    (gap : y-x=x*(x+1)*(x+2)*s) {t : ℤ}
    (eq : (R:ℤ)^4-S^4=t*((x:ℤ)*(x+2))) :
    ∃ a k : ℕ, 1≤a ∧ 17≤k ∧ (t%2=1 → 19≤k) ∧
      ((pair t.natAbs a k=(R^2,S^2) ∧
          (R^2)^2+t.natAbs=(S^2)^2+t.natAbs*R^2*S^2) ∨
       (pair t.natAbs a k=(S^2,R^2) ∧
          (S^2)^2+t.natAbs=(R^2)^2+t.natAbs*S^2*R^2)) := by
  have p : 0<t.natAbs := by
    have ne : t≠0 := by
      intro z
      rw [z,zero_mul,sub_eq_zero] at eq
      have e := Nat.pow_left_inj (by decide : 4≠0) |>.mp (by exact_mod_cast eq : R^4=S^4)
      rw [e,Nat.coprime_self] at cop
      omega
    omega
  have ev : 2∣R*S → 10∣R*S := by
    intro u
    have := sixty hx lt same l r ex cop rp sp mid gap (by omega)
    omega
  have od : (R*S)%2=1 → t.natAbs%2=1 → (R*S)^2 ≡ 1 [MOD 5] := by
    intro xo to1
    have os : s%2=1 := by
      by_contra no
      have e : (R:ℤ)^4-S^4=t*(((x+1:ℕ):ℤ)^2-1) := by push_cast;linarith only [eq]
      have := (double_half hx lt ex mid gap (by omega) (by omega) e).1
      omega
    rw [←ex]
    exact (odd_jumps hx lt same l r ex cop rp sp mid gap (by omega) os).2.1
  have e : (R:ℤ)^4-S^4=t*(((R*S:ℕ):ℤ)^2-1) := by rw [←ex];push_cast;linarith only [eq]
  push_cast at e
  rcases le_total 0 t with h|h
  · have g : (R^2)^2+t.natAbs=(S^2)^2+t.natAbs*R^2*S^2 := by
      zify;rw [abs_of_nonneg h];linarith only [e]
    obtain ⟨a,k,u,b,q,w⟩ := sorted_index p rp sp cop g ev od
    exact ⟨a,k,u,q,by omega,.inl ⟨b,g⟩⟩
  have g : (S^2)^2+t.natAbs=(R^2)^2+t.natAbs*S^2*R^2 := by
    zify;rw [abs_of_nonpos h];linarith only [e]
  rw [mul_comm R S] at ev od
  obtain ⟨a,k,u,b,q,w⟩ := sorted_index p sp rp cop.symm g ev od
  exact ⟨a,k,u,q,by omega,.inr ⟨b,g⟩⟩

#print axioms sorted_index
#print axioms regular_orbit
end ErdosWoods.Three.Benelux.Regular
