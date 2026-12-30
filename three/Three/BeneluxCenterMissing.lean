import Three.BeneluxVietaSquare

/-!
# Missing primes in complementary factors of X⁸

For D = X² and V = 1+h(D−1), the identity
D+1−h = (D+1)V−hD² puts D and 1−h on the Vieta conic
whenever V divides D⁴. If every prime of X occurs in V, the
covered-square theorem now forces X to divide V.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing
open Vieta

theorem conic_parameter {D V W h : ℤ} (v : V=1+h*(D-1)) (prod : V*W=D^4) :
    ∃ z : ℤ, (D+(1-h))^2 = z*V := by
  refine ⟨(D+1)^2*V-2*h*(D+1)*D^2+h^2*W,?_⟩
  have e : D+(1-h)=(D+1)*V-h*D^2 := by rw [v];ring
  rw [e]
  linear_combination -h^2*prod

private theorem missing {X V W : ℕ} (xp : 0<X) (prod : V*W=X^8)
    (nd : ¬ X ∣ V) {h : ℤ} (v : (V:ℤ)=1+h*((X:ℤ)^2-1)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ X ∧ ¬p ∣ V := by
  have vp : 0 < V := Nat.pos_of_mul_pos_right (prod ▸ (by positivity : 0<X^8))
  have n : N (X^2 : ℤ) (1-h) = V := by unfold N;rw [v];ring
  have np : ¬ (X^2 : ℤ) ∣ (V:ℤ) := by
    exact_mod_cast (fun d : X^2∣V => nd ((dvd_pow_self X (by decide : 2≠0)).trans d))
  have nz : 1-h≠0 := by
    intro e
    rw [e] at n
    apply np
    rw [←n]
    simp [N]
  have f : (X^2 : ℤ)+(1-h) ≠ 0 := by
    intro e
    have a : 1-h=-(X^2 : ℤ) := by linarith only [e]
    apply np
    rw [←n,a]
    exact ⟨(X^2 : ℤ),by unfold N;ring⟩
  have pr : (V:ℤ)*W=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  obtain ⟨z,eq⟩ := conic_parameter v pr
  have pos : 0<z := pos_of_mul_pos_left (eq ▸ sq_pos_of_ne_zero f) (by omega : 0≤(V:ℤ))
  have law : Law z (X^2 : ℤ) (1-h) := by unfold Law;rw [n];exact eq
  by_contra! all
  apply np
  rw [←n]
  apply covered_square xp pos law nz
  intro p hp hd
  rw [n]
  exact_mod_cast all p hp (hp.dvd_of_dvd_pow (by exact_mod_cast hd : p∣X^2))

theorem missing_both {X V W h : ℕ} (xp : 0<X) (prod : V*W=X^8)
    (nv : ¬ X ∣ V) (nw : ¬ X ∣ W) (v : V=1+h*(X^2-1)) :
    (∃ p : ℕ, p.Prime ∧ p ∣ X ∧ ¬p ∣ V) ∧ (∃ q : ℕ, q.Prime ∧ q ∣ X ∧ ¬q ∣ W) := by
  zify [show 1≤X^2 by nlinarith] at v
  refine ⟨missing xp prod nv v,?_⟩
  let D := (X:ℤ)^2
  have w : (W:ℤ)=1+(D^3+D^2+D+1-h*(W:ℤ))*(D-1) := by
    have pr : (V:ℤ)*W=D^4 := by unfold D;rw [←pow_mul];exact_mod_cast prod
    change (V:ℤ)=1+h*(D-1) at v
    linarith only [pr,congrArg (fun u : ℤ => u*W) v]
  exact missing xp ((mul_comm W V).trans prod) nw w

#print axioms missing_both
end ErdosWoods.Three.Benelux.Dividing
