import Three.BeneluxTightChecked
import Three.BeneluxTightSound

/-! Exclusion of simultaneous square and cube forms with the residual bounds. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Tight

theorem no_joint {X Y Z W A r D I C t E J d K L : ℕ} (u : Form X Y 2 A r D I)
    (v : Form Z W 3 C t E J) (j : Joint A r C d K L X)
    (k : K=A*r^2*I) (l : L=C^2*t^3*J) (ai : A*I ≤ 16)
    (kr : K*(D*I^40)^4 < 2^340 ∨ (K*(D*I^40)^6 < 2^520 ∧ K < 2^180))
    (cj : C^2*J ≤ 58^2)
    (ls : L*(E^2*J^40)^6 < 2^766 ∨ (L*(E^2*J^40)^9 < 2^1174 ∧ L < 2^400)) : False := by
  have h : C ≤ 58 := by
    have h' : C^2 ≤ 58^2 := (le_mul_of_one_le_right (Nat.zero_le _) v.pi).trans cj
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h'
  exact Traversal.eliminate u v j k l ai kr cj ls (Traversal.checked v.wide h)

#print axioms no_joint
end ErdosWoods.Three.Benelux.Tight
