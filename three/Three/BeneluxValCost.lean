import Three.BeneluxValFifth

/-! # Explicit version of the sixth-power multiplier bound -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared.Val

def cost (s U V W : ℕ) :=
  ((s+1)^3 / ends s U V W) * ((s-2)^5 / ((s-2)^5).gcd V)

private theorem reduce {a V b : ℕ} (ha : 0<a) (h : a ∣ V*b) :
    a / a.gcd V ∣ b := by
  have gp := Nat.gcd_pos_of_pos_left V ha
  apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) gp,←mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

theorem Frame.cost_bound {x y s U V W : ℕ} (F : Frame x y s U V W) :
    s < 1154 * cost s U V W ∨ s^6 < 19000*(x+1)^2*cost s U V W := by
  have lo := F.lower
  let b := (s-2)^5 / ((s-2)^5).gcd V
  have bp : 0<b := Nat.div_pos (Nat.le_of_dvd (Nat.pow_pos (by omega)) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left V (Nat.pow_pos (by omega)))
  have k : (s-2)^5 ∣ V*b := by
    exact ((Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ V)
      (Nat.gcd_pos_of_pos_left V (Nat.pow_pos (by omega)))).mp (dvd_refl b)).trans
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (dvd_refl b))
  have a : ends s U V W ∣ (s+1)^3 :=
    (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 3)
  have ap := Nat.pos_of_dvd_of_pos a (by positivity)
  have cp : 0 < cost s U V W :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by positivity) a) ap) bp
  have cl : debt s U V W ∣ cost s U V W := Nat.mul_dvd_mul dvd_rfl
    (reduce (Nat.pow_pos (by omega)) ((pow_dvd_pow _ (by decide : 3≤5)).trans k))
  by_cases c : s < 1154 * cost s U V W
  · exact .inl c
  exact .inr (F.partial_saturation cp cl
    (k.trans (Nat.mul_dvd_mul_left V (dvd_mul_left _ _))) (Nat.le_of_not_lt c))

end ErdosWoods.Three.Benelux.Shared.Val
