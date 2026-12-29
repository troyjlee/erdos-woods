import Three.Benelux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounding the endpoint drop via two distinct prime factors of the quotient. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Edge

private theorem bad₁ (u : ℕ) : ¬5 ∣ 8+u^2 ∧ ¬7 ∣ 8+u^2 := by
  have h : ∀ i : Fin 35, (8+i.val^2)%5 ≠ 0 ∧ (8+i.val^2)%7 ≠ 0 := by decide
  have h' := h ⟨u%35, Nat.mod_lt _ (by decide)⟩
  have a : (8+(u%35)^2)%5 ≠ 0 := h'.1
  have b : (8+(u%35)^2)%7 ≠ 0 := h'.2
  rw [Nat.add_mod, Nat.pow_mod, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 35)] at a
  rw [Nat.add_mod, Nat.pow_mod, Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 35)] at b
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod];exact a
  · rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod];exact b

private theorem bad₂ (u : ℕ) : ¬3 ∣ 8+2*u^2 := by
  have h : ∀ i : Fin 3, (8+2*i.val^2)%3 ≠ 0 := by decide
  have h' := h ⟨u%3, Nat.mod_lt _ (by decide)⟩
  change (8+2*(u%3)^2)%3 ≠0 at h'
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] at h'
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  exact h'

private theorem ten {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (pd : p ∣ m) (qd : q ∣ m) (miss : ¬3 ∣ m) : 10 ≤ p*q := by
  have aux (a : ℕ) (ha : a.Prime) (ad : a ∣ m) : a=2 ∨ 5 ≤ a := by
    have h := ha.two_le
    have n3 : a ≠ 3 := fun e => miss (e ▸ ad)
    have n4 : a ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ ha)
    omega
  rcases aux p hp pd with h|h
  · exact Nat.mul_le_mul hp.two_le ((aux q hq qd).resolve_left (by omega))
  · exact Nat.mul_le_mul h hq.two_le

theorem slope {p q r u : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (pos : 0 < r) (ev : 2 ∣ u → 2 ∣ r)
    (pd : p ∣ 8+r*u^2) (qd : q ∣ 8+r*u^2) : 20 ≤ r*(p*q) := by
  rcases (show r=1 ∨ r=2 ∨ r=3 ∨ 4≤r by omega) with rfl|rfl|rfl|big
  · rw [one_mul] at pd qd ⊢
    have odd : ¬ 2 ∣ 8+u^2 := by
      intro h
      have eu := Nat.prime_two.dvd_of_dvd_pow
        ((Nat.dvd_add_iff_right (by decide : 2 ∣ 8)).mpr h)
      exact (by decide : ¬2 ∣ 1) (ev eu)
    obtain ⟨n5,n7⟩ := bad₁ u
    have aux (a : ℕ) (ha : a.Prime) (ad : a ∣ 8+u^2) : a=3 ∨ 9 ≤ a := by
      have h := ha.two_le
      have a2 : ¬ 2 ∣ a := fun d => odd (d.trans ad)
      have a5 : a ≠ 5 := fun e => n5 (e ▸ ad)
      have a7 : a ≠ 7 := fun e => n7 (e ▸ ad)
      omega
    have h := aux p hp pd
    have h' := aux q hq qd
    rcases h with l|l
    · exact (by decide : 20 ≤ 3*9).trans (Nat.mul_le_mul (by omega) (by omega))
    · exact (by decide : 20 ≤ 9*3).trans (Nat.mul_le_mul l (by omega))
  · exact Nat.mul_le_mul_left 2 (ten hp hq ne pd qd (bad₂ u))
  · have h := ten hp hq ne pd qd (by omega)
    omega
  · have small : 6 ≤ p*q := by
      rcases lt_or_gt_of_ne ne with h|h
      · exact Nat.mul_le_mul hp.two_le (show 3≤q from hp.two_le.trans_lt h)
      · exact Nat.mul_le_mul (show 3≤p from hq.two_le.trans_lt h) hq.two_le
    exact (by decide : 20 ≤ 4*6).trans (Nat.mul_le_mul big small)

#print axioms slope
end ErdosWoods.Three.Benelux.Reverse.Edge
