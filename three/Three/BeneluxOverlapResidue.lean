import Three.BeneluxOverlapPair
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq

/-!
# Quadratic residue restrictions on classes of matching columns

If p is an odd prime in one column, the other two entries in a
different column coincide modulo p and are nonzero there. Their
squarefree product representative must be a nonzero quadratic residue.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Overlap

/-- Every odd prime at one position tests both remaining square classes. -/
theorem residue {x y i j p d b : ℕ} (hi : i < 3) (hj : j < 3) (ne : i ≠ j)
    (hp : p.Prime) (h : 2 < p) (px : p ∣ x+i) (py : p ∣ y+i)
    (eq : b^2*d = (x+j)*(y+j)) :
    ∃ t : Fin p, t.val^2%p = d%p ∧ d%p ≠ 0 := by
  have avoid : ¬p ∣ x+j := by
    intro bad
    rcases lt_or_gt_of_ne ne with lt|lt
    · have dif : p ∣ j-i := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub bad px
      have := Nat.le_of_dvd (by omega : 0 < j-i) dif
      omega
    · have dif : p ∣ i-j := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub px bad
      have := Nat.le_of_dvd (by omega : 0 < i-j) dif
      omega
  have eqm : x+j ≡ y+j [MOD p] :=
    (Nat.ModEq.add_right_cancel' i ((Nat.modEq_zero_iff_dvd.mpr px).trans
      (Nat.modEq_zero_iff_dvd.mpr py).symm)).add_right _
  have red : b^2*d ≡ (x+j)^2 [MOD p] := by
    rw [eq, pow_two]
    exact (Nat.ModEq.refl _).mul eqm.symm
  have good : ¬p ∣ b^2*d := by
    intro bad
    exact avoid (hp.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp
      (red.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad))))
  have cb := hp.coprime_iff_not_dvd.mpr
    (show ¬p ∣ b from fun f => good (dvd_mul_of_dvd_left (dvd_pow f (by decide : 2 ≠ 0)) _))
  obtain ⟨m,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime cb.symm hp.one_lt
  have im : b*m ≡ 1 [MOD p] := inv.trans (Nat.mod_eq_of_lt hp.one_lt).symm
  refine ⟨⟨(x+j)*m%p,Nat.mod_lt _ hp.pos⟩,?_,fun z =>
    good (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero z) _)⟩
  change ((x+j)*m%p)^2%p = d%p
  rw [←Nat.pow_mod]
  have final : ((x+j)*m)^2 ≡ d [MOD p] := by
    calc
      ((x+j)*m)^2 = (x+j)^2 * m^2 := mul_pow _ _ _
      _ ≡ (b^2*d)*m^2 [MOD p] := red.symm.mul_right _
      _ = (b*m)^2*d := by ring
      _ ≡ 1^2*d [MOD p] := (im.pow 2).mul_right d
      _ = d := by simp
  exact final

/-- d and e represent two different columns. -/
def passes (d e : ℕ) : Prop :=
  (3 ∣ d → e%3 = 1) ∧ (5 ∣ d → e%5 = 1 ∨ e%5 = 4) ∧
  (7 ∣ d → e%7 = 1 ∨ e%7 = 2 ∨ e%7 = 4)

instance (d e : ℕ) : Decidable (passes d e) := by unfold passes; infer_instance

theorem passed {x y i j d e a b : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (hi : i < 3) (hj : j < 3) (ne : i ≠ j)
    (eqi : a^2*d = (x+i)*(y+i)) (eqj : b^2*e = (x+j)*(y+j)) :
    passes d e := by
  have test (p : ℕ) (hp : p.Prime) (gt : 2 < p) (pd : p ∣ d) :
      ∃ t : Fin p, t.val^2%p = e%p ∧ e%p ≠ 0 := by
    have pr : p ∣ (x+i)*(y+i) := eqi ▸ dvd_mul_of_dvd_right pd _
    have t : p ∣ x+i ↔ p ∣ y+i := by
      exact ⟨fun w => Nat.dvd_of_mem_primeFactors ((same i hi).subset
        (Nat.mem_primeFactors.mpr ⟨hp,w,by omega⟩)), fun w =>
        Nat.dvd_of_mem_primeFactors ((same i hi).symm.subset
          (Nat.mem_primeFactors.mpr ⟨hp,w,by omega⟩))⟩
    have px := (hp.dvd_mul.mp pr).elim id t.mpr
    exact residue hi hj ne hp gt px (t.mp px) eqj
  refine ⟨fun d3 => ?_,fun d5 => ?_,fun d7 => ?_⟩
  · obtain ⟨t,u,v⟩ := test 3 (by decide) (by decide) d3
    rw [←u] at v ⊢
    exact (by decide : ∀ z : Fin 3, z.val^2%3 ≠ 0 → z.val^2%3 = 1) t v
  · obtain ⟨t,u,v⟩ := test 5 (by decide) (by decide) d5
    rw [←u] at v ⊢
    exact (by decide : ∀ z : Fin 5, z.val^2%5 ≠ 0 → z.val^2%5 = 1 ∨ z.val^2%5 = 4) t v
  · obtain ⟨t,u,v⟩ := test 7 (by decide) (by decide) d7
    rw [←u] at v ⊢
    exact (by decide : ∀ z : Fin 7, z.val^2%7 ≠ 0 →
      z.val^2%7 = 1 ∨ z.val^2%7 = 2 ∨ z.val^2%7 = 4) t v

#print axioms passed
end ErdosWoods.Three.Benelux.Overlap
