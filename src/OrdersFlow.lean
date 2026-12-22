import OrdersPulse

/-!
# Simultaneous phase placement from finite-order independence
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Phase
open Real Finset
open scoped Classical

variable {ι : Type} {m : ℕ} {R δ z x y t : ℝ}
variable [Fintype ι] (r a : ι → ℝ)


def tone (i : Mode m) : ℝ := (i.val : ℝ) - m

theorem silent (i : Mode m) : tone i = 0 ↔ i = center m := by
  rw [tone,sub_eq_zero,Nat.cast_inj]
  exact ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩

def cycle (m : ℕ) (t : ℝ) := ∏ i, pulse m ((t-a i)/r i)
def frequency (j : ι → Mode m) : ℝ := ∑ i, tone (j i)/r i
def coeff (j : ι → Mode m) : ℂ :=
  ∏ i, weight (j i) * wave (tone (j i)*(-a i/r i))

def Independent (m : ℕ) : Prop :=
  ∀ j : ι → Mode m, frequency r j = 0 → j = fun _ => center m

theorem expand_cycle (t : ℝ) :
    cycle r a m t = ∑ j : ι → Mode m, coeff r a j * wave (frequency r j*t) := by
  simp_rw [cycle,pulse_sum]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff,frequency,Finset.sum_mul,wave_sum,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_assoc,←wave_add]
  congr 2
  unfold tone
  ring

theorem center_cost :
    (1/(2*m+1:ℝ))^Fintype.card ι ≤ ‖coeff r a (fun _ => center m)‖ := by
  simp only [coeff,norm_prod,norm_mul,wave_norm,mul_one,prod_const,card_univ]
  exact pow_le_pow_left₀ (by positivity) (center_lower m) _

theorem detect (h : Independent r m)
    (hδ : 0 ≤ δ)
    (hN : exp (-4*m*δ^2) < (1/(2*m+1:ℝ))^Fintype.card ι)
    (N : ℝ) : ∃ t ≥ N, ∀ i, ∃ k : ℤ, |(t-a i)/r i - k| < δ := by
  by_contra! he
  have hle (t : ℝ) (ht : N ≤ t) : ‖cycle r a m t‖ ≤ exp (-4*m*δ^2) := by
    obtain ⟨i,hi⟩ := he t ht
    rw [cycle,norm_prod]
    refine le_trans ?_ (decay (hi (round ((t-a i)/r i))) hδ)
    simpa using prod_le_prod_of_subset_of_le_one₀
      (f:=fun j => ‖pulse m ((t-a j)/r j)‖) (singleton_subset_iff.mpr (mem_univ i))
      (fun _ _ => norm_nonneg _) (fun _ _ _ => pulse_le _)
  let j₀ : ι → Mode m := fun _ => center m
  have hf : frequency r j₀ = 0 := by simp [frequency,tone,j₀,center]
  apply hN.not_ge
  refine (center_cost r a).trans (remove (univ.erase j₀) (frequency r)
    (fun j hj he => (mem_erase.mp hj).1 (h j he)) (coeff r a) _ N ?_)
  intro t ht
  have h' := hle t ht
  rw [expand_cycle,←Finset.add_sum_erase _ _ (mem_univ j₀),hf,zero_mul,wave_zero,mul_one] at h'
  exact h'

#print axioms detect
end ErdosWoods.Comparison.Orders.Tree.Phase
