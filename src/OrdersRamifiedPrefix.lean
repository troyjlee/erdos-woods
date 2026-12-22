import OrdersRamified

/-!
# Coefficient congruences from arbitrary ramified prefixes

After t complete turns and r further digits, the first r
coefficients have one more known residue digit.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Digit
open scoped Classical
variable {D F : Type} [CommRing D] [Field F] {N b n : ℕ} (p : Digit D F N)

def pack (b : ℕ) (x : Fin b → D) :=
  ∑ i, p.constant b (x i) * p.T b ^ i.val

theorem repr_scaled (hb : 0 < b) (x : p.Fiber b) (a : D) (k : Fin b) :
    (p.basis hb).repr (p.constant b a*x) k = a*(p.basis hb).repr x k := by
  rw [show p.constant b a*x = a • x by rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]]
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem repr_T (hb : 0 < b) (i k : Fin b) :
    (p.basis hb).repr (p.T b ^ i.val) k = if i=k then 1 else 0 := by
  rw [←p.basis_apply hb,Module.Basis.repr_self,Finsupp.single_apply]

theorem repr_low (hb : 0 < b) (j : ℕ) (k : Fin b) (hj : j<k.val) :
    (p.basis hb).repr (p.T b ^ j) k = 0 := by
  have ne : (⟨j,hj.trans k.isLt⟩ : Fin b) ≠ k := fun e => hj.ne (congrArg Fin.val e)
  exact (p.repr_T hb ⟨j,hj.trans k.isLt⟩ k).trans (ite_eq_right ne)

theorem repr_high (hb : 0 < b) (j : ℕ) (k : Fin b) (hu : b ≤ j) (hj : j < b+k.val) :
    (p.basis hb).repr (p.T b ^ j) k = 0 := by
  have e : p.T b ^ j = p.constant b p.pi * p.T b ^ (j-b) := by
    rw [←p.T_eq, ←pow_add, Nat.add_sub_of_le hu]
  rw [e]
  rw [p.repr_scaled,p.repr_low hb _ _ (by omega),mul_zero]

theorem read_slot (hb : 0 < b) (i : Fin b) (x : Fin b → D) :
    (p.basis hb).repr (p.T b ^ (b-1-i.val) * p.pack b x) ⟨b-1,by omega⟩ = x i := by
  rw [pack,Finset.mul_sum,map_sum,Finsupp.finsetSum_apply]
  simp only [mul_left_comm (p.T b ^ _),p.repr_scaled,←pow_add]
  rw [Finset.sum_eq_single i]
  · have h := p.repr_T hb ⟨b-1,by omega⟩ ⟨b-1,by omega⟩
    rw [show b-1-i.val+i.val=b-1 by omega]
    simp only [ite_true] at h
    rw [h,mul_one]
  · intro j _ hj
    rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => hj (Fin.ext e)) with ht|ht
    · rw [p.repr_low hb _ _ (by dsimp; omega),mul_zero]
    · rw [p.repr_high hb _ _ (by omega) (by dsimp; omega),mul_zero]
  · simp

theorem T_divides (hb : 0 < b) (x : Fin b → D) (n t : ℕ) (i : Fin b)
    (h : p.T b ^ n ∣ p.pack b x) (hs : b*t ≤ n + (b-1-i.val)) :
    p.pi^t ∣ x i := by
  have hh : p.constant b (p.pi^t) ∣ p.T b ^ (b-1-i.val) * p.pack b x := by
    rw [map_pow,←p.T_eq,←pow_mul,mul_comm _ (p.pack b x)]
    exact (pow_dvd_pow (p.T b) hs).trans (by rw [pow_add]; exact mul_dvd_mul_right h _)
  obtain ⟨z,hz⟩ := hh
  exact ⟨(p.basis hb).repr z ⟨b-1,by omega⟩,by
    rw [←p.read_slot hb i x,hz,p.repr_scaled]⟩

theorem prefix_coeff (hb : 0 < b) {x : Fin b → D} {t r : ℕ}
    (h : p.T b ^ (b*t+r) ∣ p.pack b x) (i : Fin b) :
    p.pi^(t+if i.val<r then 1 else 0) ∣ x i := by
  apply p.T_divides hb _ _ _ i h
  split <;> simp only [Nat.mul_add,mul_one,mul_zero] <;> omega

#print axioms prefix_coeff
end ErdosWoods.Comparison.Orders.Tree.Digit
