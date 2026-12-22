import SelectedInteraction

/-!
# The squared-order different contribution

The complementary local parameter is charged once for each square of
a multiplicity. Sum over the support of the packet itself, then transfer
to the two columns. Together with the scalar contacts this gives the
full finite term in the relative height comparison.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open NumberField Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ErdosWoods.Comparison.Orders.Symmetric
open ErdosWoods.Comparison.Four.Spectral (Size)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- The sum over the distinct slots of a list, retaining all multiplicities. -/
def different (P : Prism p K) (L : List (Slot p K)) : ℝ :=
  ∑ i ∈ L.toFinset, P.w i (P.coeta i) * (L.count i:ℝ)^2

def fee (P : Prism p K) (L : List (Slot p K)) : ℝ :=
  interaction P L / 2 + different P L / 4

omit [NumberField K] in
theorem packet_sum (s : Size) (j : Bool ≃ (K →+* ℂ_[p])) {u : ℝ} (hu : 1 ≤ u)
    (f : Slot p K → ℕ → ℝ) (h : ∀ x, f x 0 = 0) :
    (∑ x ∈ (packet s p j u).toFinset, f x ((packet s p j u).count x)) =
      ∑ b : Bool, ∑ i ∈ range 10, f (i,j b) (multiplicity s p b i u) := by
  let S := (univ : Finset Bool) ×ˢ range 10
  let e := fun x : Bool × ℕ => (x.2,j x.1)
  have inj : Function.Injective e := by
    intro x y eq
    exact Prod.ext (j.injective (congrArg Prod.snd eq)) (congrArg Prod.fst eq)
  have sub : (packet s p j u).toFinset ⊆ S.image e := by
    intro x hx
    have hi := packet_index s p j hu (List.mem_toFinset.mp hx)
    refine mem_image.mpr ⟨(j.symm x.2,x.1),mem_product.mpr
      ⟨mem_univ _,mem_range.mpr hi⟩,?_⟩
    simp [e]
  rw [sum_subset sub]
  · rw [sum_image inj.injOn,sum_product]
    simp only [e,packet_count s p j _ hu]
  intro x _ hx
  rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hx),h]

variable {t : ℚ} {E : Type} [Field E] [NumberField E] (r : Radicals t E)
  (P : Prism p r.coeff) (ι : E →+* ℂ_[p]) (s : Size)

theorem coeta_total (b : Bool) :
    Total 1 p.val (fun u => ∑ i ∈ range 10,
      P.w (i,r.branch ι b) (P.coeta (i,r.branch ι b)) * (multiplicity s p b i u:ℝ)^2)
      (log p.val * (Local.delta p.val * Four.Spectral.Finite.square s (power b))) := by
  refine (((squarePeriod_total s p b).scale (Local.delta p.val)).scale (log p.val)).replace ?_
  intro u
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [discount P _ (r.coeta_exact P (i,r.branch ι b))]
  simp only
  ring

theorem different_total :
    Total 1 p.val (fun u => different P (packet s p (r.branch ι) u))
      (log p.val * ∑ b : Bool, Local.delta p.val * Four.Spectral.Finite.square s (power b)) := by
  rw [Finset.mul_sum]
  refine (Total.sum univ _ _ (fun b _ => coeta_total r P ι s b)).onBand
    (by exact_mod_cast p.prop.one_le) ?_
  intro u hu
  exact (packet_sum s (r.branch ι) hu.1 (fun i m => P.w i (P.coeta i) * (m:ℝ)^2)
    (fun i => by simp)).symm

theorem fee_total :
    Total 1 p.val (fun u => fee P (packet s p (r.branch ι) u))
      (log p.val * Prices.fee s p.val) := by
  have ht := ((interaction_total r P ι s).scale (1/2)).add
    ((different_total r P ι s).scale (1/4))
  have eq : (fun u => fee P (packet s p (r.branch ι) u)) =
      fun u => (1/2) * interaction P (packet s p (r.branch ι) u) +
        (1/4) * different P (packet s p (r.branch ι) u) := by
    funext u
    unfold fee
    ring
  rw [eq,Prices.fee]
  convert ht using 1
  ring

#print axioms different_total
#print axioms fee_total
end ErdosWoods.Comparison.Orders.Haar
