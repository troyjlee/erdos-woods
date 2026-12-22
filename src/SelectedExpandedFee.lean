import SelectedExpansion

/-!
# Fee of the expanded packet

The scalar interaction acquires one unit of the change of different and
the diagonal sum acquires two. With coefficients 1/2 and 1/4 the full
fee acquires exactly the same correction as the packet volume.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open Real Haar
open ErdosWoods.Comparison.Four.Spectral (Size)
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

omit [NumberField F] in
theorem diagonal_sum (L : List (Slot p F)) (c : Slot p F → ℝ) :
    (L.map fun i => (L.count i:ℝ) * c i).sum =
      ∑ i ∈ L.toFinset, c i * (L.count i:ℝ)^2 := by
  rw [sum_list_map_count]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul,mul_comm (c i),pow_two,mul_assoc]
  apply congrArg (fun n : ℕ => (n:ℝ) * (L.count i * c i))
  exact List.countP_congr (fun _ _ => by simp only [beq_iff_eq])

theorem fee_perm (P : Prism p F) {L M : List (Slot p F)} (h : L.Perm M) :
    fee P L = fee P M := by
  have hfin : L.toFinset = M.toFinset := by ext; simp only [List.mem_toFinset,h.mem_iff]
  simp only [fee,interaction_perm _ h,Haar.different,hfin,h.count_eq]

variable [IsGalois ℚ E]

section
variable (m : Restriction f P Q) (h : Homogeneous Q) {d : ℕ}
  (hd : ∀ i : Slot p F, (block f i).length = d)

include h hd in
theorem different_expand (P : Prism p F) (L : List (Slot p F)) :
    Haar.different Q (expand f L) = d * (Haar.different P L + 2 * correction E P L) := by
  unfold Haar.different correction
  rw [← diagonal_sum (expand f L) (fun i => Q.w i (Q.coeta i)),
    sum_expand hd L _ (fun i => (L.count i:ℝ) * (Descent.different p E / (p.val:ℝ)^i.1))
      (fun j => by rw [expand_count,h.coeta]; rfl),
    diagonal_sum L (fun i => Descent.different p E / (p.val:ℝ)^i.1),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by unfold excess; ring

include m h hd in
theorem fee_expand (L : List (Slot p F)) :
    fee Q (expand f L) = d * (fee P L + correction E P L) := by
  rw [fee,interaction_expand m h hd,different_expand h hd P,fee]
  ring

end

variable {t : ℚ} (r : Radicals t E) (P : Prism p r.coeff)
  (ι : E →+* ℂ_[p]) (s : Size)
  (m : Restriction r.coeff.val.toRingHom P Q) (h : Homogeneous Q)

include m h in
theorem fee_expand_total (L : ℝ → List (Slot p r.coeff))
    (hL : ∀ u, (L u).Perm (packet s p (r.branch ι) u)) :
    Total 1 p.val (fun u => fee Q (expand r.coeff.val.toRingHom (L u)))
      (r.lifts.degree * (log p.val * Prices.fee s p.val + change s p E)) := by
  refine (((fee_total r P ι s).add (correction_total r P ι s)).scale _).replace ?_
  intro u
  rw [fee_expand m h (block_length r ι),fee_perm _ (hL u),correction_perm E P (hL u)]

end ErdosWoods.Comparison.Orders.Descent
