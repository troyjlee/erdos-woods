import SelectedAbsolute
import SelectedExtensions
import SelectedBranches
import SelectedPairs

/-!
# Change of contacts for a whole list

The correction is a square in the request multiplicity. This accounts
simultaneously for unordered interactions between lifts of one request
and for interactions between different occurrences of that request.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

theorem block_length {t : ℚ} [IsGalois ℚ E] (r : Radicals t E)
    (ι : E →+* ℂ_[p]) (i : Slot p r.coeff) :
    (block r.coeff.val.toRingHom i).length = r.lifts.degree := by
  obtain ⟨s,σ⟩ := i
  obtain ⟨b,rfl⟩ := (r.branch ι).surjective σ
  rw [block,List.length_map,length_toList,← r.lifts.count b]
  symm
  have hc (g : Gal(E/ℚ)) :
      (embeddings ι g).comp r.coeff.val.toRingHom = r.branch ι (r.col g) :=
    (r.branch_col ι g).symm
  apply card_bij (fun g _ => embeddings ι g)
  · intro g hg
    rw [mem_fibre,hc]
    exact congrArg _ (mem_filter.mp hg).2
  · exact fun _ _ _ _ h => (embeddings ι).injective h
  · intro τ hτ
    obtain ⟨g,rfl⟩ := (embeddings ι).surjective τ
    rw [mem_fibre,hc] at hτ
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,(r.branch ι).injective hτ⟩,rfl⟩

omit [NumberField F] in
theorem block_sum {i : Slot p F} (g : Slot p E → ℝ) (x : ℝ)
    (hg : ∀ j, restrictSlot f j = i → g j = x) :
    ((block f i).map g).sum = (block f i).length * x := by
  rw [List.map_congr_left (g := fun _ => x) (fun j hj => hg j (mem_block.mp hj))]
  simp [List.map_const', nsmul_eq_mul]

omit [NumberField F] in
theorem sum_expand {d : ℕ} (hd : ∀ i : Slot p F, (block f i).length = d)
    (L : List (Slot p F)) (g : Slot p E → ℝ) (a : Slot p F → ℝ)
    (hg : ∀ j, g j = a (restrictSlot f j)) :
    ((expand f L).map g).sum = d * (L.map a).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [expand_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,mul_add,
      block_sum (i:=i) g (a i) (fun j hj => (hg j).trans (congrArg a hj)),hd]

def excess (E : Type) [Field E] [NumberField E] (P : Prism p F) (i : Slot p F) :=
  different p E / (p.val:ℝ)^i.1 - P.w i (P.coeta i)

def correction (E : Type) [Field E] [NumberField E] (P : Prism p F)
    (L : List (Slot p F)) : ℝ :=
  (∑ i ∈ L.toFinset, (L.count i:ℝ)^2 * excess E P i) / 2

variable [IsGalois ℚ E] (m : Restriction f P Q) (h : Homogeneous Q) {d : ℕ}
  (hd : ∀ i : Slot p F, (block f i).length = d)

include m h in
theorem prior_extension (j : Slot p E) (L : List (Slot p F)) :
    prior Q j (expand f L) = prior P (restrictSlot f j) L +
      L.count (restrictSlot f j) * excess E P (restrictSlot f j) := by
  rw [m.prior_expand,m.prior_block,contact_self,zero_add,ite_eq_left rfl,h.coeta]
  rfl

include m h hd in
theorem interaction_expand (L : List (Slot p F)) :
    interaction Q (expand f L) = d * (interaction P L + correction E P L) := by
  have hx : (L.map fun i => (L.count i:ℝ) * excess E P i).sum =
      ∑ i ∈ L.toFinset, (L.count i:ℝ)^2 * excess E P i := by
    rw [sum_list_map_count]
    refine sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_mul,pow_two,mul_assoc]
    apply congrArg (fun n : ℕ => (n:ℝ) * (L.count i * excess E P i))
    exact List.countP_congr (fun _ _ => by simp only [beq_iff_eq])
  rw [interaction,cross, sum_expand hd L _
      (fun i => prior P i L + L.count i * excess E P i) (fun j => prior_extension m h j L),
    List.sum_map_add,hx,interaction,cross,correction]
  ring

end ErdosWoods.Comparison.Orders.Descent
