import OrdersAvoid

/-!
# Split prime periods with arbitrary prescribed phases
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Phase
open Real Finset
open scoped Classical

variable {ι : Type} {m : ℕ} {R δ z x y t : ℝ}
open NumberField Module OAI.NumberTheory.Transcendence.Arith Filter
variable [Fintype ι] {K : Type} [Field K] [NumberField K]


def Moves (r : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ a : ι → ℝ, ∀ N : ℝ, ∃ t ≥ N, ∀ i, ∃ k : ℤ, |t-a i-k*r i| < ε

theorem moves {r : ι → ℝ} {ε : ℝ} (hr : Independent r m)
    (hδ : 0 < δ) (hpos : ∀ i, 0 < r i) (hε : ∀ i, δ*r i ≤ ε)
    (hN : exp (-4*m*δ^2) < (1/(2*m+1:ℝ))^Fintype.card ι) : Moves r ε := by
  intro a N
  obtain ⟨t,ht,h⟩ := detect r a hr hδ.le hN N
  refine ⟨t,ht,fun i => ?_⟩
  obtain ⟨k,hk⟩ := h i
  have he : ((t-a i)/r i-k)*r i = t-a i-k*r i := by
    rw [sub_mul,div_mul_cancel₀ _ (hpos i).ne']
  refine ⟨k,lt_of_lt_of_le ?_ (hε i)⟩
  rw [← he,abs_mul,abs_of_pos (hpos i)]
  exact mul_lt_mul_of_pos_right hk (hpos i)

def period (v : FinPlace K) := log v.resPrime.val

theorem period_pos (v : FinPlace K) : 0 < period v :=
  log_pos (by exact_mod_cast v.resPrime.property.one_lt)

theorem available_periods (K : Type) [Field K] [NumberField K] :
    ∃ R₀ : ℝ, ∀ w : ι → ℝ, ∀ S : Finset ℕ, ∀ m : ℕ,
      (∀ i, R₀ ≤ w i) →
      (∀ i, (S.card:ℝ) + (2*m+1:ℝ)^Fintype.card ι ≤ exp (w i)) →
      ∃ f : ι → FinPlace K, (∀ i, Free (f i) ∧ (f i).resPrime.val ∉ S ∧
        w i ≤ period (f i) ∧ period (f i) ≤ 12*finrank ℚ K*w i) ∧
        Independent (fun i => period (f i)) m := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (Progression.split_frequently K)
  have : Nonempty (FinPlace K) := by
    obtain ⟨v,_⟩ := hr r le_rfl ∅ (by simp; positivity)
    exact ⟨v⟩
  refine ⟨r,fun w S m hR h => choose_independent period (fun i v =>
    Free v ∧ v.resPrime.val ∉ S ∧ w i ≤ period v ∧ period v ≤ 12*finrank ℚ K*w i)
      m (fun i F hF => ?_)⟩
  let u (x : ℝ) := ⌊exp x⌋₊
  have hsize : ((S ∪ F.image u).card:ℝ) ≤ exp (w i) := by
    refine le_trans ?_ (h i)
    exact_mod_cast (card_union_le S _).trans (Nat.add_le_add_left (card_image_le.trans hF) S.card)
  obtain ⟨v,hv,hw,hb⟩ := hr (w i) (hR i) _ hsize
  rw [mem_union,not_or] at hw
  refine ⟨v,⟨hv,hw.1,hb⟩,(period_pos v).ne',fun hf => hw.2 (mem_image.mpr ⟨_,hf,?_⟩)⟩
  have : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.pos
  simp [u,period,exp_log this]

#print axioms available_periods
end ErdosWoods.Comparison.Orders.Tree.Phase
