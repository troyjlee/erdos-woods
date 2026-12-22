import SpectralResolve

/-!
# Integral pivot combinations supported through one output coordinate
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Lift
open Finset NumberField Real Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows Pairing rho)
open scoped Classical
variable {I β E : Type} [Fintype I] [Fintype β] [LinearOrder β]
  [Field E] [NumberField E] {N : β → ℕ} {Y : I → Column N → 𝓞 E}
  {q : I → ℕ} {o : Column N → ℕ} {M : β → Pairing (𝓞 E)} {d : 𝓞 E}
  (F : Lift Y q o M d) {j : β} {a : ℕ}

def through (Y : I → Column N → 𝓞 E) (w : I → 𝓞 E) (l : Column N) :=
  ∑ i, w i * Y i l

structure Hits (Y : I → Column N → 𝓞 E) (q : I → ℕ)
    (c : Column N) (a : ℕ) (w : I → 𝓞 E) : Prop where
  high : ∀ i, q i < a → w i = 0
  diag : through Y w c ≠ 0
  prior : ∀ l, l ≠ c → l ∉ Metric.prior N c → through Y w l = 0

omit [NumberField E] in
theorem leading_sum (ha : 0 < a) {u : Rows (N j) → 𝓞 E}
    (h : ∀ k, o ⟨j,k⟩ < a → u k = 0) (l : Rows (N j)) :
    (∑ k, u k * F.U ⟨j,k⟩ ⟨j,l⟩) = d * ∑ k, u k * rho (N j) (M j) k l := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases hk : o ⟨j,k⟩ < a
  · simp [h k hk]
  rw [F.leading j k (ha.trans_le (le_of_not_gt hk)),mul_left_comm]

include F
omit [NumberField E] in
theorem hit (ha : 0 < a) {u : Rows (N j) → 𝓞 E}
    (h : ∀ k, o ⟨j,k⟩ < a → u k = 0) (i : Rows (N j))
    (hd : (∑ k, u k * rho (N j) (M j) k i) ≠ 0)
    (hl : ∀ l < i, ∑ k, u k * rho (N j) (M j) k l = 0) :
    ∃ w, Hits Y q ⟨j,i⟩ a w := by
  obtain ⟨w,hw,he⟩ := F.resolve_combination ha u h
  refine ⟨w,hw,?_,?_⟩
  · rw [through,←he,F.leading_sum ha h]
    exact mul_ne_zero F.nonzero hd
  rintro ⟨j',l⟩ hn hp
  rw [Metric.prior_iff] at hp
  rw [through,←he]
  rcases lt_or_eq_of_le (le_of_not_gt (show ¬ j' < j from fun h' => hp (Or.inl h'))) with hj|rfl
  · refine sum_eq_zero fun k _ => ?_
    by_cases hk : o ⟨j,k⟩ < a
    · rw [h k hk,zero_mul]
    rw [F.later ⟨j,k⟩ (ha.trans_le (le_of_not_gt hk)) ⟨j',l⟩ hj,mul_zero]
  have hh : l < i := lt_of_le_of_ne (le_of_not_gt fun hh' => hp (Or.inr ⟨rfl,hh'⟩))
    (fun he => hn (congrArg (Sigma.mk _) he))
  rw [F.leading_sum ha h,hl l hh,mul_zero]

theorem block_hits (j : β) (ht : (rho (N j) (M j)).det ≠ 0) :
    ∃ p : Equiv.Perm (Rows (N j)), ∀ i, 0 < o ⟨j,p i⟩ →
      ∃ w, Hits Y q ⟨j,i⟩ (o ⟨j,p i⟩) w := by
  obtain ⟨p,D,hp,hd,hl⟩ := Metric.reversed _ ht (fun k => o ⟨j,k⟩)
  exact ⟨p,fun i hi => F.hit hi (u:=D i) (hp i) i (hd i) (hl i)⟩

#print axioms block_hits

end ErdosWoods.Comparison.Orders.Filtration.Lift
