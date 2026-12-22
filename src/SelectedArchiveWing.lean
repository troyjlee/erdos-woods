import SelectedArchiveReport

/-! # Cash the portal credit at any sufficiently deep prefix -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
open Filtration (Column)
open ErdosWoods.Comparison.Orders.Metric
variable {K : Type} [Field K] [NumberField K] {I : Sector}
  {α m : Type} [Fintype α] [Fintype m]
  {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
  {X : Type} [Fintype X] [Nonempty X] {A : Env X}

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series}

variable {Z : Type} [Fintype Z] [Nonempty Z] {R : Env Z}
  {M₀ M₁ M₂ : Machine K (A.prod R) (α × m) γ N}
  {F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))}
  {B : Matrix (Column N) (Column N) (𝓞 K)}


open Jets
variable {P : Prism v.resPrime K} {Ω J : Type} {R₀ : Jet.Panels (v:=v) P Ω}
  {U : Jet.Channels R₀ γ J} [LinearOrder J] [LinearOrder β]


variable {Y : γ → Column N → 𝓞 K} {gain : ℝ} {w e : ℕ}
variable [NeZero e] [NeZero M₀.modulus]
theorem Report.discount_for
    (h : Report U Y B (increments F M₀.t) gain w)
    (ha : Available v P) (M : Paired L M₀ M₁ M₂)
    (hB : ActsByBlocks B F) (hk : 0 < κ) (hx : Released M₀ Y U hk)
    (a : α × m) (hd : 0 ≤ M₀.d a)
    (hD : h.price ≤ M₀.U)
    (hH : M₀.U + w * Real.log M₀.modulus ≤ M₀.prefixDepth - M₀.d a)
    (he : v.resPrime.val^h.digits ∣ e) :
    discount M₀ M₁ M₂ F L e gain a := by
  have hp : 0 ≤ (w:ℝ) * Real.log M₀.modulus := mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast NeZero.pos M₀.modulus))
  have h₀ := h.pos.trans hD
  have h₁ := (le_add_of_nonneg_right hp).trans hH
  have h₂ := h₀.trans h₁
  have h₃ := (sub_le_self M₀.prefixDepth hd)
  have h₄ := h₂.trans h₃

  obtain ⟨b,T,hr,hen,hs,hn⟩ := available ha L hk
    (∑ i ∈ R₀.parts, (R₀.band i).hi * M₀.prefixDepth) h.shifts (max h.precision h.digits)
  have hb i (hi : i ∈ R₀.parts) : (R₀.band i).hi * M₀.prefixDepth ≤ b.energy :=
    (single_le_sum (f:=fun i => (R₀.band i).hi * M₀.prefixDepth)
      (fun _ _ => mul_nonneg (Band.hi_pos _).le h₄) hi).trans hen
  have hq i (hi : i ∈ R₀.parts) : (R₀.band i).hi * h.price ≤ b.energy :=
    (mul_le_mul_of_nonneg_left (hD.trans (h₁.trans h₃)) (R₀.band i).hi_pos.le).trans (hb i hi)
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp hn
  have hc := h.covers hs h₅
  have hn' : v.resPrime.val^b.n ∣ v.resPrime.val^b.n * e := dvd_mul_right ..
  refine M.discount_from hB hk hx hr a hd h₀ h₁ h.below hc
    (fun i hi => Strip.rect_flat h₄ (hb i hi)) hn'
    (pow_dvd_pow v.resPrime.val h₆) he (dvd_mul_left ..) ?_
  exact h.estimate.trans (U.triangular_portal T M₀.cut.J h.enclosed
    (fun i hi => Strip.rect_flat h.pos (hq i hi))
    (fun i hi => h.triangle hs h₅ i hi (hq i hi))
    hc h.expense h₀ h.below (fun i => (h.bound i).trans (hD.trans h₁))
    h₁ (fun _ _ => hD) (fun i hi => Strip.rect_flat h₂
      ((mul_le_mul_of_nonneg_left h₃ (R₀.band i).hi_pos.le).trans (hb i hi)))

    h.fine h₆ M₀.modulus
    (h.fits _ ((add_le_add_left hD _).trans hH)) hn')

#print axioms Report.discount_for
end ErdosWoods.Comparison.Orders.Tree.Polar
