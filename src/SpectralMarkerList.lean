import SpectralLeafPrice

/-!
# Price all marks of one packet on its nominal dyadic tree
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration Cascade
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  {L : Tree.Shape} {κ e η δ Y t : ℝ}
namespace Active

open ErdosWoods.Comparison.Orders.Tree Cone WindowPrice Filter
open scoped Topology
variable [IsGalois ℚ E] (U : L.Leaf → Board E F → ℕ)

variable {X b : Type} [Fintype X] [Fintype b] {A : Env X}
    {I : Sector} {q : Direction η L I} (z : Raw E b A q)
    (hk : 0 < κ) (he : 0 ≤ e)

abbrev Tags := Σ l, Slots (U l)

def tag (i : Tags U) : Mark E Unit L where
  packet := ()
  leaf := i.1
  label := (label (U i.1) i.2)⁻¹
  band := Circuit.markerBand (i.2.val.2.val.scale κ hk) i.1 he

def totalFee (Y : L.Leaf → ℝ) (δ : ℝ) := ∑ l, (fee (U l) l (Y l) + δ)

omit [IsGalois ℚ E] [Fintype X] in
theorem solo_eq (t : ℝ) :
    z.solo (tag U hk he) t = ∑ l, lines (U l) l z hk he t := by
  rw [Raw.solo,marks,Fintype.sum_sigma]
  rfl

theorem solo_funded [Nonempty b] (Y : L.Leaf → ℝ) (hu : ∀ l x, U l x ≤ 1)
    (h : ∀ l, Fits (U l) l e (Y l) δ) (hp : ∀ l, Energy l z (Y l)) (t : ℝ) :
    Funded hk (z.solo (tag U hk he) t) (I.mass * Fintype.card b * totalFee U Y δ) := by
  rw [solo_eq,totalFee,mul_sum]
  exact Funded.sum (fun l => by rw [mul_assoc]; exact funded _ _ _ hk he (hu l) (h l) (hp l) t)

omit [IsGalois ℚ E] in
theorem tag_len (i : Tags U) :
    (tag U hk he i).band.len = i.2.val.2.val.len + 2*e := by
  simp only [tag,Circuit.marker_len,Band.len_scale]

omit [IsGalois ℚ E] in
theorem budget_eq (hu : ∀ l x, U l x ≤ 1) (t : ℝ) :
    budget q b (tag U hk he) t =
      I.mass * Fintype.card b * (∑ l, (boardLength F (Function.curry (U l)) +
        2*e * (Fintype.card (Slots (U l)):ℝ))) * t := by
  rw [budget,Fintype.sum_sigma,mul_sum,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [tag_len,q.same_mass,←mul_sum,←sum_mul,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul]
  rw [weighted (U l) (hu l) (fun x => x.2.val.len),Fintype.sum_prod_type]
  unfold boardLength Layout.logarithmic
  simp only [Function.curry_apply]
  ring

#print axioms solo_funded
#print axioms budget_eq
end Active

end ErdosWoods.Comparison.Orders.Radicals
