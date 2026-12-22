import SelectedArchiveCenter

/-! # Every candidate gains its own rotation of all old frequencies -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Active
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Archive Cone WindowPrice
open scoped Classical BigOperators

variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  {L : Shape} {κ e η δ Y t : ℝ}
  {X b : Type} [Fintype b] {A : Env X}
  {I : Sector} {q : Direction η L I}


variable (U : L.Leaf → Board E F → ℕ) (l : L.Leaf)
    (z : Raw E b A q) (hk : 0 < κ) (he : 0 ≤ e)
    (D : Band) {n : ℕ} (hn : 0 < n) (σ ρ : Gal(E/ℚ))

def target (g : Gal(E/ℚ)) := univ.filter fun i : F.Piece => U l (g,i) = 1

theorem target_mass (hu : ∀ x, U l x ≤ 1) :
    ∑ g, ∑ i ∈ target U l g, (interval l i).width =
      boardMass F (Function.curry (U l)) / L.share l := by
  have h := selected (U l) (fun x => (interval l x.2).width)
  rw [Fintype.sum_prod_type] at h
  rw [←length _ (scale_pos l) hu,Cascade.Axis.total]
  simp only [target,sum_filter]
  exact h.symm

theorem target_price (hu : ∀ x, U l x ≤ 1)
    (hr : ∀ i : F.Piece, Rich D hn δ (interval l i))
    {T : Finset Nat.Primes} (hT : remote (fence L F) D ⊆ T) :
    D.len * ((1-δ) * (boardMass F (Function.curry (U l)) / L.share l)) ≤
      ∑ ρ, ∑ v ∈ pool E T, v.place.weight *
        dividend (interval l) (target U l) D hn σ ρ v := by
  rw [←target_mass U l hu]
  exact dividend_bound _ _ D hn σ (fenced l) hr hT

theorem target_earns {S : Test E A} {v : FinPlace E}
    (ht : halfPower L * (log v.resPrime.val / v.resPrime.val) ≤ t)
    (hs : (z.rotate ρ).solo (tag U hk he) t ≤ S) :
    Earns v κ t S z l σ (D.scale κ hk)
      (dividend (interval l) (target U l) D hn σ ρ v) := by
  apply earned hn hk (interval l) _
    (fun i _ j _ => apart_interval l i j) (fun i _ => lower_interval l i) ht
  intro a ha
  have hl := line_le U (z.rotate ρ) hk he (l:=l) (x:=(demand v σ ρ,a))
    (mem_filter.mp ha).2 t
  rw [Raw.line_rotate] at hl
  exact ⟨_,_,rotates v σ ρ,hl.trans hs,nominal hk he l a⟩

#print axioms target_price
#print axioms target_earns
end ErdosWoods.Comparison.Orders.Radicals.Active
