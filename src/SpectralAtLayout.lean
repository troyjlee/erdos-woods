import SpectralDegrees

/-!
# The common degree and finite prime set for an enlarged grid
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

open Settings Settings.Presentation

variable {ε : ℝ} {p : ℕ}

variable {A F t n} {k D : ℕ} {R η : ℝ} {catalog : Null.Book A.Label}

theorem at_layout (hy : Row.Ready y s.cut) (he : 0 < ε) (raw : r.Transfer s)
    (en : A.Enough t) (cap : ∀ m, ∀ i : A.Label, 2*m*t i.2 + A.main i*m ≤ m*C)
    (hn : ∃ u : ℕ, n = 2^u) (hc : ∃ u : ℕ, C = 2^u)
    (hk : 1 ≤ k) (hK : 0 < K) (hr : 4*A.domain.hi ≤ R) (hη : 0 ≤ η)
    (fit : Null.Fits A catalog R η)
    (hclip : clipError r s n ≤ ε) (hwidth : widthFactor E A C n * η ≤ ε)
    (o : Null.Outer F D H N)
    (ht : F.Follows (catalog.common A t F C) D H N f)
    (en' : F.Enough (catalog.common A t F C))
    (hcharge : ∀ S, Trace.Covers S H N →
      F.gridCharge (catalog.common A t F C) D H N f S ≤ 2*ε)
    (split : SplittingAt r A t catalog C n K k D H N ε) :
    ∃ S, Prices.primes s y ⊆ S ∧ (∀ p ∈ S, Nat.Prime p) ∧ r.gap s S ≤ 30*ε := by
  have hu := raw hy A t catalog K C F n D H N f o ε he
  have hv := allowance_small E s n K C (Fintype.card catalog.Label) he
  obtain ⟨m,p,d,hm,hkm,hmp,⟨hu',hv'⟩,hd,hd',hz⟩ :=
    degree_exists hn hc hk hK (hu.and hv)
  have hc' : 0 < C := by obtain ⟨u,rfl⟩ := hc; positivity
  have hn' : 0 < n := by obtain ⟨u,rfl⟩ := hn; positivity
  have bound : d ≤ 3*m*C := by
    have hda : d ≤ K*d := Nat.le_mul_of_pos_left _ hK
    have hmb : m ≤ m*C := Nat.le_mul_of_pos_right m hc'
    rw [mul_assoc 3]
    omega
  let V : Settings A t m K d (m*C) C :=
    ⟨catalog,R,η,fit,hK,bound,hd,by rw [mul_assoc],en,cap m⟩
  obtain ⟨P⟩ := V.present r F hmp (frequency_relevant F r)
  obtain ⟨S,w,a,b,T,hS,ha,hb,hab,paid⟩ := r.panels_exist A F t n V P o split hkm
    (Nat.le_mul_of_pos_right m hc') le_rfl hd' hz (hu' hm p d (m*C) V P rfl ht en')
  exact ⟨S,hS.subset,hS.primes.only,P.gap_bound T D H N f hy he hm hn' o.narrow hr hη
    hclip hwidth ha hb hab hv' ht hS (hcharge S hS.trace) paid⟩

#print axioms at_layout
end ErdosWoods.Comparison.Orders.Radicals
