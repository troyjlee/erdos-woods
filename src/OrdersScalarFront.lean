import OrdersScalarEdges
import SelectedArchiveServe

/-! # A rotated family of scalar reads recovers the original residue vector -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Haar
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) {C : Finset ℝ}
    (Y : Division (base v.resPrime) C) (f : Weight A E)

open Cone ProbeCalculus WindowPrice Jet.Scalar
variable {Q : Prism v.resPrime E} {b : Budget v.resPrime} {κ t : ℝ}
  {Z : ScaledModel v κ}
  {X : Type} [Fintype X] [Nonempty X] {M : Env X}
  {W : World Z.series} {I : Sector} {x : X → 𝓞 E} {S : Test E M}
  {T : Frame Z.series Q b}


variable {v A Y f}
open ErdosWoods.Comparison.Orders.Tree
namespace Active
variable {B : Shape} {η ε : ℝ} {m : Type} [Fintype m] {dir : Direction η B I}
  [Profiles] [Z.WindowLaws] (u : Board E A → ℕ) (l : B.Leaf)
  (hk : 0 < κ) (he : 0 ≤ ε)


variable {ℓ : ℕ} [NeZero ℓ] (z : Raw E m M dir) (Ω : Circuit E m M dir)
  (σ : Gal(E/ℚ)) {a h : ℝ} {U : B.Leaf → Board E A → ℕ}

omit [IsGalois ℚ E] [Profiles] in
theorem turn_low (Z : ScaledModel v κ) (h₀ : ∀ k,
    (Read.tap (up a) (fun _ y => modO ℓ ((σ⁻¹ • Ω.out k) y))).UB (S.read Z)
      (Asymptotic.const Z.U (I.mass * (a * log (Nat.card (ModO E ℓ)) - h)))) :
    ((Ω.frontTap ℓ a).read Z).UB (S.read Z)
      (Asymptotic.const Z.U (a * Circuit.headRate I E m ℓ - I.mass * Fintype.card m * h)) := by
  have h₁ := Read.ub_finset_sup (d:=univ) fun k _ => h₀ k
  rw [Circuit.prefix_read]
  refine (h₁.mono (Read.le_iff.mpr ?_) (Finset.sup_le fun _ _ => le_rfl)).weaken ?_
  swap
  · rw [←map_sum,Asymptotic.const_le,sum_const,card_univ,nsmul_eq_mul,ModO.card,
      Nat.cast_pow,log_pow,Circuit.headRate]
    exact (by ring : _ = _).le
  intro W f hg
  refine World.sees_tap.mpr ⟨hg.assigns,?_⟩
  rw [World.sees_finset_sup] at hg
  rw [World.at_pi]
  intro k
  let ψ : ModO E ℓ →+* ModO E ℓ :=
    ModO.lift ((modO ℓ).comp (MulSemiringAction.toRingHom _ _ σ)) (ModO.cast_self ℓ)
  have he : ∀ w : 𝓞 E, ψ (modO ℓ (σ⁻¹ • w)) = modO ℓ w := fun w => by
    change modO ℓ (σ • σ⁻¹ • w) = _
    rw [smul_inv_smul]
  have hp := (World.sees_tap.mp (hg.2 k (mem_univ k))).2.map (fun _ => ψ)
  simp only [Pi.smul_apply,he] at hp
  exact hp


def frontDeep (U : B.Leaf → Board E A → ℕ) (Q : Prism v.resPrime E)
    (Y : Division (base v.resPrime) C) (ℓ : ℕ) (a : ℝ) :=
  ReadyAt Y (enumerate v A (Function.curry (fun w => ∑ l, U l w))) Q a (-log (v.abv (ℓ:E)))

def frontCredit (U : B.Leaf → Board E A → ℕ) (v : FinPlace E) (ℓ : ℕ) :=
  (-log (v.abv (ℓ:E))) * boardMass A (Function.curry (fun w => ∑ l, U l w))

omit [Profiles] in
theorem front_price (hk : 0 < κ) (he : 0 ≤ ε) (Z : ScaledModel v κ) {b₁ : B.Leaf → m → m → 𝓞 E}
    (ha : Available v Q) (sub : A.panelCuts v.resPrime ⊆ C) (hr : frontDeep U Q Y ℓ a)
    (hu : ∀ l i, U l i ≤ 1) (hz : z.Uses b₁ Ω)
    (hη : Pitch η) (hp : 2*B.height*η ≤ ε) (hd : 0 ≤ a) (ht : 3^B.height * a ≤ t)
    (hb : Ω.background t ≤ S) (hm : (z.rotate σ).solo (tag U hk he) t ≤ S) :
    ((Ω.frontTap ℓ a).read Z).UB (S.read Z)
      (Asymptotic.const Z.U (a * Circuit.headRate I E m ℓ -
        I.mass * Fintype.card m * frontCredit U v ℓ)) := by
  refine turn_low Ω σ Z fun k => prefix_floor ha sub hk hd Z ℓ hr
    ((Ω.typed k).post (fun w => σ⁻¹ • w)) ?_
  intro g J
  exact delivers_rotate U z hk he σ hu hz hη hp hd ht hb hm (g,J) le_rfl k


#print axioms front_price
end Active
end ErdosWoods.Comparison.Orders.Radicals
