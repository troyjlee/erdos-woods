import SpectralMeasuredAt

/-!
# Settle the basic price comparison at a single prefix exponent
-/

set_option maxHeartbeats 1600000
set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n G h : ℕ} {a : Fin n} {pick : Fin n → Fin (G^2)}
    {row : Fin n → α} {d : Fin (G^2)}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n (G^2))
    (h : ℕ) (p : Fin n) (b : Fin (G^2)) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n (G^2) U g) (Sys : System K)
    {t N u : ℝ} {j : ℕ} {E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

open ErdosWoods.Comparison.Orders.Metric
variable (r' : R → α) (z : ℝ) (ℓ : ℕ) [Profiles]
  (ht : t ≤ N) [LinearOrder R]
variable {Y : Auxiliary.Pool R G}
    (place : (Fin (G^2) × L) ↪ (V.Spot n (G^2) × Gal(K/ℚ)))
    (hmesh : V.Clear U) (lengths : L → ℝ)
    (req : L → R → ℕ) {q₀ : L → R ≃ R} {D₀ : L → Matrix R R (𝓞 K)}
    {S : R → ℝ} {θ : ℝ}
    (D₁ : ∀ b : Fin (G^2), Opposite W S req q₀ D₀ a H θ G (fun i => (Y.Q (b,i)).val))

variable (b₀ : Fin (G^2)) (blank : ∀ i j l, A j l (symbol (r' i)) = ∅)
    (ha : Antitone a) (hr : ∀ i, a i ∈ Set.Icc 0 H)
    (hM : W.det ≠ 0) (hD : ∀ i, (D₀ i).det ≠ 0)
    [IsGalois ℚ K] [Nonempty (Fin (G^2))] {v₀ σ : ℝ}

def Settled (v₀ σ : ℝ) (t N u : ℝ) :=
  Polar.Balanced (Fintype.card R) v₀ (Polar.rate G * (H/2)) σ
    (fun b => D.readAt p b V β A₀ x hh Z Sys r t N u z ℓ W a)
    (fun b => D.readAt p b V β A₀ x hh Z Sys r t N u z ℓ 1 (fun _ => H/2))
    (fun b => D.readAt p b V β A₀ x hh Z Sys r' t N u z ℓ 1
      (fun _ => H/2 + Polar.rate G * (H/2)))
    (fun b => D.readAt p b V β A₀ x hh Z Sys r' t N u z ℓ 1 (fun _ => H))
    (fun b => D.readAt p b V β A₀ x hh Z Sys (Sum.elim r' r) t N u z ℓ
      (Paired.extend ((D₁ b).T*W)) (Paired.depth a H))
    (fun b => (D₁ b).jetTotal lengths j + (D₁ b).resTotal Y b ha)

include hH ht blank hr hM hD
theorem settled [NeZero ℓ]
    (J₀ : D.AuxiliaryAt p b₀ V β A₀ x hh Z r' z ℓ place hmesh lengths Y t N u j)
    (hfee : ∑ o, (Z.folded hmesh).unitCost J₀.n J₀.logs ℓ J₀.base o =
      Fintype.card (slices p α) * (Fintype.card R * v₀ + σ))
    (hc : D.CurrentAt p V β A₀ x hh Z r z ℓ place hmesh req t N u) :
    D.Settled p V β A₀ x hh Z Sys r W a r' z ℓ lengths req D₁ ha v₀ σ t N u (j:=j) := by
  have h₂ : 0 ≤ H/2 := by positivity
  have h₃ : 0 ≤ H/2 + Polar.rate G * (H/2) := by
    have := Polar.rate_nonneg G
    positivity
  unfold Settled readAt
  have ho b := D.outbound_change p b V β A₀ x hh Z Sys r W a z ℓ ht hM
    (fun i => (hr i).1) (u:=u)
  have hm b := D.raised_change p b V β A₀ x hh Z Sys r z ℓ ht _ h₂ (u:=u)
  have hn b := D.aux_change p b V β A₀ x hh Z Sys r' z ℓ ht b₀ blank _ h₃ (u:=u)
  have hp b := D.aux_change p b V β A₀ x hh Z Sys r' z ℓ ht b₀ blank _ hH (u:=u)
  have hq b := D.paired_change p b V β A₀ x hh Z Sys r W a r' z ℓ ht b₀ blank (D₁ b).T
    (fun i => (hr i).2) (u:=u)
  simp only [ho,hm,hn,hp,hq]
  let X := fun b => D.batch p b V β A₀ x r
  let T := times V hh Z t N u
  exact J₀.normalized D₁ ha hr hH (fun b => D.signal_typed p (X b).typed)
    hM hD hc Sys (fun b => D.prime_pure p (X b) T z ℓ)
    (D.prime_pure p _ T z ℓ) hfee

#print axioms settled

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
