import SpectralAuxiliarySize
import SpectralMeasuredAt
import SpectralPoolReady

/-!
# Equipping the selected sweep with the auxiliary rows
-/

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


variable (C : Config V symbol penalty H B n (G^2))
    [IsGalois ℚ K] [NeZero ℓ] {τ lower : ℝ}
    (hη : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hz : 0 ≤ z) (hu : z+n*H ≤ u) (ht' : 3^s.height * u ≤ t)
    (hd : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hx : Startup (c:=G^2) β A₀ x V penalty w τ)
    (hpen : ∀ i, penalty i ≤ B)
    (hsp : n*B + log ℓ + max lower 0 ≤ w)
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (hg : (G:ℝ)^6 < Real.log (V.clock.site none).resPrime.val)
    (hrdy : ReadyAt (V.clock.site none) (Y.reduce K) ℓ j lower)
    (blank : ∀ i j l, A j l (symbol (r' i)) = ∅)
    (address : L → ι)
    (hp : ∀ b l, (place (b,l)).1 = (p,Sum.inl (b,address l)))
    (hl : ∀ b l, (V.pieceAt (place (b,l)).1).len = lengths l)
    (T : C.AuxiliaryBasis p r' z)

include hη hpad hH hz hu ht' hd hτ hx hpen hsp hj hm hg hrdy blank hp hl T

def equip :
    C.AuxiliaryAt p b V β A₀ x hh Z r' z ℓ place hmesh lengths Y t N u j := by
  let X := C.batch p b V β A₀ x r'
  let T₀ := times V hh Z t N u
  have hu₀ : 0 ≤ u := (add_nonneg hz (by positivity : 0 ≤ (n:ℝ)*H)).trans hu
  have hO : w ≤ offset V n (p.val+1) w τ := by
    have hw : 0 ≤ V.totalWidth := by
      rw [←V.item_width]
      exact sum_nonneg fun y _ => (V.band y).len_pos.le
    unfold offset
    exact (le_add_of_nonneg_right hτ).trans (le_add_of_nonneg_right (by positivity))
  have hf (o : slices p α × R) σ : max lower 0 + log ℓ ≤
      C.auxLogs p (Equiv.refl _) r' o σ + offset V n (p.val+1) w τ := by
    unfold auxLogs
    linarith only [C.residual_floor p.val hpen (routed p (Equiv.refl _) r' o) σ,hsp,hO]
  refine { n := C.auxiliaryTarget p b r' V
           source := C.auxiliarySource p b r' V
           p := T.past
           idx := T.idx
           logs := C.auxLogs p (Equiv.refl _) r'
           weights := auxWeight p r' M A symbol penalty
           level := u
           lower := lower
           base := offset V n (p.val+1) w τ
           lengths := fun c l => (Z.spot_length hmesh _).trans (hl c l)
           empty := ?_
           limit := C.target_limit p b r' V hj hm
           limit' := C.source_limit p b r' V hj hm
           floor := fun a => (C.initial_range p hH hz hu a).1
           high := fun a => (C.initial_range p hH hz hu a).2
           level_pos := hu₀
           large := hg
           before := T.before
           pivots := AuxiliaryBasis.filled p b r' V C T
           order := T.order
           compatible := T.compatible
           predicted := T.predicted
           swaps := X.can_swap
           size := C.auxiliary_size p b V β A₀ x r' blank hd hx
           typed := X.typed
           fits := fun o σ => le_trans (le_add_of_nonneg_left (le_max_right _ _)) (hf o σ)
           fits' := fun o σ => le_sub_iff_add_le.mpr
             ((add_le_add_left (le_max_left _ _) _).trans (hf o σ))
           ready := hrdy
           prefixes := ?_
           inputs := C.auxiliary_orders p b V β A₀ x hh Z r' hmesh hη hpad hu₀ ht' z ℓ N
           known := ?_ }
  · intro c l o
    simp [auxiliaryTarget,demand,hp]
  · intro κ hk L' k a
    rw [prime,primeTest,Test.read_add]
    exact le_sup_of_le_left (X.front T₀ ℓ L' k a)
  · intro κ hk L'
    rw [prime,primeTest,Test.read_add]
    apply le_sup_of_le_right
    rw [read_posts]
    exact le_rfl

#print axioms equip

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
