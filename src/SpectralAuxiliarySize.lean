import SpectralFillerFee
import SpectralCurrentAt

/-!
# Size and order guarantees with the chosen filler operations included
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

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

variable [DecidableEq R] (hmesh : V.Clear U)
  (hη : Pitch η) (hpad : 2*s.height*η ≤ ε)
  {y₀ : ℝ} (hy : 0 ≤ y₀) (ht : 3^s.height * y₀ ≤ t)
variable (blank : ∀ i j l, A j l (symbol (r i)) = ∅)

omit [Fintype R] [DecidableEq R] in
theorem itinerary_eq (i : slices p α × R) :
    D.itinerary p b r i =
      timeline symbol (Function.update D.pick p b) (p.val+1) (insertAt p r i) :=
  (timeline_next p b).symm

omit [Fintype R] [DecidableEq R] [Fintype α] [DecidableEq α] in
include blank in
theorem empty_weight (o : slices p α × R) :
    Tensor.depth (wgt (M:=M) (A:=A) (symbol:=symbol) (penalty:=penalty) (p.val+1))
      (insertAt p r o) = auxWeight p r M A symbol penalty o := by
  rw [auxWeight,column_rate,column_rate,more_active,sum_insert (by simp)]
  have he : ∀ i g, Palette.multiplicity A symbol i g (insertAt p r o p) = 0 := by
    intro i g
    simp [Palette.multiplicity,markedLeaves,insertAt,fiber,Tensor.peel_here,blank]
  simp [Palette.mass,he]

omit [DecidableEq R] [Fintype R] in
include blank in
theorem auxiliary_length [IsGalois ℚ K] {τ : ℝ} (hd : 0 ≤ δ)
    (hx : Startup (c:=c) β A₀ x V penalty w τ) (o : slices p α × R) :
    A₀.length ((D.batch p b V β A₀ x r).src o) + log (ModO.repConstant β + 1) ≤
      auxWeight p r M A symbol penalty o + offset V n (p.val+1) w τ := by
  have hb := combined_rate (symbol:=symbol) (penalty:=penalty) (w:=w)
    (p.val+1) V β hd (insertAt p r o) (Function.update D.pick p b)
  rw [empty_weight p r blank] at hb
  unfold batch sources
  simp only [itinerary_eq]
  refine (hx _ _ chronological).trans ?_
  unfold offset at hb ⊢
  linarith only [hb]

omit [DecidableEq R] in
include blank in
theorem auxiliary_size [IsGalois ℚ K] {τ : ℝ} (hd : 0 ≤ δ)
    (hx : Startup (c:=c) β A₀ x V penalty w τ) :
    let X := D.batch p b V β A₀ x r
    ∀ k v (σ : Sweep.Emb K) o, ‖σ (X.waves k v o : K)‖ ≤
      exp (auxWeight p r M A symbol penalty o + offset V n (p.val+1) w τ) := by
  intro X k v σ o
  apply le_trans _ (exp_le_exp.mpr (D.auxiliary_length p b V β A₀ x r blank hd hx o))
  unfold PacketBatch.waves PacketBatch.circuits Output.waves
  erw [Implementation.combined,Circuit.out_pull]
  exact method_bound β A₀ (X.src o) k _ σ

include hη hpad hy ht in
theorem auxiliary_orders (z : ℝ) (ℓ : ℕ) (N : ℝ) (k₀ : m) :
    let X := D.batch p b V β A₀ x r
    let T := times V hh Z t N y₀
    (Z.folded hmesh).Provided (D.auxiliarySource p b r V) I y₀
      (D.prime p X T z ℓ) (X.waves k₀) := by
  exact D.prime_provided p b V β A₀ x hh Z r hmesh hη hpad hy ht z ℓ y₀ N
    (U₀:=active n (p.val+1)) (pick:=Function.update D.pick p b)
    (sym:=fun i l => symbol (insertAt p r i l))
    (by intro i l hl;rw [itinerary_eq];exact scheduled hl) k₀

#print axioms auxiliary_size
#print axioms auxiliary_orders

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
