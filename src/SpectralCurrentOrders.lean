import SpectralPolarCold

/-!
# Reading current marked orders in a folded laboratory
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset Width
open scoped Classical
open ErdosWoods.Comparison.Orders.Metric
open Sweep.Bands
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {I : Sector} {R : Type} [Fintype R] [LinearOrder R] {M : Matrix R R (𝓞 K)}
  {A C : Type} [Fintype A] [Fintype C]
  {S : R → ℝ} {q : A → R → ℕ} {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {h : R → ℝ} {H ε θ t : ℝ} {G j : ℕ}
  {Y : Auxiliary.Pool R G}
  (D : ∀ c : Fin (G^2), Opposite M S q f B h H ε G (fun r => (Y.Q (c,r)).val))
  (place : (Fin (G^2) × A) ↪ (C × Gal(K/ℚ)))
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
  (hH : 0 ≤ H) (hθ : 0 ≤ θ)

open Sweep
variable (Z : Bands v.resPrime C) (T : Frame L.series P b)
  {U : Type} [Fintype U] [Nonempty U] {E : Env U} {x : R → U → 𝓞 K}
  {X : Type} [Fintype X] [Nonempty X] {A₀ : Env X} {y : R → X → 𝓞 K}
  {V : Reading L.series A₀} {F W : Reading L.series (E.prod A₀)}
  {c : Fin (G^2)}

variable {α m : Type} [Fintype α] [Fintype m]
   {xa : α → m → R → U → 𝓞 K} {ya : α → m → R → X → 𝓞 K}
   {V₀ : Reading L.series E} {d : α → ℝ}

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (e : Ω ≃ α × R)
    {p : Ω → Finset Ω} {idx : Ω → ℕ}
    {N : Matrix Ω Λ (𝓞 K)} {z : m → X → Λ → 𝓞 K}
    {logs : Ω → Sweep.Emb K → ℝ} {weights : Λ → ℝ}
    {level lower base : ℝ} {ℓ : ℕ}
    (n : C → Gal(K/ℚ) → Ω → ℕ)

variable {source : C → Gal(K/ℚ) → Λ → ℕ}

open Discount WindowPrice
variable {Y₀ : Test K E} {Y₁ : Test K A₀}
   {Y₂ : Test K (E.prod A₀)}

def Current (q : A → R → ℕ) (I : Sector) (d : α → ℝ) (H : ℝ) (c : Fin (G^2))
    (xa : α → m → R → U → 𝓞 K) (Y₀ : Test K E) : Prop :=
  ∀ κ' : ℝ, 0 < κ' → ∀ a k x r j, 0 < j → j ≤ q x r →
    xa a k r ∈ deliveries Y₀ I κ' (place (c,x)).2
      (Z.visible (place (c,x)).1) j (d a + H)

omit [Fintype C] [Fintype A] [LinearOrder R] [Fintype α] [Fintype m] in
theorem current_inputs (hk : 0 < κ) (hT : Ready T)
    (hB : (Z.relative hk).Budgeted T (Y.reduce K) ℓ j level lower)
    (hd : ∀ a, 0 ≤ d a + H) (hc : Current place Z q I d H c xa Y₀)
    (hf : (Y₀.read L).left (fun _ => A₀) ≤ F) (a : α) (k : m) :
    Marked place (Z.relative hk) T q I j (d a+H) c (fromLeft X (xa a k)) F := by
  intro x n r hn W w hw
  have h₀ := (World.sees_left.mp (hw.mono hf)).2
  have hm := Discount.supplied (c:=.full I)
    (hc κ hk a k x r _ (Nat.succ_pos _) hn) hT h₀
  have he : 2*(n.val+1) ≤ b.n := (Nat.mul_le_mul_left 2 n.isLt).trans hB.depths
  refine hm _ (hB.shifts _) he _ ?_
  have h₁ := (Strip.le_rect (hd a)).mp
    (le_refl (Strip.rect b ((Z.relative hk).band (place (c,x)).1) (d a + H)))
  exact ⟨h₁.2,fun u _ hu => h₁.1 (fun hr => hu ((Z.visible_scale hk _).mp hr))⟩

#print axioms current_inputs

end ErdosWoods.Comparison.Orders.Tree.Polar
