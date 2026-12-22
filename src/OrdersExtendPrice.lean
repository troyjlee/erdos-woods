import OrdersUnits

/-! # Uniform basal extension with a candidate-specific common scale -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {lower r E : ℝ}
variable [Nonempty α] [IsGalois ℚ K] {ρ : ℝ}

open Implementation
abbrev slices (p : Fin n) (α : Type) := Tensor.outside p (fun _ => α)

def fiber (p : Fin n) (α : Type) : α × slices p α ≃ (Fin n → α) :=
  Tensor.peel p (fun _ => α)

def Appended (symbol : α → Fin (k+1)) (pick : Fin n → Fin c) (p : Fin n)
    (b : Fin c) (row : Fin n → α) :=
  timeline symbol pick p.val row ++ [(p,b,symbol (row p))]

omit [IsGalois ℚ K] [Fintype α] [DecidableEq α] [Nonempty α] in
theorem appended_legal (p : Fin n) (b : Fin c) (row : Fin n → α) :
    (Appended symbol pick p b row).legal := by
  rw [Appended,←timeline_next]
  exact chronological

omit [IsGalois ℚ K] [DecidableEq α] [Nonempty m] in
theorem debit_fibers (p : Fin n) (b : Fin c)
    (hsmall : SmallSteps (c:=c) V β A₀ x N r) (hρ : 0 ≤ ρ) :
    let f := fiber p α
    let L := timeline symbol pick p.val
    ∑ z, (A₀.debit N (V.path β [(p,b,symbol z)])
      (V.sources β (fun i => x (f (z,i))) (fun i => L (f (z,i)))) + ρ) ≤
      Fintype.card (Fin n → α) * (r+ρ) := by
  intro f L
  have hi z : A₀.debit N (V.path β [(p,b,symbol z)])
      (V.sources β (fun i => x (f (z,i))) (fun i => L (f (z,i)))) ≤
      Fintype.card (slices p α) * r := by
    apply SmallSteps.group hsmall
    intro i
    simpa only [Appended,L,f,fiber,Tensor.peel_here]
      using appended_legal (symbol:=symbol) (pick:=pick) p b (f (z,i))
  refine (sum_le_sum fun z _ => add_le_add_left (hi z) ρ).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←Fintype.card_congr f,Fintype.card_prod,
    Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left hρ (by exact_mod_cast Fintype.card_pos))
    ) (Nat.cast_nonneg _)

omit [DecidableEq α] [Nonempty m] in
theorem extend_price (pick : Fin n → Fin c) (p : Fin n) (b : Fin c)
    (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t) (hN : t ≤ N) (hρ : 0 < ρ)
    (hsmall : SmallSteps (c:=c) V β A₀ x N r) :
    ∀ᶠ g : ℝ in atTop, ∀ {U : ℝ} (Z : V.Display n c U g)
      {R : Matrix (Fin n → α) (Fin n → α) (𝓞 K)}
      {M' : α → Matrix (slices p α) (slices p α) (𝓞 K)},
      Split (fiber p α) (fiber p α) R M' →
      ∀ {d : (Fin n → α) → ℝ}, (∀ i, d i ≤ u) → ∀ {ℓ : ℕ}, (∃ i, ℓ ∣ q^i) →
        ∀ G : System K,
      V.press β A₀ x (timeline symbol pick p.val) hh Z G t N u ℓ R d ≤
        V.press β A₀ x (Appended symbol pick p b) hh Z G t N u ℓ R d +
          Fintype.card (Fin n → α) * (r+ρ) := by
  let J (z : α) : Track n c k := [(p,b,symbol z)]
  have hJ (z) : (J z).legal := by simp [J,Track.legal]
  have hprev z i : ∀ t ∈ timeline symbol pick p.val (fiber p α (z,i)),
      ∀ y ∈ J z, t.1 < y.1 := by
    intro t ht' y hy
    obtain rfl := List.mem_singleton.mp hy
    exact within_stage ht'
  filter_upwards [V.press_level β A₀ x _ hh _ (fiber p α) J hJ hprev hd hw hu ht
    hN hρ] with g hg
  intro U Z R M' hs d hd' ℓ hℓ G
  exact (hg Z hs hd' hℓ G).trans (add_le_add le_rfl
    (debit_fibers (pick:=pick) (symbol:=symbol) V β A₀ x p b hsmall hρ.le))

#print axioms extend_price
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
