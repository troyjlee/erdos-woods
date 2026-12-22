import OrdersSelectedCost

/-! # Stopping before every possible switch -/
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
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

def Wins (t N u w z E : ℝ) :=
  ∀ (b : Fin c) (F : Face M A P symbol penalty H B),
    𝔼 j, D.difference p b F V β A₀ x hh Z G hb hH t N u z (moduli j) ≤
      (𝔼 j, charge F n w (moduli j)) + E

abbrev Config (V : Palette q M A δ) (symbol : α → Fin (k+1)) (penalty : α → ℝ)
    (H B : ℝ) (n c : ℕ) :=
  Instructions M A (V.clock.site none).resPrime symbol penalty H B n c

omit [Nonempty m] in
theorem chosen (hn : 0 < n) (hc : 0 < c)
    (hℓ : ∀ j, ∃ i, moduli j ∣ q^i)
    (hbase : Baseline V β A₀ x hh Z G t N u w z ρ hb hH)
    (hdev : ∀ h (D : Config V symbol penalty H B n c) j,
      |D.deviation h β A₀ x hh Z G t N u w z (moduli j)| ≤ A₁) :
    ∃ (p : Fin n) (D : Config V symbol penalty H B n c),
      D.Wins p V β A₀ x hh Z G moduli hb hH t N u w z (2*A₁/n + ρ) := by
  let I := Face.identity (P:=(V.clock.site none).resPrime) hb hH
  let Obj := Config V symbol penalty H B n c
  let init : Obj := ⟨fun _ => ⟨0,hc⟩,fun _ => I⟩
  let ex (D : Obj) (p : Fin n) (y : Fin c × Face M A
      (V.clock.site none).resPrime symbol penalty H B) := D.push p y.1 y.2
  let f (h : ℕ) (D : Obj) := 𝔼 j, D.deviation h β A₀ x hh Z G t N u w z (moduli j)
  obtain ⟨p,D,hf⟩ := stop hn ex f init (fun h D => expect_abs_le (hdev h D))
  refine ⟨p,D,?_⟩
  intro b F
  have h₀ : f p.val D ≤ f (p.val+1) (D.push p b I) + ρ := by
    refine (expect_le_expect (s:=univ) (fun j _ => hbase D p b (moduli j) (hℓ j))).trans_eq ?_
    rw [expect_add_distrib,expect_const univ_nonempty]
  have h₁ : f (p.val+1) (D.push p b F) ≤ f p.val D + 2*A₁/n := hf (b,F)
  have h₂ := (expect_congr (s:=univ) rfl (fun j _ =>
    D.change p b F V β A₀ x hh Z G hb hH t N u w z (moduli j)))
  rw [expect_sub_distrib,expect_sub_distrib] at h₂
  unfold f I at *
  linarith only [h₀,h₁,h₂]

#print axioms chosen
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
