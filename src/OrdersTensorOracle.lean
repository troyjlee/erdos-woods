import OrdersTensorAccurate

/-! # Residual widths after the pivot deductions -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical BigOperators

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width


open Sweep

open Cone WindowPrice Discount
variable {U₀ : Finset (Fin n)} {pick : Fin n → Fin c}
    {η : ℝ} {I : Sector} {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]
    {X : Type} [Fintype X] [Nonempty X] {E : Env X}
    {d : Type} [Fintype d] {β : Basis d ℤ (𝓞 K)}
    {xx : α → Raw K m E dir} {p : α → Track n c k}
    {hh : 0 ≤ ε} {bb : V.Clear H}
    {S : Test K E} {Z : V.Display n c H g} {u : ℝ}
    {sym : α → Fin n → Fin (k+1)}
    {cost : Fin n → ι → Gal(K/ℚ) → α → ℕ}

variable {Y R : Fin n → Type} [∀ a, Fintype (R a)] [∀ a, Fintype (Y a)]
    {W : ∀ a, Matrix (R a) (Y a) (𝓞 K)}
    {micro : ∀ a, ι → Gal(K/ℚ) → Y a → ℕ}
    {credit : ∀ a, ι → Gal(K/ℚ) → R a → ℕ}
    {pred : ∀ a, R a → Finset (R a)} {idx : ∀ a, R a → ℕ}

open NumberField Sweep.Bands ProbeCalculus
variable {e : Type} [Fintype e] {Aux : e → Type}
    [∀ a, Finite (Aux a)] [∀ a, AddCommGroup (Aux a)]
    {red : ∀ a, 𝓞 K →+ Aux a}
    {ℓ j : ℕ} [NeZero ℓ] {D₀ q₀ : ℝ}
    {train : (∀ a, Y a) → Track n c k}
    {letters : ∀ a, Y a → Fin (k+1)}
    {wgt : ∀ a, Y a → ℝ}
    {logs : ∀ a, R a → Sweep.Emb K → ℝ}


def prediction (M : Mesh ι) (U₀ : Finset (Fin n))
    (credit : ∀ a, ι → Gal(K/ℚ) → R a → ℕ)
    (logs : ∀ a, R a → Sweep.Emb K → ℝ) (a : Fin n) (i : R a) :=
  (∑ σ, logs a i σ) -
    if a ∈ U₀ then (∑ z, ∑ l, (M.band z).len * credit a z l i) else 0

def oracle (M : Mesh ι) (U₀ : Finset (Fin n))
    (credit : ∀ a, ι → Gal(K/ℚ) → R a → ℕ)
    (logs : ∀ a, R a → Sweep.Emb K → ℝ) (w : ℝ) (ℓ : ℕ) :=
  Tensor.profile (finrank ℚ K * (w-log ℓ)) (prediction M U₀ credit logs)

omit [NeZero ℓ] [∀ a, Fintype (R a)] in
theorem fee_oracle (i : ∀ a, R a) :
    V.fee U₀ credit logs q₀ ℓ i =
      oracle M U₀ credit logs w ℓ i +
        (finrank ℚ K * (q₀ + 10 - w) - U₀.card * V.totalWidth) := by
  simp only [fee,oracle,Tensor.profile,Tensor.depth,prediction,
    sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    ←sum_filter,weight,perFactor]
  rw [show Fintype.card (Sweep.Emb K) = finrank ℚ K from NumberField.Embeddings.card K ℂ]
  rw [sum_comm]
  simp only [show univ.filter (fun a => a ∈ U₀) = U₀ by simp]
  ring

variable [∀ a, Nonempty (R a)]

omit [NeZero ℓ] in
theorem oracle_sum (h : ∀ a, ∑ i, prediction M U₀ credit logs a i = 0) :
    ∑ i, oracle M U₀ credit logs w ℓ i =
      Fintype.card (∀ a, R a) * (finrank ℚ K * (w-log ℓ)) := by
  have hm : (𝔼 i, Tensor.depth (prediction M U₀ credit logs) i) = 0 := by
    rw [Tensor.depth_mean]
    simp only [Fintype.expect_eq_sum_div_card,h,zero_div,sum_const_zero]
  rw [Fintype.expect_eq_sum_div_card] at hm
  have hz := (div_eq_zero_iff.mp hm).resolve_right
    (by exact_mod_cast Fintype.card_ne_zero)
  simp only [oracle,Tensor.profile,sum_add_distrib,hz,add_zero,sum_const,card_univ,
    nsmul_eq_mul]

omit [∀ a, Nonempty (R a)] in
theorem prediction_sum (a : Fin n)
    (h : ∑ i, ∑ σ, logs a i σ = if a ∈ U₀ then
      ∑ z, ∑ l, (M.band z).len * ∑ y, (readings A letters a z l y : ℝ) else 0)
    (hperm : a ∈ U₀ → ∀ z l, ∃ f : R a ≃ Y a, ∀ i,
      credit a z l i = readings A letters a z l (f i)) :
    ∑ i, prediction M U₀ credit logs a i = 0 := by
  simp only [prediction,sum_sub_distrib,h]
  by_cases ha : a ∈ U₀
  · simp only [ha,ite_true,sub_eq_zero]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    obtain ⟨f,hf⟩ := hperm ha z l
    rw [←Finset.mul_sum]
    simp only [hf]
    exact congrArg ((M.band z).len * ·) (f.sum_comp
      (fun y => (readings A letters a z l y:ℝ))).symm
  · simp [ha]

#print axioms fee_oracle
#print axioms oracle_sum
#print axioms prediction_sum
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
