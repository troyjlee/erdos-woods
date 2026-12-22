import OrdersSweepRaise

/-!
# Integral linear forecasts from earlier rows
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Finset
open NumberField Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {X : Type} [Fintype X] [Nonempty X] {Y : Type} [Fintype Y]
  {I : Sector} {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Env X}
  {R Z : Type} [Fintype R] [Fintype Z] {U : Reading L E}

open Matrix
open scoped Matrix
variable {p : R → Finset R} {M : Matrix R Y (𝓞 K)} {w : Y → ℝ}
variable {D : R → Emb K → ℝ} {y : X → Y → 𝓞 K} {i : R} {h : ℝ}


def form (M : Matrix R Y (𝓞 K)) (y : X → Y → 𝓞 K) (i : R) (x : X) :=
  (M *ᵥ y x) i

def Predicted (M : Matrix R Y (𝓞 K)) (p : R → Finset R) (w : Y → ℝ)
    (D : R → Emb K → ℝ) :=
  ∀ i σ, ∃ c : R → ℂ, (∀ j, j ∉ p i → c j = 0) ∧
    ∑ a, ‖(σ (M i a:K) - ∑ j, c j * σ (M j a:K)) * (exp (w a) : ℂ)‖^2 ≤
      exp (2 * D i σ)

variable (c : Emb K → R → ℂ)

def predict (M : Matrix R Y (𝓞 K)) (y : X → Y → 𝓞 K) (x : X) (σ : Emb K) :=
  ∑ j, c σ j * σ (form M y j x : K)

omit [Fintype X] [Nonempty X] [Fintype R] [NumberField K] in
theorem form_eq (σ : Emb K) (x : X) :
    σ (form M y i x : K) = ∑ a, σ (M i a:K) * σ (y x a:K) := by
  simp [form,Matrix.mulVec,dotProduct]

omit [Fintype X] [Nonempty X] [NumberField K] in
theorem residual_eq (σ : Emb K) (x : X) :
    σ (form M y i x : K) - predict c M y x σ =
      ∑ a, (σ (M i a:K) - ∑ j, c σ j * σ (M j a:K)) * σ (y x a:K) := by
  simp only [predict,form_eq,sub_mul,sum_mul,mul_sum,sum_sub_distrib,mul_assoc]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (j:R) (a:Y) =>
    c σ j * (σ (M j a:K) * σ (y x a:K)))]

theorem predict_read (hc : ∀ σ j, j ∉ p i → c σ j = 0)
    (hj : ∀ j ∈ p i, see L E h (form M y j) ≤ U) :
    see L E h (predict c M y) ≤ U := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  refine World.at_pi.mpr fun σ => ?_
  let z : R → W.Val (fun _ => ℂ) :=
    fun j d o => c σ j * σ (form M y j (x d o):K)
  have he (j) (_ : j ∈ univ) : W.At (up h) (z j) := by
    by_cases h₀ : j ∈ p i
    · exact (World.sees_tap.mp (hx.mono (hj j h₀))).2.map
        (fun _ (v : 𝓞 K) => c σ j * σ (v:K))
    · simpa [z,hc σ j h₀] using W.at_const (up h) (fun _ => (0:ℂ))
  refine (World.at_sum he).congr (Eventually.of_forall fun d => funext fun o => ?_)
  rw [Finset.sum_apply,Finset.sum_apply]
  rfl
omit [NumberField K] [Fintype R] [Nonempty X] [Fintype X] in
theorem form_typed (hy : ∀ a, E.Typed I (fun x => y x a)) :
    E.Typed I (form M y i) := by
  intro x x' he
  have hv : y x = y x' := funext fun a => hy a he
  rw [form,form,hv]

theorem Predicted.forecast (hp : Predicted M p w D)
    (hy : ∀ a, E.Typed I (fun x => y x a))
    (hj : ∀ j ∈ p i, see L E h (form M y j) ≤ U) :
    ∃ F : Forecast y (form M y i) w (D i), E.Typed I F.predict ∧
      see L E h F.predict ≤ U := by
  choose c hc he using hp i
  let F : Forecast y (form M y i) w (D i) := {
    coeff := fun σ a => σ (M i a:K) - ∑ j, c σ j * σ (M j a:K)
    predict := predict c M y
    agree := fun σ x => residual_eq c σ x
    length := fun σ => by
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
        mul_pow, ←Real.exp_nat_mul, Nat.cast_ofNat] using he σ }
  refine ⟨F,?_,predict_read c hc hj⟩
  intro x x' eq
  have hv : y x = y x' := funext fun a => hy a eq
  funext σ
  simp only [F,predict,form,hv]

#print axioms Predicted.forecast
end ErdosWoods.Comparison.Orders.Tree.Sweep
