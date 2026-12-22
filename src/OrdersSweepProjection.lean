import OrdersSweepNoise

/-!
# Archimedean sweep with a preassigned integral predictor

The prediction may be made separately at every embedding. Its norm
requirement is just the squared Euclidean norm of the residual row
with the input columns scaled.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Real
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  {X : Type} [Fintype X] [Nonempty X] {Y : Type} [Fintype Y] [Nonempty Y]
  {A : Type} [Fintype A]
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Env X} {I : Sector} {t h : ℝ}

variable {Q : Read L (fun _ => E)}


variable {w : A → ℝ} {q : ℝ} {D : Emb K → ℝ} {y : X → A → 𝓞 K}
  {r : X → 𝓞 K} {z : Y → 𝓞 K}


structure Forecast (y : X → A → 𝓞 K) (r : X → 𝓞 K) (w : A → ℝ) (D : Emb K → ℝ) where
  coeff : Emb K → A → ℂ
  predict : X → Emb K → ℂ
  agree : ∀ σ x, σ (r x) - predict x σ = ∑ a, coeff σ a * σ (y x a)
  length : ∀ σ, ∑ a, ‖coeff σ a‖^2 * exp (2 * w a) ≤ exp (2 * D σ)

namespace Forecast
variable (F : Forecast y r w D)

omit [NumberField K] in
theorem center (hf : Swaps y) (hy : ∀ x (σ : Emb K) a, ‖σ (y x a)‖ ≤ exp (w a + q))
    (hz : ∀ x (σ : Emb K), ‖σ (z x)‖ ≤ exp (D σ + q - log m)) :
    ∃ b : Emb K → ℂ, ∀ σ, (𝔼 x : X × Y,
      ‖residual m (noisy m r z x) (F.predict x.1 + b) σ‖ ^ 2) ≤
      exp (D σ + q - log m + 3) ^ 2 := by
  choose b hb using fun σ : Emb K => variance (l:=fun a : 𝓞 K => σ (a:K)) (F.coeff σ) hf
    (fun x a => hy x σ a) (F.length σ)
  refine ⟨b,fun σ => ?_⟩
  let f (x:X) := (∑ a, F.coeff σ a * σ (y x a)) - b σ
  have hv : (𝔼 x, ‖f x‖^2) ≤ 4 * exp (D σ+q)^2 := hb σ
  have ht := perturb (g:=fun z' => σ (z z')) hv (fun x => hz x σ)
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) ht
  intro x _
  rw [noisy_residual,residual,Pi.add_apply,←sub_sub,F.agree]

variable {G : Env Y} {P : Read L (fun _ => E.prod G)}

theorem entropy (hf : Swaps y) (hy : ∀ x (σ : Emb K) a, ‖σ (y x a)‖ ≤ exp (w a + q))
    (hz : ∀ x (σ : Emb K), ‖σ (z x)‖ ≤ exp (D σ + q - log m))
    (hr : E.Typed I r) (hp : E.Typed I F.predict) (hw : G.Typed I z)
    (ht : t ≤ h) (hc : ∀ σ, log m ≤ D σ + q)
    (hl : see L (E.prod G) t (noisy m r z) ≤ P)
    (ha : see L (E.prod G) h (F.predict ∘ Prod.fst) ≤ P)
    (hb : see L (E.prod G) h (modO m ∘ noisy m r z) ≤ P) :
    (P ⊔ see L (E.prod G) h (noisy m r z)).Bound P
      (Asymptotic.const u (I.mass * (h-t) *
        (∑ σ, (D σ + q - log m + 10)))) := by
  obtain ⟨b,hm⟩ := F.center hf hy hz
  have s (σ : Emb K) : 0 ≤ D σ + q - log m + 3 := by linarith only [hc σ]
  have ht' : (E.prod G).Typed I (noisy m r z) := by
    intro x y e
    simp only [noisy,hr e.1,hw e.2]
  have hp' : (E.prod G).Typed I (fun x => F.predict x.1 + b) := by
    intro x y e
    simp only [hp e.1]
  have hu : see L (E.prod G) h (fun x => F.predict x.1 + b) ≤ P := by
    refine Read.le_iff.mpr fun W x hx => ?_
    have hw' := (World.sees_tap.mp (Read.le_iff.mp ha _ _ hx)).2
    exact World.sees_tap.mpr ⟨hx.assigns,hw'.map (fun _ c => c+b)⟩
  have he (σ : Emb K) : D σ + q - log m + 3 + 7 = D σ + q - log m + 10 := by ring
  simpa only [he] using price ht' hp' ht s hm hl hu hb

#print axioms entropy
end Forecast
end ErdosWoods.Comparison.Orders.Tree.Sweep
