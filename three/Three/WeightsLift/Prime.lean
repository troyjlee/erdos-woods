import Three.WeightsLift.Rows
import Three.WeightsLift.Good
import P.M61457

/-!
# Prime choice for the 22 columns

This is the conclusion of P.M61457 at length two. It requires
only the restricted initial rows and the positive translation,
together with the numerical conditions on the frame.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.WeightsLift
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem prime (hu : K.w919035) (supply : Levels.Supply K) (hp : K.w007501)
    (hs : w554842 K dep τ) (h22 : Fintype.card (w036615 dep) ≤ 22)
    (w867326 : List (ι → ℝ≥0)) (M : ℤ) (w965095 : w867326.length ≤ K.Q) (hM : M ≠ 0)
    (w625586 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : v235887 K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ w867326, (∀ l, ω l = τ l ∨ ω l = 0) → a.w655499 ω := by
  obtain ⟨R⟩ := rows hu supply hs h22
  obtain ⟨q, m, hg, hdvd, w597636⟩ := good hu hp hs R w867326 M w965095 hM w625586
  obtain ⟨w354342, move, w399197, hoff⟩ := hg.w292467 hu hs
  have w938749 (β : w036615 dep) : w719274 K dep (w766202 K dep τ (β, true)) + K.w544112 ≤
      w719274 K dep (w766202 K dep τ (β, false)) := by
    have htop := (w614258 hs (G.w036615.v153197 β)).2.1
    have : 0 ≤ (w183528 K τ (G.w036615.v153197 β) : ℝ) * K.w861225 := by
      have := hu.w026634; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.w705503; positivity
    change K.w544112 + K.w544112 ≤ w719274 K dep (w473205 K dep β (w183528 K τ (G.w036615.v153197 β)))
    rw [w197139 β htop]
    linarith [hu.w169921.2.2.2.1]
  refine ⟨⟨q, R.v922057 q m, R.v761929, w719274 K dep ∘ w766202 K dep τ,
    fun l => m * w183528 K τ l, move, hg.mem, ((A.pl q).w453492 _ 0).2.1, R.w495615,
    fun _ => w006251 hu _, w938749, w354342, w399197, fun z hz => (hoff z hz).2, hg.w667249 hu hs,
    hg.w230475 hu hs, hg.w153483 hu hs, hg.w981697 hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.w368079 q m ω, ((A.pl q).w453492 _ 0).2.1, hg.w813668 hu hs ω hτ (w597636 ω hω),
      fun z hz w465981 => hg.w484897 hu hs ω z _ w465981 (hoff z hz).1⟩⟩

end ErdosWoods.Three.WeightsLift
