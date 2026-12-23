import Three.MeanScale.Average
import Three.Cutoff.Ideal

/-! # Simultaneous levels with a narrower window and a stronger slope bound -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal BigOperators
namespace ErdosWoods.Three.MeanScale
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}
open w403962.w816080.v235887
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {a : v235887 K dep τ}

structure Accurate (V : a.v295377) : Prop where
  high : ∀ s t b, V.level s t b ≤ b * K.w338779 + 3 * width K
  slope : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(2 * width K * K.J) ≤ w620020.w653858 d a.q a.Λ ((V.rep s t).step (V.level s t b))

theorem choose {K : w444176 d 2} (a : v235887 K dep τ) (h : K.w919035) (hs : w554842 K dep τ)
    (h22 : Fintype.card (w036615 dep) ≤ 22) (supply : Levels.Supply K) :
    ∃ V : a.v295377, Accurate V := by
  choose x ok rep using Cutoff.ideal a h hs h22 supply
  have step : ∀ s t (b : ℝ), ∃ l : ℤ, b*K.w338779 ≤ l ∧
      l ≤ b*K.w338779 + 3*width K ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
        -(2*width K*K.J) ≤ w620020.w653858 d a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases bounded : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨_,hy,_,hn,hD⟩ := rep s t bounded
      obtain ⟨l,hl⟩ := average a h _ _ (b*K.w338779) (hy.mono h (h.radius_le 33) le_rfl le_rfl) hn hD
      exact ⟨l,hl.1,hl.2.1,fun _ => hl.2.2⟩
    · refine ⟨⌈b*K.w338779⌉,Int.le_ceil _,?_,fun h' => absurd h' bounded⟩
      linarith only [Int.ceil_lt_add_one (b*K.w338779),one h]
  choose cut low high slope using step
  have le := smaller h
  have pw := pos h
  refine ⟨⟨x,cut,ok,rep,fun s t b => ⟨low s t b,?_⟩,?_⟩,⟨high,slope⟩⟩
  · linarith only [high s t b,le,pw]
  · intro s t b hs
    apply le_trans _ (slope s t b hs)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [le,pw]) h.w705503.le)

#print axioms choose
end ErdosWoods.Three.MeanScale
