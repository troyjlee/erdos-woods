import Three.Cutoff.Ideal

/-! # Choosing the lattice representation at all real thresholds -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Cutoff
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {K : w444176 d 2}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}


theorem choose_frame (a : v235887 K dep τ) (h : K.w919035) (hs : w554842 K dep τ)
    (h22 : Fintype.card (w036615 dep) ≤ 22) (supply : Levels.Supply K) :
    Nonempty a.v295377 := by
  choose x ok rep using ideal a h hs h22 supply
  have step : ∀ s t (b : ℝ), ∃ l : ℤ, b*K.w338779 ≤ l ∧
      l ≤ b*K.w338779 + 2*K.w717789 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
        -(K.w717789 4*K.J) ≤ w620020.w653858 d a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases bounded : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨_,hy,_,hn,hD⟩ := rep s t bounded
      have hD := hD.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.tight_le 9) (by norm_num : (0:ℝ) ≤ 2))
          h.w355061.le) h.w705503.le)
      obtain ⟨l,hl⟩ := a.w660632 h hs _ _ (b*K.w338779) (hy.mono h (h.radius_le 33) le_rfl le_rfl) hn hD
      exact ⟨l,hl.1,hl.2.1,fun _ => hl.2.2⟩
    · refine ⟨⌈b*K.w338779⌉,Int.le_ceil _,?_,fun h' => absurd h' bounded⟩
      linarith only [Int.ceil_lt_add_one (b*K.w338779),h.w823120 (by decide : 4 ≤ 60)]
  choose cut low high slope using step
  exact ⟨⟨x,cut,ok,rep,fun s t b => ⟨low s t b,high s t b⟩,slope⟩⟩

#print axioms choose_frame
end ErdosWoods.Three.Cutoff
