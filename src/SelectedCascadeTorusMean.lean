import SelectedCascadeStrict
import SelectedCascadeTwirl
/-! The averaged analytic price is the uncorrected local quadratic form. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

namespace Sheet
open Gate
variable {B : Board D} (g : Sheet B N)

open Filter Topology
variable {m : D → ℝ} {r : ℝ}

theorem branch (c : ℂ) (v : Point D N → ℂ) :
    g.line (c • v) = c • g.line v := by
  ext i j
  cases i using tip_cases with
  | ht d => simp [line]
  | hs e =>
    simp only [line,Matrix.smul_apply,move_src]
    split <;> simp [leg,mul_left_comm]

theorem uniform_prices (hr : 0 < r) (hh : r < 1) (hm : ∀ d, 0 < m d)
    {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ v, g.Rim r m v → ∀ x, (∀ i, ‖x i‖ ≤ M) →
      g.price v x ≤ (g.A.gate.approx (g.line v) (g.A.enter x) n).re + ε := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.prod {v | g.Rim r m v}
        {x : Point D N → ℂ | ∀ i, ‖x i‖ ≤ M},
      ∀ z : ℂ, ‖z‖ ≤ exp (-(n:ℝ)) →
        g.price u.1 u.2 ≤ (g.A.gate.approx (g.line u.1) (g.A.enter u.2) n).re + ε from
    this.mono fun n hn v hv x hx =>
      hn (v,x) ⟨hv,hx⟩ 0 (by rw [norm_zero]; exact (exp_pos _).le)
  apply uniform_shrink ((g.rim_compact hr hh hm).prod (box_compact M))
  intro n u δ p hp hn hu _
  have hv : g.Rim r m p.1 := hp.1
  have hu' : Tendsto (fun i => g.A.enter (u i).2) atTop (𝓝 (g.A.enter p.2)) :=
    lim_move tendsto_const_nhds hu.snd_nhds
  have ht := g.A.gate.approx_lim hn hv.damping
    ((g.line_cont.tendsto _).comp hu.fst_nhds) hu'
  have hh' := (g.prices hv hu.fst_nhds hu.snd_nhds).sub
    (Complex.continuous_re.continuousAt.tendsto.comp ht)
  change Tendsto _ _ (𝓝 (g.price p.1 p.2 - g.price p.1 p.2)) at hh'
  rw [sub_self] at hh'
  exact (hh'.eventually (ge_mem_nhds he)).mono fun i hi =>
    sub_le_iff_le_add'.mp hi

theorem Rim.turn {g : Sheet B N} {v : Point D N → ℂ} (h : g.Rim r m v)
    {c : ℂ} (hc : ‖c‖ = 1) : g.Rim r m (c • v) :=
  ⟨h.pos,h.lt,h.mass,fun i => by simp [hc,h.norm]⟩

theorem mean_bound (hr : 0 < r) (hh : r < 1) (hm : ∀ d, 0 < m d)
    {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∀ᶠ q in atTop, ∀ z : ℂ, IsPrimitiveRoot z q → ∀ v, g.Rim r m v →
      ∀ x, (∀ i, ‖x i‖ ≤ M) →
        (𝔼 j : Fin q, g.price (z^j.val • v) x) ≤ g.toGauge.value x + ε := by
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop 0).and (g.uniform_prices hr hh hm he M)).exists
  filter_upwards [eventually_gt_atTop n] with q hq
  intro z hz v hv x hx
  have hq' := hn.trans hq
  have hphase (j : Fin q) : ‖z^j.val‖ = 1 := by
    simp [hz.norm'_eq_one hq'.ne']
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_le_iff₀ (by positivity)]
  refine le_trans (sum_le_sum (fun j _ => hb _ (hv.turn (hphase j)) x hx)) ?_
  simp only [branch,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Complex.re_sum]
  rw [g.A.gate.average _ _ hz hn hq, Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero, Gate.constant,g.A.value_eq]
  exact le_of_eq (by change _ * g.toGauge.value x + _ = _;ring)

#print axioms mean_bound
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
