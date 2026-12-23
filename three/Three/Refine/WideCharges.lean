import Three.Refine.WideMass
import Three.Refine.WideRate
import Three.Refine.Ordered
import Three.Volume.Tails
import Three.Volume.Retain

/-! # The retained measure for the wider aperture -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory
noncomputable section
namespace ErdosWoods.Three.Refine.Wide
open w439130 w439130.w873140 w357961
open w357961.w322504 w357961.v747052
open Volume Volume.Two Ambient Threshold
open Box (Labels count upperOnly order_le)
open private w546481 from P.M43350

variable {p : ℕ} [Fact p.Prime] {σ : ℝ}

def price (σ : ℝ) (β : Labels) : ℝ :=
  fixed β.1.2 * home σ + outlier σ + 1/(2*σ)

def step (σ : ℝ) (i : ℕ) : ℝ := varying i * home σ

theorem single_price (h : m ≤ σ) (S : Chart p depth 2 a e σ apertures)
    (I : Finset Labels) (β : Labels) (hβ : β ∉ I) (ho : ∀ γ ∈ I, β.1.2 ≤ γ.1.2) :
    let P := params σ
    w553964 (S.Z.G.v121055 {t | ∀ β', w614340 p t β' - shift σ I β' ∈
      Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓ Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥)
        ≤ price σ β + step σ I.card := by
  intro P
  have h₀ : 0 ≤ home σ := measureReal_nonneg
  unfold price step
  by_cases hj : β.1.2 = 0
  · have key := depth_tail bounds w923424 p Axis depth 2 a e σ S I β hβ
      (2*a-1852/100000) (1852/100000) (by norm_num [a]) (by norm_num [hj,a]) (gap h)
    refine key.trans (le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (varying_nonneg _) h₀)))
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    rw [hj]
    refine le_trans (mul_le_mul_of_nonneg_left (moved_bound h (fee_all I)) (Real.exp_pos _).le) ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right low_loss h₀
  · have j : β.1.2 = 1 := by have := order_le β;omega
    have hI : upperOnly I := by
      intro γ hγ
      have := ho γ hγ
      have := order_le γ
      omega
    have key := depth_tail bounds w923424 p Axis depth 2 a e σ S I β hβ
      (a-1852/100000) (1852/100000) (by norm_num [a]) (by norm_num [j,a]) (gap h)
    have earn := mul_le_mul_of_nonneg_left (moved_bound h (fee_prefix I hI))
      (Real.exp_pos (-(a-1852/100000)^2/4)).le
    rw [←mul_assoc] at earn
    have bound := earn.trans (mul_le_mul_of_nonneg_right (high_loss (early hI β j hβ)) h₀)
    rw [add_comm _ (varying _ * home _),←add_assoc,←add_assoc]
    exact key.trans (add_le_add (add_le_add (bound.trans
      (le_add_of_nonneg_right (mul_nonneg (fixed_nonneg _) h₀))) le_rfl) le_rfl)

theorem sum_price (h : m ≤ σ) :
    (∑ β : Labels, price σ β) + (∑ i ∈ Finset.range (Fintype.card Labels), step σ i) ≤
      124/125 * home σ + 3/2 * (Fintype.card Labels:ℝ)/σ := by
  have pay := mul_le_mul_of_nonneg_right rate (by exact measureReal_nonneg : 0 ≤ home σ)
  have tail := mul_le_mul_of_nonneg_left (mass_bounds h).2
    (Nat.cast_nonneg (α := ℝ) (Fintype.card Labels))
  simp only [price, step,Finset.sum_add_distrib, ←Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  have clean : (Fintype.card Labels:ℝ) * (1/σ) + Fintype.card Labels * (1/(2*σ)) =
      3/2 * Fintype.card Labels / σ := by ring
  linarith only [pay,tail,clean]

theorem removed (h : m ≤ σ) (S : Chart p depth 2 a e σ apertures) :
    let P := params σ
    w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      124/125 * home σ + 3/2 * (Fintype.card Labels:ℝ)/σ := by
  intro P
  let V : Finset Labels → S.Z.N.Sub Unit := fun I => S.Z.G.v121055 {t | ∀ β,
    w614340 p t β - shift σ I β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let f := fun β : Labels => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)
  have hc : ∀ β γ, Commute (f β) (f γ) := fun β γ =>
    (S.Z.commute β γ 0 0).1.pow_pow _ _
  have hcost := Box.scheduled V f (price σ) (step σ) hc (single_price h S)
    (fun I β hβ => w546481 S.Z.tow404550 _ _ _ I β hβ)
  have first : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
    refine S.Z.G.w020777 fun t ht _ β => ?_
    simpa [shift] using ht β
  exact (w168669 (inf_le_inf_right _ first)).trans (hcost.trans (sum_price h))

theorem retains (h : m ≤ σ) (S : Chart p depth 2 a e σ apertures) : S.retains credit := by
  let P := params σ
  have income : home σ ≤ w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := S.gross
  have mass := (mass_bounds h).1
  rw [quarter_price] at mass
  have charge := removed h S
  change credit - 3/2 * (Fintype.card Labels:ℝ)/σ ≤
    w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) -
    w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
  unfold credit
  linarith only [mass,income,charge]

end ErdosWoods.Three.Refine.Wide
