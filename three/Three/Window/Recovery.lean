import Three.Window.Envelope
import Three.Refine.WideRate
import Three.Refine.Ordered
import Three.Simplex.Tails
import Three.Simplex.Gross
import Three.Simplex.Shift
import Three.Simplex.Lower

/-! # The retained measure for the exact Gaussian profile -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory
noncomputable section
namespace ErdosWoods.Three.Window.Broad
open w439130 w439130.w873140 w357961
open w357961.w322504 w357961.v747052
open Volume Volume.Two Ambient
open Refine.Box (Labels count upperOnly order_le)
open Refine.Normal (tail_zero)
open Refine.Tilt (surcharge fee fee_prefix varying varying_nonneg high_loss rate)
open Simplex (lattice offset)

variable {p : ℕ} [Fact p.Prime] {σ : ℝ}

def price (σ : ℝ) (_ : Labels) : ℝ := outlier σ + 1/(2*σ)

def step (σ : ℝ) (i : ℕ) : ℝ := varying i * home σ

theorem single_price (h : m ≤ σ) (S : Chart p depth 2 a e σ apertures) (hx : Exact S.X)
    (I : Finset Labels) (β : Labels) (hβ : β ∉ I) (ho : ∀ γ ∈ I, priority β ≤ priority γ) :
    let P := params σ
    w553964 (S.Z.G.v121055 (lattice p P free (offset P I)) ⊓ Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥)
        ≤ price σ β + step σ I.card := by
  intro P
  let τ := Volume.residual β.1.2 (σ^2) (10970881/10000000*σ)
  have hσ : 0 < σ := by linarith only [huge σ h]
  have j : β.1.2 = 0 ∨ β.1.2 = 1 := by have := order_le β; omega
  have key := Simplex.priced_tail bounds w923424 p Axis depth 2 a e σ S free I β hβ
    (10970881/10000000) (144011/1000000) (by norm_num) (by rcases j with j|j <;> norm_num [j,a])
    (gap h) τ (fun E c => hx β E c (10970881/10000000*σ))
  unfold price step
  rw [add_comm _ (varying _ * home _),←add_assoc]
  refine key.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  change τ * moved σ I ≤ varying I.card * home σ
  have h₀ : 0 ≤ home σ := measureReal_nonneg
  dsimp only [τ]
  rcases j with j|j
  · rw [j,tail_zero hσ (by norm_num),zero_mul]
    exact mul_nonneg (varying_nonneg _) h₀
  · have hI : upperOnly I := by
      intro γ hγ
      have hle := ho γ hγ
      have := order_le γ
      by_cases hγl : γ = last
      · exact hγl ▸ last_eq
      simp only [priority,j,hγl,↓reduceIte] at hle
      split at hle <;> omega
    have hlast : last ∉ I := by
      intro h
      have hne : β ≠ last := fun he => hβ (he.symm ▸ h)
      have hle := ho last h
      simp [priority,j,hne] at hle
    rw [j]
    refine le_trans (mul_le_mul_of_nonneg_left (moved_bound h hI hlast (fee_prefix I hI))
      measureReal_nonneg) ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (high_loss hσ (Refine.Wide.early5 hI β j hβ)) h₀

theorem sum_price (h : m ≤ σ) :
    (∑ β : Labels, price σ β) + (∑ i ∈ Finset.range (Fintype.card Labels), step σ i) ≤
      981938/1000000 * home σ + 3/2 * (Fintype.card Labels:ℝ)/σ := by
  have pay := mul_le_mul_of_nonneg_right rate (by exact measureReal_nonneg : 0 ≤ home σ)
  have tail := mul_le_mul_of_nonneg_left (mass_bounds h).2
    (Nat.cast_nonneg (α := ℝ) (Fintype.card Labels))
  simp only [price, step,Finset.sum_add_distrib, ←Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  have clean : (Fintype.card Labels:ℝ) * (1/σ) + Fintype.card Labels * (1/(2*σ)) =
      3/2 * Fintype.card Labels / σ := by ring
  linarith only [pay,tail,clean]

theorem removed (h : m ≤ σ) (S : Chart p depth 2 a e σ apertures) (hx : Exact S.X) :
    let P := params σ
    w553964 (S.Z.G.v121055 (lattice p P free 0) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      981938/1000000 * home σ + 3/2 * (Fintype.card Labels:ℝ)/σ := by
  intro P
  let V : Finset Labels → S.Z.N.Sub Unit := fun I => S.Z.G.v121055 (lattice p P free (offset P I))
  let f := fun β : Labels => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)
  have hc : ∀ β γ, Commute (f β) (f γ) := fun β γ =>
    (S.Z.commute β γ 0 0).1.pow_pow _ _
  have hcost := Refine.Box.by_priority priority V f (price σ) (step σ) hc (single_price h S hx)
    (fun I β hβ => Simplex.carry S.Z.tow404550 P free I β hβ)
  have first : S.Z.G.v121055 (lattice p P free 0) ≤ V ∅ := by
    have eq : offset P (∅ : Finset Labels) = 0 := by funext i; simp [offset]
    exact le_of_eq (by unfold V; rw [eq])
  exact (w168669 (inf_le_inf_right _ first)).trans (hcost.trans (sum_price h))

theorem retains (h : m ≤ σ) (S : Chart p depth 2 a e σ apertures) (hx : Exact S.X) : Simplex.retains S free surplus := by
  let P := params σ
  have income : home σ ≤ w553964 (S.Z.G.v121055 (lattice p P free 0)) := Simplex.gross S free
  have mass := (mass_bounds h).1
  rw [quarter_price] at mass
  have charge := removed h S hx
  change surplus - 3/2 * (Fintype.card Labels:ℝ)/σ ≤
    w553964 (S.Z.G.v121055 (lattice p P free 0)) -
    w553964 (S.Z.G.v121055 (lattice p P free 0) ⊓ S.Z.kernel ⌈P.N⌉₊)
  unfold surplus
  linarith only [mass,income,charge]

end ErdosWoods.Three.Window.Broad
