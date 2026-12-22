import OrdersD3

/-!
# Archimedean fee of finitely many auxiliary bases

The form rank and signal alphabet are finite and fixed. The common
clearing denominator cancels before computing the RMS size. We use the
RMS estimate from Beal neutral substitution, with every signal and
conjugate allowed a different choice of basis and bands.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution

variable {J X : Type} {A : Env X} {I : J → Type} [∀ j, Fintype (I j)]
variable {p : Nat.Primes}
variable [Finite X] [Nonempty X] [Fintype J]
namespace Family
variable (Y : Family K A I) (R : AuxRows K I p) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
variable (hk : 0 < κ)

def Short (R : AuxRows K I p) (d : J → ℝ) : Prop :=
  ∀ j σ i k (v : InfinitePlace K) e,
    v ((R.row j σ i k).value e) ≤ exp (-((R.part j σ i).hi * d j))

omit [Finite X] [Nonempty X] [Fintype J] in
theorem auxiliary_value (j : J) (σ : Gal(K/ℚ)) (f : Form K (I j)) {τ : ℝ} (hτ : 0 ≤ τ)
    (a : X) :
    ((Y.auxiliary j σ f τ hτ).x a : K) / (Y.auxiliary j σ f τ hτ).d =
      ∑ i, f.value i * (σ • Y.signal j a i : 𝓞 K) := by
  change (∑ i, f.num i * (σ • Y.signal j a i) : 𝓞 K) / (f.den : K) = _
  rw [f.clear,mul_div_cancel_left₀]
  exact_mod_cast f.ne

theorem auxiliary_rms :
    ∃ C : ℝ, ∀ (j : J) (σ : Gal(K/ℚ)) (f : Form K (I j)) (τ : ℝ) (hτ : 0 ≤ τ),
      (∀ (v : InfinitePlace K) i, v (f.value i) ≤ exp (-τ)) →
      (Y.auxiliary j σ f τ hτ).rms ≤ C := by
  let b (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) : ℝ :=
    ∑ i, ‖p.2.2.2 ((p.2.2.1 • Y.signal p.1 p.2.1 i : 𝓞 K) : K)‖
  obtain ⟨C,hC⟩ := (Set.finite_range b).bddAbove
  refine ⟨(3+C^2)/2,fun j σ f τ hτ h => ?_⟩
  let := Fintype.ofFinite X
  unfold Win.rms
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (log_le_self ?_) ?_
  · exact add_nonneg (by split <;> norm_num) (mul_nonneg (exp_pos _).le
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  apply add_le_add (by split <;> norm_num)
  change exp (2*τ) * _ ≤ C^2
  rw [Finset.mul_expect]
  refine Finset.expect_le Finset.univ_nonempty fun v _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le Finset.univ_nonempty fun a _ => ?_
  rw [two_mul,exp_add,←sq,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [←le_inv_mul_iff₀ (exp_pos τ),←exp_neg,auxiliary_value,map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hC (Set.mem_range_self (j,a,σ,v))) (exp_pos _).le))
  unfold b
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (h (.mk v) i) (norm_nonneg _)

open scoped Topology

theorem small_fee (z : ℝ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ B : ℝ, ∀ {p : Nat.Primes} (R : AuxRows K I p), R.m = m →
      (∀ j σ i, B ≤ (R.part j σ i).lo) →
      (∀ j σ i, (R.part j σ i).lo / (R.part j σ i).hi = z) → Short R d →
        κ * (Y.star R hd hk).fee ≤ ε := by
  obtain ⟨C,hC⟩ := Y.auxiliary_rms
  let M := Y.cut.I.mass * |WindowPrice.psi z + C|
  let a (m : ℕ) (B : ℝ) := ∑ j, ∑ _σ : Gal(K/ℚ), ∑ _i : Fin m, ∑ _k : I j, M / B
  have ht : Tendsto (a m) atTop (𝓝 0) := by
    unfold a
    simp only [Finset.sum_const,nsmul_eq_mul,←mul_div_assoc,←Finset.sum_div]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B,hB,hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B,fun {p} R hm h hz hs => ?_⟩
  rw [←hm] at hB'
  apply le_trans _ hB'
  simp only [a,star,phased,map_sum,Test.win,Test.fee_run,Cmd.fee,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ =>
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  rw [Band.width_scale,Band.lo_scale,Band.hi_scale,mul_div_mul_left _ _ hk.ne',hz]
  have hmass : 0 ≤ Y.cut.I.mass := by unfold Sector.mass; positivity
  have hrms : (Y.observe R hd j σ i k).rms ≤ C :=
    hC _ _ _ _ _ (hs j σ i k)
  let D := R.part j σ i
  have hw : D.width ≤ B⁻¹ := calc
    _ ≤ 1 / D.lo := sub_le_self _ (one_div_nonneg.mpr D.hi_pos.le)
    _ ≤ B⁻¹ := by rw [←one_div]; gcongr; exact h j σ i
  calc
    _ = D.width * (Y.cut.I.mass * (WindowPrice.psi z + (Y.observe R hd j σ i k).rms)) := by
      rw [show (Y.observe R hd j σ i k).cut = Y.cut from rfl]
      unfold D
      field_simp
    _ ≤ B⁻¹ * M :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((add_le_add_right hrms _).trans (le_abs_self _)) hmass) D.width_pos.le).trans
        (mul_le_mul_of_nonneg_right hw (mul_nonneg hmass (abs_nonneg _)))
    _ = M / B := by ring

end Family
#print axioms Family.small_fee
end ErdosWoods.Comparison.Orders.Discount
