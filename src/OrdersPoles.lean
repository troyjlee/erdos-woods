import OrdersFrobenius

/-!
# Pole windows from arbitrary-order supplies

A resonant band has its divide-by-p image inside the source band.
The additional log-depth needed in the target window is paid directly
by the given headroom. There is no common order or order-two cutoff.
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
open Jets
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable [IsGalois ℚ K]
open NeutralSubstitution

structure Pole (K : Type) [Field K] [NumberField K] (r : Type) where
  label : Gal(K/ℚ)
  band : Band
  order : ℕ
  row : r → 𝓞 K

namespace Pole

def amount (a : Pole K r) (v : FinPlace K) : ℝ :=
  a.order * log v.resPrime.val

def Resonates (a : Pole K r) (v : FinPlace K) (σ : Gal(K/ℚ)) (D : Band) : Prop :=
  (twist v a.label)⁻¹ = σ ∧ ∀ z ∈ D, z / v.resPrime.val ∈ a.band

def stream (a : Pole K r) (y : r → W.Val (fun _ => 𝓞 K)) : W.Val (fun _ => 𝓞 K) :=
  fun i ω => ∑ k, a.row k * y k i ω

variable [Profiles] {a : Pole K r} {σ : Gal(K/ℚ)} {δ : ℝ}

theorem harvest (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    (hd : 0 ≤ δ) (hr : a.Resonates v σ D)
    (he : ∀ z ∈ D, a.amount v / z ≤ δ)
    {y : r → W.Val (fun _ => 𝓞 K)} (hy : ∀ i, W.HasTapMod c t 0 (y i))
    (hx : Sends L W c a.label (a.band.scale κ hk) a.order (t + δ) (a.stream y)) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 t (κ * a.amount v)) (σ • (a.stream y)) := by
  have hp := prime_pos v.resPrime
  have hzero : 0 ≤ κ * a.amount v :=
    mul_nonneg hk.le (mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le)
  rw [← hr.1]
  refine delivers hk hu ((D.scale κ hk).window_lid ..) ht
    (le_add_of_nonneg_right hd) ?_ ?_ hx
    (World.hasTapMod_pointwise_sum (fun i _ => (hy i).mul_left _))
  · intro z hz
    by_cases h : z ∈ D.scale κ hk
    · rw [Band.lid_of_mem _ _ _ _ h,max_eq_right (add_nonneg ht (div_nonneg hzero hz.le)),
        add_sub_cancel_left,mul_div_cancel₀ _ hz.ne']
      exact le_rfl
    rw [Band.lid_of_notMem _ _ _ _ h]
    exact (mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.mpr ht)).trans hzero
  intro z hz
  by_cases h : (v.resPrime.val : ℝ) * z ∈ D.scale κ hk
  · have hm := (Band.mem_scale ..).mp h
    have hm' : z ∈ a.band.scale κ hk := by
      rw [Band.mem_scale]
      have h' := hr.2 _ hm
      rwa [mul_div_assoc,mul_div_cancel_left₀ _ hp.ne'] at h'
    rw [Band.lid_of_mem _ _ _ _ h,Band.up_of_mem _ _ _ hm']
    refine max_le_max ht (add_le_add le_rfl (le_trans (le_of_eq ?_) (he _ hm)))
    field_simp
  rw [Band.lid_of_notMem _ _ _ _ h]
  exact ht.trans ((a.band.scale κ hk).window_up .. |>.le hz)

end Pole
#print axioms Pole.harvest
end ErdosWoods.Comparison.Orders.Discount
