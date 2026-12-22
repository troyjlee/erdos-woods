import SelectedNullPriors

/-!
# Exact reduction of the mixed energy to two scalar modes

The test can vary on every Galois sheet. Only the other argument needs
to be constant on each hand.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}


variable (z : Weight A E)

variable (v : FinPlace E) (P : Prism v.resPrime E)
open Relative (extend)


theorem enumerate_sum_perm (a b : Weight A E) (u : ℝ) :
    (enumerate v A (a+b) u).Perm (enumerate v A a u ++ enumerate v A b u) := by
  rw [List.perm_iff_count]
  intro x
  obtain ⟨i,g,rfl⟩ := location_surj v x
  simp only [List.count_append,enumerate_count,← sum_add_distrib,Pi.add_apply]
  exact sum_congr rfl fun I _ => by split <;> simp

theorem interaction_diff (a b : Weight A E) (u : ℝ) :
    delta (fun h => interaction P (enumerate v A h u)) a b =
      cross P (enumerate v A b u) (enumerate v A a u) := by
  rw [delta,interaction_perm P (enumerate_sum_perm A v a b u),Haar.interaction_add]
  ring

theorem contact_flat (hh : Homogeneous P) (u : ℝ) :
    r.Flat A w z (fun h => interaction P (enumerate v A h u)) := by
  rw [Flat,interaction_diff,interaction_diff,cross,cross,enumerate_sum,enumerate_sum]
  simp only [← mul_sum]
  apply r.flat_board
  intro g h e I
  exact sum_congr rfl fun i _ => r.prior_side A w v P hh u i g h e

omit [IsGalois ℚ E] in
theorem flat_smul_left (c : ℝ) {L : Weight A E → ℝ} (hl : r.Flat A w z L) :
    r.Flat A w z (fun x => c * L x) := by
  simpa only [Flat,delta,mul_comm _ c] using r.flat_smul A w z c hl

omit [IsGalois ℚ E] in
theorem flat_sub {L R : Weight A E → ℝ} (hl : r.Flat A w z L) (hr : r.Flat A w z R) :
    r.Flat A w z (fun x => L x - R x) := by
  unfold Flat delta at *
  linear_combination hl - hr


variable (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))


theorem finite_flat (hh : ∀ v, Homogeneous (Q v)) :
    r.Flat A w z (finitePair A S Q Y) := by
  unfold finitePair Haar.Division.estimate
  apply r.flat_sum_of
  intro v _
  apply r.flat_smul_left
  apply r.flat_sum_of
  intro I _
  exact r.flat_smul_left A w z I.width (r.contact_flat A w z v (Q v) (hh v) _)

def frequencyEnergy (a : Weight A E) :=
  (frequencyProfile A S Q Y (Function.uncurry a)).energy (localDifferent E S)

theorem energy_flat (hh : ∀ v, Homogeneous (Q v)) :
    r.Flat A w z (frequencyEnergy A S Q Y) := by
  unfold frequencyEnergy
  simp only [frequencyProfile,Profile.energy,frequency_form,Function.curry_uncurry,
    div_eq_mul_inv]
  exact r.flat_sub A w z (r.flat_add A w z
      (r.flat_add A w z (r.gamma_flat A w z) (r.flat_smul_left A w z _ (r.square_flat A w z)))
      (r.flat_smul A w z _ (r.product_flat A w z)))
    (r.finite_flat A w z S Q Y hh)

#print axioms energy_flat
end ErdosWoods.Comparison.Orders.Radicals
