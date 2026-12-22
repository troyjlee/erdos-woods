import OrdersConditional

/-!
# Integral rows and tapped flag coordinates on the arithmetic alphabet

The frame's compatibility with arithmetic representatives is only an
eventual statement separately for each coefficient. A finite row lets
us make it simultaneous, so that the reading after literal pullback is
the exact reading of the integral linear form on the residue alphabet.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical

variable {n : ℕ} {D : Band} {c : ℝ}
variable {F : Jets.Slot p K → Pairing P.R} {N M A B : Pairing P.R}
variable {l h : List (Jets.Slot p K)}
open OAI.NumberTheory.Transcendence.Arith Filter
variable {r : Type} [Fintype r]

def form (m : ℕ) (v : r → 𝓞 K) : (r → ModO K m) →+ ModO K m where
  toFun x := ∑ k, modO m (v k) * x k
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]

theorem arithmetic_row (v : r → 𝓞 K) (U : BProbe L I T.X) :
    (U.pull (row T.C (P.of ∘ v))).pull (literals T r) =
      (U.pull T.lit).pull (fun _ => form (p.val^b.n) v) := by
  rw [pull_pull,pull_pull]
  apply pull_congr
  filter_upwards [eventually_all.mpr (fun k => T.compatible (v k))] with i hi x
  change row T.C (P.of ∘ v) i (fun k => T.literal i (x k)) =
    T.literal i (∑ k, modO _ (v k) * x k)
  rw [row_apply,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Function.comp_apply,hi,map_mul]

def listen (r : Type) [Fintype r] (m : ℕ) [NeZero m] (A : Matrix r r (𝓞 K)) (d : r → ℝ) :
    BProbe L I (fun _ => r → ModO K m) :=
  Finset.univ.sup fun a => (BProbe.tap (d a)).pull fun _ => form m (A a)

theorem applied (A : Matrix r r (𝓞 K)) (f : r → Strip b) :
    (((bundle (fun a => T.F I (f a))).pull (act T.C (A.map P.of))).pull (literals T r)) =
      Finset.univ.sup fun a => ((T.F I (f a)).pull T.lit).pull (fun _ => form (p.val^b.n) (A a)) := by
  rw [bundle,pull_finset_sup,pull_finset_sup]
  apply congrArg (fun p : r → BProbe L I (fun _ => r → ModO K (p.val^b.n)) => Finset.univ.sup p)
  funext a
  rw [pull_pull (T.F I (f a)) (coordinate T.X a)]
  have he : (fun i => (coordinate T.X a i).comp (act T.C (A.map P.of) i)) =
      row T.C (P.of ∘ A a) := by
    funext i
    apply AddMonoidHom.ext
    intro x
    rfl
  rw [he]
  exact arithmetic_row T I (A a) (T.F I (f a))

theorem beneath (A : Matrix r r (𝓞 K)) (f : r → Strip b) (d : r → ℝ)
    (h : ∀ k, (f k).Ceil (d k)) :
    (((bundle (fun a => T.F I (f a))).pull (act T.C (A.map P.of))).pull (literals T r)) ≤
      listen I r (p.val ^ b.n) A d := by
  rw [applied T I]
  exact Finset.sup_mono_fun fun k _ => pull_mono _ ((le_tap (h k).nonneg).mpr
    ((T.ceil_F I _ (h k)).pull (h k).nonneg _))

theorem reserve_ceil {d w : ℝ} (hg : g.On D) (hd : 0 ≤ d) (hw : 0 ≤ w) (he : w ≤ D.lo*d) :
    (reserve g w).Ceil d := by
  intro t ht
  by_cases h : t ∈ D
  · exact (mul_le_mul_iff_right₀ ht).mp
      ((reserve_low g hw t ht).trans (he.trans (mul_le_mul_of_nonneg_right h.1 hd)))
  · rw [(hg.of_le (reserve_le g w)) h]
    exact hd

/-- Reading the low-energy portions of all coordinates costs no more
than the actual arithmetic flag taps at the given depths. -/
theorem flag_le (s : Jets.Slot p K) (A : Pairing (𝓞 K)) (z : Fin 2 → P.R) (d : Rows n → ℝ)
    (hg : g.On D) (hd : ∀ k, 0 ≤ d k)
    (he : ∀ k : Rows n, P.w s (monomial z k) ≤ D.lo*d k) :
    flagged T I s (A.map P.of) z n g ≤ listen I (Rows n) (p.val ^ b.n) (rho n A) d := by
  rw [flagged, ← rho_map]
  exact beneath T I (rho n A) _ _ fun k =>
    reserve_ceil hg (hd k) (P.w_nonneg _ _) (he k)

#print axioms flag_le
end ErdosWoods.Comparison.Orders.Jet
