import OrdersPrefix

/-!
# Conditional comparison after a common arithmetic prefix

The same prefix multiplier acts on every coordinate of the input. Through
literal restriction this is the action of the integral prism coefficient,
which commutes with changes of basis, in particular the coordinate change
giving the calibrated tap savings.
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
variable {r : Type} [Fintype r] [DecidableEq r]

def times (r : Type) (m : ℕ) (a : 𝓞 K) (_i : ι) :
    (r → ModO K m) →+ (r → ModO K m) :=
  diag (fun _ : r => fun _ : ι => AddMonoidHom.mulLeft (modO m a)) _i

theorem represent {Y : BProbe L I (fun i => r → T.X i)} (a : 𝓞 K) :
    (Y.pull (literals T r)).pull (times r (p.val^b.n) a) =
      (Y.pull (multiplied T (P.of a))).pull (literals T r) := by
  rw [multiplied, Matrix.smul_one_eq_diagonal, act_diag T.C, pull_pull, pull_pull]
  refine pull_congr Y ?_
  filter_upwards [T.compatible a] with i hi x
  ext j
  change T.literal i (modO _ a * x j) = T.C.rep (P.of a) i * T.literal i (x j)
  rw [map_mul,hi]

theorem times_comm (Y : BProbe L I (fun i => r → T.X i)) (a : P.R)
    (M : Matrix r r P.R) :
    (Y.pull (multiplied T a)).pull (act T.C M) =
      (Y.pull (act T.C M)).pull (multiplied T a) := by
  rw [multiplied, act_mul T.C, act_mul T.C, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

theorem at_flag_prefix (hs : g.Simple) (s : Jets.Slot p K) (q : 𝓞 K)
    {A B : Pairing P.R} (ha : A * B = 1) (hb : B * A = 1)
    (z : Fin 2 → P.R) (ht : ∀ a, P.isTeich (z a)) (hn : ∀ a, z a ≠ 0)
    (F : Jets.Slot p K → Pairing P.R) (l h : List (Jets.Slot p K)) (n : ℕ) :
    (((gallery T I F l h n g).pull (literals T (Rows n))).pull (times (Rows n) (p.val^b.n) q)).defect
      (flagged T I s A z n g) =
    (incurred T I (fun i => F i * (B * Matrix.diagonal z)) l h n g (P.of q)).cap := by
  have he (a : Rows n) : monomial z a ≠ 0 := by
    suffices huv : P.ev s (monomial z a) ≠ 0 from fun h' => huv (by rw [h',map_zero])
    rw [monomial,map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ (P.teich_ne (ht 0) (hn 0) s))
      (pow_ne_zero _ (P.teich_ne (ht 1) (hn 1) s))
  have hu : (gallery T I F l h n g).pull (multiplied T (P.of q)) ≤ ambient T I (Rows n) g :=
    le_trans (pull_mono _ (gallery_le T I F l h n g)) (ambient_pull T I (P.of q • 1) g)
  rw [represent T I q,flagged, conditional T I (rho_inv n ha) (rho_inv n hb) hs s _
    (monomial_teich P z ht) he hu, times_comm T I, incurred, ← gallery_pull T I F,
    rho_mul n B, rho_diag]
  rfl

#print axioms at_flag_prefix
end ErdosWoods.Comparison.Orders.Jet
