import OrdersPartition
import OrdersTeich

/-!
# Conditional literal capacity under diagonal energy constraints

One may first read the coordinates of an integral flag basis below a
chosen energy profile. The additional charge of a whole jet gallery then
equals the *absolute* capacity of the gallery in the shifted chart.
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
variable {r : Type} [Fintype r] [DecidableEq r]

omit [DecidableEq r] in
theorem defect_restrict (hs : g.Simple) {U V : BProbe L I (fun i => r → T.X i)}
    (hU : U ≤ ambient T I r g) (hV : V ≤ ambient T I r g) :
    (U.pull (literals T r)).defect (V.pull (literals T r)) = U.defect V := by
  rw [defect, ← pull_sup, restrict T I hs (sup_le hU hV), restrict T I hs hV, defect]

theorem defect_basis {A B : Matrix r r P.R} (h : A*B = 1)
    (U V : BProbe L I (fun i => r → T.X i)) :
    (U.pull (act T.C A)).defect (V.pull (act T.C A)) = U.defect V := by
  apply le_antisymm (defect_pull_le _ _ _)
  have he := defect_pull_le (act T.C B) (U.pull (act T.C A)) (V.pull (act T.C A))
  rwa [act_mul T.C, act_mul T.C, h, act_one T.C, act_one T.C] at he

def escrow (s : Jets.Slot p K) (z : r → P.R) (g : Strip b) :=
  bundle (fun a => T.F I (reserve g (P.w s (z a))))

omit [DecidableEq r] in
theorem escrow_le (s : Jets.Slot p K) (z : r → P.R) (A : Matrix r r P.R) (g : Strip b) :
    (escrow T I s z g).pull (act T.C A) ≤ ambient T I r g :=
  le_trans (pull_mono _ (bundle_mono fun _ => T.F_mono I (reserve_le g _))) (ambient_pull T I A g)

theorem conditional {A B : Matrix r r P.R} (ha : A * B = 1) (hb : B * A = 1)
    (hs : g.Simple) (s : Jets.Slot p K) (z : r → P.R)
    (ht : ∀ a, P.isTeich (z a)) (hn : ∀ a, z a ≠ 0)
    {U : BProbe L I (fun i => r → T.X i)} (hU : U ≤ ambient T I r g) :
    (U.pull (literals T r)).defect
      (((escrow T I s z g).pull (act T.C A)).pull (literals T r)) =
    (U.pull (act T.C (B * Matrix.diagonal z))).cap := by
  rw [defect_restrict T I hs hU (escrow_le T I s z A g), ← defect_basis T I hb,
    act_mul T.C _ A B, ha, act_one T.C, escrow, ← energy_kernel T I s z ht hn,
    over_kernel ((pull_mono _ hU).trans (ambient_pull T I B g)), act_mul T.C]

theorem gallery_pull (F : Jets.Slot p K → Pairing P.R) (U : Pairing P.R)
    (l h : List (Jets.Slot p K)) (n : ℕ) (g : Strip b) :
    (gallery T I F l h n g).pull (act T.C (rho n U)) =
      gallery T I (fun i => F i * U) l h n g := by
  simp only [gallery,rows,read,pull_finset_sup,row_comp T.C,rho_mul]
  rfl

def monomial (z : Fin 2 → P.R) (a : Rows n) := z 0 ^ a.val * z 1 ^ (n-a.val)

theorem monomial_teich (P : Prism p K) (z : Fin 2 → P.R)
    (ht : ∀ k, P.isTeich (z k)) (a : Rows n) : P.isTeich (monomial z a) := by
  have h (k m) : P.isTeich (z k ^ m) := by
    induction m with
    | zero => simpa using P.teich_one
    | succ m ih => rw [pow_succ]; exact P.teich_mul ih (ht k)
  exact P.teich_mul (h 0 _) (h 1 _)

def flagged (s : Jets.Slot p K) (A : Pairing P.R) (z : Fin 2 → P.R)
    (n : ℕ) (g : Strip b) :=
  ((escrow T I s (r := Rows n) (monomial z) g).pull (act T.C (rho n A))).pull (literals T (Rows n))

theorem at_flag (hs : g.Simple) (s : Jets.Slot p K)
    {A B : Pairing P.R} (ha : A * B = 1) (hb : B * A = 1)
    (z : Fin 2 → P.R) (ht : ∀ a, P.isTeich (z a)) (hn : ∀ a, z a ≠ 0)
    (F : Jets.Slot p K → Pairing P.R) (l h : List (Jets.Slot p K)) (n : ℕ) :
    ((gallery T I F l h n g).pull (literals T (Rows n))).defect (flagged T I s A z n g) =
    (gallery T I (fun i => F i * (B * Matrix.diagonal z)) l h n g).cap := by
  have he (a : Rows n) : monomial z a ≠ 0 := by
    suffices h : P.ev s (monomial z a) ≠ 0 from fun h' => h (by rw [h',map_zero])
    rw [monomial,map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ (P.teich_ne (ht 0) (hn 0) s))
      (pow_ne_zero _ (P.teich_ne (ht 1) (hn 1) s))
  rw [flagged, conditional T I (rho_inv n ha) (rho_inv n hb) hs s _ (monomial_teich P z ht) he
    (gallery_le T I F l h n g), ← gallery_pull T I F, rho_mul n B, rho_diag]
  rfl

#print axioms at_flag
end ErdosWoods.Comparison.Orders.Jet
