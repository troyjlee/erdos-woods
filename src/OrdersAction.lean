import OrdersTuple
import OAI.NumberTheory.Beal.JetBounds.Coefficients

/-!
# Row and matrix actions on simultaneous probes

A prism coefficient acts only by a representative at each precision.
The row and matrix laws below are consequently identities on measured
pullbacks, without assuming that a single representative map is a
ring homomorphism.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Transport
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open Filter
open scoped Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
variable {R r : Type} [CommRing R] [Fintype r]
variable (C : Coeff u R X)

def row (v : r → R) : ∀ i, (r → X i) →+ X i :=
  ∑ a, fun i => (C.act (v a) i).comp (coordinate X a i)

def act (M : Matrix r r R) (i) : (r → X i) →+ (r → X i) where
  toFun x a := row C (M a) i x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

omit [∀ i, Finite (X i)] in
theorem row_apply (v : r → R) (i : ι) (x : r → X i) :
    row C v i x = ∑ a, C.rep (v a) i * x a := by
  simp only [row, Finset.sum_apply, AddMonoidHom.finsetSum_apply]
  rfl

omit [∀ i, Finite (X i)] in
theorem act_apply (M : Matrix r r R) (i : ι) (x : r → X i) (a : r) :
    act C M i x a = ∑ b, C.rep (M a b) i * x b :=
  row_apply C (M a) i x

omit [∀ i, Finite (X i)] [Fintype r] in
theorem rep_sum (S : Finset r) (v : r → R) :
    ∀ᶠ i in u, C.rep (∑ a ∈ S, v a) i = ∑ a ∈ S, C.rep (v a) i := by
  classical
  induction S using Finset.induction with
  | empty => simpa using C.zero
  | insert a S ha ih =>
    filter_upwards [C.add (v a) (∑ b ∈ S, v b), ih] with i hi he
    rw [Finset.sum_insert ha, hi, he, Finset.sum_insert ha]

omit [∀ i, Finite (X i)] in
theorem compose (v : r → R) (M : Matrix r r R) :
    ∀ᶠ i in u, ∀ x, row C v i (act C M i x) = row C (v ᵥ* M) i x := by
  have h : ∀ᶠ i in u, ∀ b, C.rep ((v ᵥ* M) b) i =
      ∑ a, C.rep (v a) i * C.rep (M a b) i := by
    rw [eventually_all]
    intro b
    filter_upwards [rep_sum C Finset.univ (fun a => v a * M a b),
      eventually_all.mpr (fun a => C.mul (v a) (M a b))] with i hi hi'
    exact hi.trans (Finset.sum_congr rfl (fun a _ => hi' a))
  filter_upwards [h] with i hi x
  simp only [row_apply, act_apply, hi, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem row_comp (F : BProbe L I X) (v : r → R) (M : Matrix r r R) :
    (F.pull (row C v)).pull (act C M) = F.pull (row C (v ᵥ* M)) := by
  rw [pull_pull]
  exact pull_congr _ (compose C v M)

theorem act_mul (P : BProbe L I (fun i => r → X i)) (M N : Matrix r r R) :
    (P.pull (act C M)).pull (act C N) = P.pull (act C (M*N)) := by
  rw [pull_pull]
  apply pull_congr
  filter_upwards [eventually_all.mpr (fun a => compose C (M a) N)] with i hi x
  exact funext fun a => hi a x

theorem act_diag [DecidableEq r] (P : BProbe L I (fun i => r → X i)) (v : r → R) :
    P.pull (act C (Matrix.diagonal v)) = P.pull (diag (fun a => C.act (v a))) := by
  refine pull_congr P ?_
  filter_upwards [C.zero] with i hi x
  ext a
  rw [act_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Matrix.diagonal_apply_eq]
    rfl
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), hi, zero_mul]

theorem act_one [DecidableEq r] (P : BProbe L I (fun i => r → X i)) :
    P.pull (act C (1 : Matrix r r R)) = P := by
  refine (pull_congr P ?_).trans (pull_id P)
  filter_upwards [C.zero, C.one] with i hz ho x
  ext a
  rw [act_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Matrix.one_apply_eq, ho, one_mul]
    rfl
  · intro b _ hb
    rw [Matrix.one_apply_ne (Ne.symm hb), hz, zero_mul]

theorem row_le (F : BProbe L I X) (v : r → R) :
    F.pull (row C v) ≤ bundle (fun a => C.star (v a) F) := by
  refine le_trans (pull_sum_le _ _ _) ?_
  simp only [bundle, Coeff.star, pull_pull]
  exact le_rfl

theorem stable_row {F : BProbe L I X} (h : F.Stable) (v : r → R) :
    F.pull (row C v) ≤ bundle (fun _ => F) :=
  (row_le C F v).trans (bundle_mono fun _ => C.star_le h _)

theorem stable_matrix {F : BProbe L I X} (h : F.Stable) (M : Matrix r r R) :
    (bundle (fun _ : r => F)).pull (act C M) ≤ bundle (fun _ => F) := by
  rw [bundle, pull_finset_sup]
  refine Finset.sup_le fun a _ => ?_
  rw [pull_pull]
  exact stable_row C h (M a)

theorem kill_row (F : BProbe L I X) (v : r → R) (h : ∀ a, C.star (v a) F = ⊥) :
    F.pull (row C v) = ⊥ := by
  refine le_bot_iff.mp ((row_le C F v).trans ?_)
  exact bundle_le_iff.mpr fun a => by simp [h]

theorem congr_row (F : BProbe L I X) (v w : r → R)
    (h : ∀ a, C.star (v a - w a) F = ⊥) :
    F.pull (row C v) = F.pull (row C w) := by
  apply pull_eq_of_kill
  refine Eq.trans (pull_congr _ ?_) (kill_row C F (v-w) h)
  filter_upwards [eventually_all.mpr (fun a => C.add (v a - w a) (w a))] with i hi x
  simp only [Pi.sub_apply, AddMonoidHom.sub_apply, row_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := hi a
  rw [sub_add_cancel] at he
  rw [he, add_mul, add_sub_cancel_right]

theorem single_row [DecidableEq r] (F : BProbe L I X) (a : r) (z : R) :
    F.pull (row C (Pi.single a z)) = (C.star z F).pull (coordinate X a) := by
  rw [Coeff.star, pull_pull]
  apply pull_congr
  filter_upwards [C.zero] with i hi x
  rw [row_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Pi.single_eq_same]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, hi, zero_mul]

#print axioms act_mul
#print axioms congr_row
end ErdosWoods.Comparison.Orders.Transport
