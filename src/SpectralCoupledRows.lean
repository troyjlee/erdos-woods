import SpectralApplyRows

/-!
# Availability of the shared rows at both endpoints and after decoupling
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open Matrix Finset NumberField
open scoped Classical
variable {R D Z : Type} [Fintype R] [CommRing D] [AddCommGroup Z] [Module D Z]
  {M T C : Matrix R R D} {x y : R → Z} {i : R} {U : Submodule D Z}

def coupled (T : Matrix R R D) (z y : R → Z) := applyRows T z + y

theorem recover_coupled (h : coupled T x y i ∈ U) (hy : y i ∈ U) :
    applyRows T x i ∈ U := by
  simpa only [coupled,Pi.add_apply,add_sub_cancel_right] using U.sub_mem h hy

theorem shared (h : ∀ k, T i k ≠ 0 → x k ∈ U) (hy : y i ∈ U) :
    coupled T x y i ∈ U :=
  U.add_mem (rows_mem h) hy

theorem remove_original (h : applyRows C (coupled T x y) i ∈ U) (hx : ∀ k, x k ∈ U) :
    applyRows C y i ∈ U := by
  rw [coupled,rows_plus,Pi.add_apply] at h
  simpa only [add_sub_cancel_left] using
    U.sub_mem h (rows_all (fun k => rows_all hx T k) C i)

theorem matched_jets {B L A : Matrix R R D} [DecidableEq R]
    (he : B.det • (C*(T*M)) = L*M + A)
    (hl : ∀ k, L i k ≠ 0 → applyRows M x k ∈ U)
    (ha : ∀ k, A i k ≠ 0 → x k ∈ U) (hy : ∀ k, y k ∈ U) :
    B.det • applyRows C (coupled T (applyRows M x) y) i ∈ U := by
  have eq : B.det • applyRows C (applyRows T (applyRows M x)) i =
      applyRows L (applyRows M x) i + applyRows A x i := by
    have hr := congrArg (fun W => applyRows W x i) he
    simpa only [rows_add,rows_mul,rows_smul,Pi.smul_apply,Pi.add_apply] using hr
  rw [coupled,rows_plus,Pi.add_apply,smul_add,eq]
  exact U.add_mem (U.add_mem (rows_mem hl) (rows_mem ha)) (U.smul_mem _ (rows_all hy _ _))

theorem matched_residue (hl : ∀ k, (C*T) i k ≠ 0 → x k ∈ U) (hy : ∀ k, y k ∈ U) :
    applyRows C (coupled T x y) i ∈ U := by
  rw [coupled,rows_plus,Pi.add_apply,←rows_mul]
  exact U.add_mem (rows_mem hl) (rows_all hy C i)

variable [LinearOrder R]

theorem backward_row (hc : C.IsUpperTriangular)
    (hx : ∀ k, i ≤ k → x k ∈ U) : applyRows C x i ∈ U :=
  rows_mem fun _ hk => hx _ (le_of_not_gt (fun h => hk (hc h)))

theorem expose_auxiliary (hc : C.IsUpperTriangular)
    (hr : applyRows C y i ∈ U) (hy : ∀ k, i < k → y k ∈ U) :
    C i i • y i ∈ U := by
  refine solve_row hr (fun k hn hk => hy k ?_)
  exact lt_of_le_of_ne (le_of_not_gt fun h => hk (hc h)) hn.symm

#print axioms matched_jets
#print axioms expose_auxiliary

end ErdosWoods.Comparison.Orders.Tree.Polar
