import OrdersFiltration
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Independent denominators for packet rows and changes of basis

If m clears the packet rows and d clears their transition matrices,
then m*d clears the active lifted rows, and the change determinant in
rank r picks up exactly a factor d^r.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical
variable {R : Type*} [CommRing R] {β γ : Type} [Fintype γ] [LinearOrder β]
variable {N : β → ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K] {r α σ : Type}
variable {X : γ → r → K} {Y : γ → r → 𝓞 K}
variable {m d : 𝓞 K} {j : ℕ} {q : γ → ℕ} {o : σ → ℕ}
variable {U : σ → r → K} {V : σ → r → 𝓞 K}


def Clears (m : 𝓞 K) (X : α → r → K) (Y : α → r → 𝓞 K) : Prop :=
  ∀ i a, algebraMap (𝓞 K) K (Y i a) = algebraMap (𝓞 K) K m * X i a

theorem common_scalar [Finite α] (f : α → K) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ a, ∃ z : 𝓞 K,
      algebraMap (𝓞 K) K z = algebraMap (𝓞 K) K d * f a := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) f
  exact ⟨d,nonZeroDivisors.coe_ne_zero _,hd⟩

omit [Fintype γ] in
theorem clears_exist [Finite γ] [Finite r] (X : γ → r → K) :
    ∃ (m : 𝓞 K) (Y : γ → r → 𝓞 K), m ≠ 0 ∧ Clears m X Y := by
  obtain ⟨m,h,hm⟩ := common_scalar (fun a : γ × r => X a.1 a.2)
  choose v hv using hm
  exact ⟨m,fun i a => v (i,a),h,fun i a => hv (i,a)⟩

omit [NumberField K] in
theorem det_clear [Fintype α] [DecidableEq α]
    {C : Matrix α α K} {D : Matrix α α (𝓞 K)}
    (hD : Clears d C D) :
    algebraMap (𝓞 K) K D.det =
      algebraMap (𝓞 K) K d ^ Fintype.card α * C.det := by
  have he : (algebraMap (𝓞 K) K).mapMatrix D = algebraMap (𝓞 K) K d • C := by
    ext i a
    exact hD i a
  rw [RingHom.map_det,he,Matrix.det_smul]

namespace Change

def clear (C : Change X q o U j) (hd : d ≠ 0) (hy : Clears m X Y)
    (hv : Clears (m*d) U V)
    (D : Matrix (Active q j) (Active q j) (𝓞 K))
    (hD : Clears d C.C D) : Change Y q o V j where
  e := C.e
  C := D
  ne := by
    have hn : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hd
    apply (map_ne_zero_iff _ RingOfIntegers.coe_injective).mp
    rw [det_clear hD]
    exact mul_ne_zero (pow_ne_zero _ hn) C.ne
  row := by
    intro i a
    apply RingOfIntegers.coe_injective
    rw [hv,map_mul,C.row,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul,hD,hy]
    ring

omit [NumberField K] in
theorem clear_det (C : Change X q o U j) (hd : d ≠ 0) (hy : Clears m X Y)
    (hv : Clears (m*d) U V)
    (D : Matrix (Active q j) (Active q j) (𝓞 K))
    (hD : Clears d C.C D) :
    algebraMap (𝓞 K) K (C.clear hd hy hv D hD).C.det =
      algebraMap (𝓞 K) K d ^ Fintype.card (Active q j) * C.C.det := det_clear hD

end Change
#print axioms Change.clear
end ErdosWoods.Comparison.Orders.Filtration
