import SelectedReadTotal
import SelectedPrice
import SelectedDifferent

/-!
# Common factors on the active columns

A first-order common factor is paid once for every occurrence. The
middle interval thus gets two copies of the same main-slot charge.
This gives precisely the masses used in the mark-height comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open ErdosWoods.Comparison.Four.Spectral Finset
open scoped Classical

variable {s : Size} {p : Nat.Primes} {b : Bool} {i : ℕ} {u v z : ℝ} {x : Slot}

def commonAt (s : Size) (p : Nat.Primes) (b : Bool) (i : ℕ) (u : ℝ) (C : Slot → ℝ) :=
  (multiplicity s p b i u:ℝ) * (active s p b i u).elim 0 C

theorem commonAt_eq (s : Size) (p : Nat.Primes) (b : Bool) (i : ℕ) (u : ℝ) (C : Slot → ℝ) :
    commonAt s p b i u C = readAt s p b i u (fun x _ => C x)
      (fun _ => 2 * C Size.mainSlot) := by
  have h := multiplicity_le_two s p b i u
  rcases show multiplicity s p b i u = 0 ∨ multiplicity s p b i u = 1 ∨
    multiplicity s p b i u = 2 by omega with hz|hz|hz
  · rw [commonAt,hz, Nat.cast_zero,zero_mul,readAt_zero _ _ hz]
  · rw [commonAt,hz,Nat.cast_one,one_mul,readAt_active,hz]
    cases active s p b i u <;> simp
  · rw [commonAt,hz,Nat.cast_ofNat,(multiplicity_two_iff.mp hz).1,readAt_two _ _ hz]
    rfl

theorem commonAt_total (s : Size) (p : Nat.Primes) (C : Slot → ℝ) :
    Total 1 p.val (fun u => ∑ i ∈ range 10, ∑ b : Bool, commonAt s p b i u C / (p.val:ℝ)^i)
      (∑ b, ∑ x ∈ Selected.slots s b, (x.mass s:ℝ) * C x) := by
  let F := fun x : Slot => fun _ : ℝ => C x
  let G := fun _ : ℝ => 2 * C Size.mainSlot
  have hf : s.Integrable F G := .of_continuous (fun _ _ => continuous_const) continuous_const
  have he : s.layers F G = s.integrate F := by
    rw [Size.layers_eq hf.first s,Size.integrate_eq,Size.ordinaryIntegral]
    change _ + s.inner (fun _ => 2 * C Size.mainSlot) =
      _ + s.inner (fun _ => C Size.mainSlot)
    simp only [F,s.inner_const]
    ring
  have ht := readAt_total s p F G hf
  rw [he,show s.integrate F = _ from Selected.integral_constant s C] at ht
  refine ht.replace fun u => ?_
  simp only [commonAt_eq,F,G]

section Packets
open NumberField OAI.NumberTheory.Beal.Jets
variable {K : Type} [Field K] (s : Size) (p : Nat.Primes)
  (j : Bool ≃ (K →+* ℂ_[p]))

/-- Sum a separate cost per occurrence, in any order. -/
theorem request_sum {L : List (OAI.NumberTheory.Beal.Jets.Slot p K)}
    (hL : L.Perm (packet s p j u)) (hu : 1 ≤ u)
    (f : OAI.NumberTheory.Beal.Jets.Slot p K → ℝ) :
    (L.map f).sum = ∑ i ∈ range 10, ∑ b : Bool,
      (multiplicity s p b i u:ℝ) * f (i,j b) := by
  rw [(hL.map _).sum_eq,sum_list_map_count,sum_comm]
  refine Eq.trans ?_ (packet_sum s j hu (fun a n => (n:ℝ) * f a) (by simp))
  refine sum_congr rfl fun a _ => ?_
  rw [nsmul_eq_mul]
  apply congrArg (fun n : ℕ => (n:ℝ) * f a)
  exact List.countP_congr (fun _ _ => by simp only [beq_iff_eq])

theorem request_common_total (C : Four.Spectral.Slot → ℝ)
    (L : ℝ → List (OAI.NumberTheory.Beal.Jets.Slot p K))
    (hL : ∀ u, (L u).Perm (packet s p j u)) :
    Total 1 p.val (fun u => ((L u).map fun a =>
      (active s p (j.symm a.2) a.1 u).elim 0 C / (p.val:ℝ)^a.1).sum)
      (∑ b, ∑ x ∈ Selected.slots s b, (x.mass s:ℝ) * C x) := by
  refine (commonAt_total s p C).onBand (by exact_mod_cast p.prop.one_le) fun u hu => ?_
  rw [request_sum s p j (hL u) hu.1]
  simp only [Equiv.symm_apply_apply,commonAt,mul_div_assoc]

end Packets
end ErdosWoods.Comparison.Orders.Haar
