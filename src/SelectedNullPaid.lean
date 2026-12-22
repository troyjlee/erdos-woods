import SelectedNullScalars

/-!
# The χ₄ correction to a scalar prime-power contact

The dyadic same-shift loss is written against the finite contact rather
than folded into the quadratic norm. This convention leaves the absolute
different multiplying the unmodified square of each order profile.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Haar Discount Radicals OAI.NumberTheory.Beal Real
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {s : Size} {F : Layout s} {D H N : ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}

def normSq (D H N : ℕ) (f : Mode → ℕ → ℝ) :=
  squares D H N (f .principal) + squares D H N (f .twisted)

def offCost (D H N J p : ℕ) (f : Mode → ℕ → ℝ) :=
  log p * (∑ e ∈ range J, (D * pair (D*H*N) (f .principal) (f .principal) (p^(e+1)) +
    Mode.twisted.char (p^(e+1)) *
      (D * pair (D*H*N) (f .twisted) (f .twisted) (p^(e+1))))) -
    (if p = 2 then log 4 else 0) / 2 * squares D H N (f .twisted)

theorem offCost_sum {J : ℕ} {A : Finset ℕ} (hD : 0 < D) (hA : Trace.Covers A H N)
    (ht : 2 ∈ A) (hJ : H*N < 2^J) (f : Mode → ℕ → ℝ)
    (hf : ∀ k n, n < D → f k n = 0) :
    ∑ p ∈ A, offCost D H N J p f =
      D * (contact .principal (D*H*N) (f .principal) (f .principal) +
        contact .twisted (D*H*N) (f .twisted) (f .twisted) -
        log 4/2 * pair (D*H*N) (f .twisted) (f .twisted) 1) := by
  unfold offCost
  rw [sum_sub_distrib,← sum_mul,← sum_div,sum_ite_eq',ite_eq_left ht,
    ← local_sum hD hA hJ .principal _ (hf .principal),
    ← local_sum hD hA hJ .twisted _ (hf .twisted)]
  simp only [Mode.char,one_mul,squares,sum_add_distrib,← mul_sum]
  simp only [← mul_assoc]
  have he (p : ℕ) :
      (∑ e ∈ range J, Mode.twisted.char (p^(e+1)) *
        (D * pair (D*H*N) (f .twisted) (f .twisted) (p^(e+1)))) =
      D * ∑ e ∈ range J, Mode.twisted.char (p^(e+1)) *
        pair (D*H*N) (f .twisted) (f .twisted) (p^(e+1)) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [Mode.char,← mul_assoc] at he
  simp_rw [he]
  rw [mul_sub]
  congr 1
  · rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  ring

end ErdosWoods.Comparison.Orders.Null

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
variable [IsGalois ℚ E] (r : Radicals t E) (v : FinPlace E) (P : Prism v.resPrime E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)

variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

theorem strand_estimate {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
    (hh : Homogeneous P) (h : Null.Paired A w D H N f) (sub : A.panelCuts v.resPrime ⊆ C) :
    Y.estimate (fun u => interaction P (enumerate v A (r.strands A w) u)) =
      Fintype.card Gal(E/ℚ) * (different v.resPrime E / 2 * Null.normSq D H N f +
        Null.offCost D H N A.last v.resPrime.val f) := by
  have he := Y.estimate_congr _ _ (fun u hu =>
    r.strands_value v P A w hh (u:=u) hu.1)
  rw [he,Haar.Division.estimate_scale,Haar.Division.estimate_add,
    Haar.Division.estimate_add,Haar.Division.estimate_scale,
    Haar.Division.estimate_scale,Haar.Division.estimate_scale,Haar.Division.estimate_sum]
  have he' (e : ℕ) :
      Y.estimate (fun u => reading A w .principal v.resPrime (e+1) u +
        Mode.twisted.char (v.resPrime.val^(e+1)) * reading A w .twisted v.resPrime (e+1) u) =
      D * Null.pair (D*H*N) (f .principal) (f .principal) (v.resPrime.val^(e+1)) +
        Mode.twisted.char (v.resPrime.val^(e+1)) *
          (D * Null.pair (D*H*N) (f .twisted) (f .twisted) (v.resPrime.val^(e+1))) := by
    rw [Haar.Division.estimate_add,Haar.Division.estimate_scale]
    exact congrArg₂ (· + ·) (h.correlation_estimate .principal _ (e+1) Y sub)
      (congrArg (_ * ·) (h.correlation_estimate .twisted _ (e+1) Y sub))
  simp_rw [he']
  simp only [fun k e => h.correlation_estimate k v.resPrime e Y sub,pow_zero,
    Null.normSq,Null.offCost,Null.squares,quarterDiff]
  ring

#print axioms strand_estimate
end ErdosWoods.Comparison.Orders.Radicals
