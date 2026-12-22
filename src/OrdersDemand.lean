import OrdersLocalPower
import OrdersScalars

/-!
# Matching short rows to local demands

The basis is ordered by the number of first factors, from 0 to n.
The allowed log size at a marked place is linear in the endpoint;
binomial coefficients in a symmetric power do not enlarge finite
absolute values.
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
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
namespace Program
variable {U : Program K ι} {n : ℕ} {b : ι → ℕ} {σ : Gal(K/ℚ)}
variable {F : FinPlace K → Flag K (Rows n)} {P₀ : Set (Pole K (Rows n))}
variable {M : Pairing K} {x : K} {d : ℝ}

def embed (σ : Gal(K/ℚ)) : 𝓞 K →+* K :=
  σ.toRingEquiv.toRingHom.comp (algebraMap (𝓞 K) K)

def Allowed (U : Program K ι) (b : ι → ℕ) (n : ℕ)
    (P₀ : Set (Pole K (Rows n))) (σ : Gal(K/ℚ)) (v : FinPlace K) : Prop :=
  ∀ D : Band, ∀ j, v.resPrime ∈ U.ledger.primes D j → ∀ k : Rows n,
    ∃ z ∈ P₀, z.Resonates v σ D ∧ z.order = b j + k.val * U.q j ∧
      ∀ l, σ (z.row l) = rho n (U.G j v) k l

structure Compatible (U : Program K ι) (b : ι → ℕ) (n : ℕ)
    (F : FinPlace K → Flag K (Rows n)) (P₀ : Set (Pole K (Rows n))) (σ : Gal(K/ℚ)) : Prop where
  basis : ∀ v ∈ U.S, (F v).basis.map (embed σ) = rho n (U.U v).basis
  shifts : ∀ v ∈ U.S, ∀ k : Rows n,
    (F v).weight k = (2*(k.val:ℝ)-n) * (U.U v).shift
  allowed : ∀ᶠ v in cofinite, U.Allowed b n P₀ σ v

omit [Fintype ι] in
theorem Compatible.flagged (h : U.Compatible b n F P₀ σ)
    (hv : v ∈ U.S) (hm : ∀ i, ((U.U v).room D).Contains v (M i))
    (hz : v.abv x ≤ 1) (i : Rows n) {f : Form K (Rows n)}
    (hf : f.value = (x • rho n M) i) : Admissible v σ (F v) D f := by
  have hz' : v.abv x ≤ exp 0 := by rwa [exp_zero]
  obtain ⟨A,eq,ha⟩ := Power.monomial (M:=M) (B:=(U.U v).basis)
    (s:=((U.U v).room D).w) hm hz' n
  refine ⟨A i,fun k => ?_,fun k hne => ?_⟩
  · rw [hf,eq,←h.basis v hv,Matrix.mul_apply]
    rfl
  rw [h.shifts v hv k,log_le_iff_le_exp (v.abv.pos hne)]
  refine (ha i k).trans (exp_le_exp.mpr ?_)
  simp only [Anchor.room,Matrix.cons_val_zero,Matrix.cons_val_one,zero_add,
    Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
  have h₀ : 0 ≤ D.hi-D.lo := sub_nonneg.mpr D.lt.le
  have h₁ : 0 ≤ (n:ℝ)-k.val := sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
  have hw := (U.U v).pos
  refine le_min ?_ ?_
  · linarith only [mul_nonneg (mul_nonneg h₁ h₀) hw]
  · linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.val) h₀) hw]

omit [Fintype ι] in
theorem Allowed.charge (h : U.Allowed b n P₀ σ v)
    (j : ι) (hv : v.resPrime ∈ U.ledger.primes D j)
    (hm : ∀ i, (venue (U.G j v) (U.q j) v).Contains v (M i))
    (hz : v.abv x ≤ exp ((b j:ℝ) * log v.resPrime.val))
    (i : Rows n) {f : Form K (Rows n)} (hf : f.value = (x • rho n M) i) :
    Expansion P₀ v σ D f := by
  let B := venue (U.G j v) (U.q j) v
  obtain ⟨A,eq,ha⟩ := Power.monomial (M:=M) (B:=U.G j v) (s:=B.w) hm hz n
  choose z mem resonated order row using h D j hv
  refine .sum z mem resonated (A i) 0 (fun k => by simp) (fun k hn => ?_) (fun k => ?_)
  · rw [Pole.amount,order,log_le_iff_le_exp (v.abv.pos hn)]
    exact (ha i k).trans (le_of_eq (by simp [B,venue]; ring_nf))
  · simp only [Pi.zero_apply,zero_add,hf,eq,Matrix.mul_apply,row]

omit [Fintype ι] in
theorem clear {M : Pairing K} (hm : ∀ i j, v.abv (M i j) ≤ 1)
    (hz : v.abv x ≤ 1) (i : Rows n) {f : Form K (Rows n)} (hf : f.value = (x • rho n M) i) :
    Expansion P₀ v σ D f := by
  refine .integral fun k => ?_
  have h (i j) : v.abv (M i j) ≤ exp 0 := by rw [exp_zero]; exact hm i j
  rw [hf,Matrix.smul_apply,smul_eq_mul,map_mul]
  have he := Power.finite (M:=M) v (fun i => h i 0) (fun i => h i 1) i k
  simp only [mul_zero,add_zero,exp_zero] at he
  exact (mul_le_of_le_one_right (v.abv.nonneg _) he).trans hz

end Program
#print axioms Program.Compatible.flagged
#print axioms Program.Allowed.charge
end ErdosWoods.Comparison.Orders.Discount
