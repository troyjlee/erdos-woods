import SpectralUnits

/-!
# Exact integrated scalar costs of the sampled common trace

At each positive integer dilation q, the correlation of the
integer carry on the higher interval with its pullback by q is
a finite sum with floor division. Folding the periods gives the
actual cost, even when a sample is on a frequency boundary.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Finset Real
def pair (H N q : ℕ) :=
  rows (H*N) (fun n => carry H n * carry H (n/q) * thick n)

theorem pair_one (H N : ℕ) : pair H N 1 = squares H N := by
  simp [pair,squares,pow_two]

end ErdosWoods.Comparison.Orders.Trace
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open Haar
open scoped Classical
variable {s : Size} (A : Layout s) (t : A.Piece → ℕ)
  {p : Nat.Primes} {u : ℝ} {i : ℕ}

variable {H N : ℕ}

variable {A t}

theorem Carries.pair_total (h : A.Carries t H N) {q : ℕ} {b : ℝ} (hq : 0 < q)
    (hb : (q:ℝ) < b) (hM : A.domain.hi ≤ b) :
    Total q b (fun z => A.amplitude t z * A.amplitude t (z/q)) (Trace.pair H N q) := by
  refine Trace.unit_total hq hb (h.1 ▸ hM) (fun n => Trace.carry H n * Trace.carry H (n/q))
    (fun n hn => by rw [Nat.div_eq_of_lt hn, Trace.carry_zero,mul_zero]) _ ?_
  intro z hz
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hx := hq1.trans hz.1
  have hf : ⌊z⌋₊ ≤ H*N ↔ z < A.domain.hi := by
    rw [h.1,← Nat.floor_lt (zero_le_one.trans hx),Nat.lt_succ_iff]
  split
  next he =>
    have hz' : z ∈ A.domain := ⟨A.start.symm ▸ hx,hf.mp he⟩
    have hp := zero_lt_one.trans_le hq1
    have hdiv : z/q ∈ A.domain := by
      constructor
      · rw [A.start]
        exact (one_le_div hp).mpr hz.1
      exact lt_of_le_of_lt (div_le_self (zero_le_one.trans hx) hq1) hz'.2
    rw [h.2 _ hz',h.2 _ hdiv,Nat.floor_div_natCast]
  next he =>
    have hu := le_of_not_gt (he ∘ hf.mpr)
    rw [amplitude,A.step_zero _ hu,Nat.cast_zero,zero_mul]

theorem last_pos (A : Layout s) : 0 < A.last := by
  by_contra! hl
  have he := A.has_bound.choose_spec
  rw [show A.has_bound.choose = 0 from Nat.eq_zero_of_le_zero hl,pow_zero] at he
  exact A.domain.lt.not_ge (he.trans_eq A.start.symm)

theorem Carries.correlation_total (h : A.Carries t H N) (p : Nat.Primes) (e : ℕ) :
    Total 1 p.val (A.correlation t p e) (Trace.pair H N (p.val^e)) := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  have hb : (p.val:ℝ)^e < (p.val:ℝ)^(A.last+e) :=
    pow_lt_pow_right₀ hp (Nat.lt_add_of_pos_left A.last_pos)
  have hM := (A.last_le p).trans (pow_le_pow_right₀ hp.le (Nat.le_add_right A.last e))
  have Hf := h.pair_total (pow_pos p.prop.pos e) (by rw [Nat.cast_pow]; exact hb) hM
  rw [Nat.cast_pow] at Hf
  apply (Total.fold hp.le e A.last Hf).replace
  intro u
  refine sum_congr rfl fun i _ => ?_
  have hu : ((p.val:ℝ)^(i+e)*u)/(p.val:ℝ)^e = (p.val:ℝ)^i*u := by
    rw [pow_add,mul_right_comm,mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hp) e).ne']
  rw [hu]
  rfl

theorem Carries.correlation_estimate (h : A.Carries t H N) (p : Nat.Primes) (e : ℕ)
    {C : Finset ℝ} (Y : Division (base p) C) (sub : A.panelCuts p ⊆ C) :
    Y.estimate (A.correlation t p e) = Trace.pair H N (p.val^e) := by
  refine Y.estimate_exact (h.correlation_total p e) ?_
  intro B hB x hx y hy
  have eq := A.step_const (Y.clean B hB) sub hx hy (Y.under _ hB hx).1 (Y.under _ hB hy).1 t
  simp only [correlation,atLevel,amplitude,eq]

#print axioms Carries.correlation_estimate
end ErdosWoods.Comparison.Orders.Discount.Layout
