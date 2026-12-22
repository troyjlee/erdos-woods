module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
import all OAI.NumberTheory.Beal.NeutralSubstitution.Periods

/-!
# One auxiliary prime for several covers

Index the primes in the approximate CRT by tuples of syndetic offsets.
If none works, each prime supplies a failed label and a missing phase.
After simultaneous approximation, the tuple of successful offsets
identifies a prime contradicting that failure.

Rescaling the logarithmic variable by e allows all translates to use
powers of p^e. This retains individual Galois labels when Frobenius
has exponent dividing e.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Filter Real

variable {J : Type} [Fintype J] {N : J → ℕ}

/-- A large prime with all requested predicates dense in phase. -/
private theorem simultaneous (hpnt : PrimeEstimate.Result) (R : ℝ)
    (f : ∀ j, Fin (N j) → ℝ) (A : J → ℝ → Prop)
    (h : ∀ j, ∀ᶠ t in atTop, ∃ i, A j (t + f j i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ (j : J) (B y : ℝ), ∃ t ≥ B, A j t ∧ Close ε (log p.val) t y := by
  classical
  let Choices := ∀ j, Fin (N j)
  let code := Fintype.equivFin Choices
  obtain ⟨P,hP,T,_,approx⟩ := approx_crt hpnt R (Fintype.card Choices) he
  by_contra! bad
  choose j B y fail using fun i => bad (P i) (hP i)
  let a := fun i => f (j i) (code.symm i (j i))
  have large : ∀ᶠ t in atTop, ∀ i, B i ≤ t + a i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (B i - a i)] with t ht using sub_le_iff_le_add.mp ht
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((eventually_all.mpr h).and large)
  obtain ⟨x,hx,hit⟩ := approx (fun i => y i - a i - t)
  obtain ⟨good,above⟩ := ht (t + x) (le_add_of_nonneg_right hx.1)
  choose v hv using good
  let i := code v
  have ok : A (j i) (t + x + a i) := by
    simpa only [a,i,Equiv.symm_apply_apply] using hv (j i)
  apply fail i _ (above i) ok
  obtain ⟨n,hn⟩ := hit i
  exact ⟨n,by rw [show t+x+a i-y i = x-(y i-a i-t) by ring]; exact hn⟩

private theorem simultaneous_power (hpnt : PrimeEstimate.Result) (R : ℝ)
    {e : ℕ} (he : 0 < e) (f : ∀ j, Fin (N j) → ℝ) (A : J → ℝ → Prop)
    (h : ∀ j, ∀ᶠ t in atTop, ∃ i, A j (t + f j i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ (j : J) (B y : ℝ), ∃ t ≥ B, A j t ∧ Close ε (log ((p.val:ℝ)^e)) t y := by
  have ep : 0 < (e:ℝ) := by exact_mod_cast he
  have hh (j : J) : ∀ᶠ t in atTop, ∃ i, A j (e * (t + f j i / e)) := by
    obtain ⟨u,hu⟩ := eventually_atTop.mp (h j)
    filter_upwards [eventually_ge_atTop (u/e)] with t ht
    obtain ⟨i,hi⟩ := hu (e*t) ((div_le_iff₀' ep).mp ht)
    exact ⟨i,by rw [mul_add,mul_div_cancel₀ _ ep.ne']; exact hi⟩
  obtain ⟨p,hp,hit⟩ := simultaneous hpnt R (fun j i => f j i / e)
    (fun j x => A j (e*x)) hh (div_pos hε ep)
  refine ⟨p,hp,fun j B y => ?_⟩
  obtain ⟨t,ht,ha,n,hn⟩ := hit j (B/e) (y/e)
  refine ⟨e*t,(div_le_iff₀' ep).mp ht,ha,n,?_⟩
  rw [Real.log_pow,show e*t-y-n*((e:ℝ)*log p.val) =
    e*(t-y/e-n*log p.val) by field_simp,abs_mul,abs_of_pos ep]
  exact (le_div_iff₀' ep).mp hn

/-- Uniformly logarithmic number of bands for each of a finite family
of labels, with one prime and one cardinality for all labels. -/
public theorem joint_covering (hpnt : PrimeEstimate.Result) {e : ℕ} (he : 0 < e)
    (f : ∀ j, Fin (N j) → ℝ) {g : ℝ} (hg : 0 < g) (A : J → ℝ → Prop)
    (h : ∀ j, ∀ᶠ t in atTop, ∃ i, A j (t + f j i)) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
      ∀ B : ℝ, ∃ t : J → Fin m → ℝ, (∀ j i, B ≤ t j i ∧ A j (t j i)) ∧
        ∀ (j : J) (u : ℝ), 0 < u → ∃ (i : Fin m) (k : ℤ),
          ((p.val:ℝ)^e)^k*u ∈ logBand hg (t j i) := by
  let d := g/8
  have hd : 0 < d := by unfold d; positivity
  refine ⟨e/d+1,by positivity,fun R => ?_⟩
  obtain ⟨p,hp,hit⟩ := simultaneous_power hpnt (max R 1) he f A h hd
  let L := log ((p.val:ℝ)^e)
  have hL : 0 < L := by
    rw [show L = e * log p.val from Real.log_pow ..]
    exact mul_pos (Nat.cast_pos.mpr he) (prime_log_pos _)
  let m := ⌊L/d⌋₊ + 1
  refine ⟨p,(le_max_left ..).trans hp,m,?_,fun B => ?_⟩
  · have h1 := add_le_add (Nat.floor_le (div_pos hL hd).le) ((le_max_right ..).trans hp)
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    simpa only [m,Nat.cast_add,Nat.cast_one,L,Real.log_pow] using h1
  choose t ht ha close using fun (j : J) (i : Fin m) => hit j B (i.val * d - g/2)
  refine ⟨t,fun j i => ⟨ht j i,ha j i⟩,fun j u hu => ?_⟩
  obtain ⟨k,hk⟩ := (existsUnique_add_zsmul_mem_Ico hL (log u) 0).exists
  rw [zsmul_eq_mul,zero_add] at hk
  obtain ⟨n,hn,hmesh⟩ := mesh hk.1 hd
  have hn' := Nat.le_floor (hn.trans (div_le_div_of_nonneg_right hk.2.le hd.le))
  let i : Fin m := ⟨n,Nat.lt_succ_iff.mpr hn'⟩
  obtain ⟨a,ha⟩ := close j i
  refine ⟨i,k+a,?_⟩
  have hv := zpow_pos (pow_pos (prime_pos p) e) (k+a)
  have hw := mul_pos hv hu
  rw [Band.mem_iff,logBand_lo,logBand_hi,← exp_add,← le_log_iff_exp_le hw,
    ← log_lt_iff_lt_exp hw,log_mul hv.ne' hu.ne',log_zpow,Int.cast_add]
  rw [abs_le,show i.val = n from rfl] at ha
  rw [abs_le] at hmesh
  dsimp only [L,d] at ha hmesh
  constructor <;> linarith

end ErdosWoods.Comparison.Orders.Discount
