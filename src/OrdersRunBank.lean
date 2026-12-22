import OrdersFiller
import OrdersFree

/-!
# Residue runs and their decomposition into period lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]


variable {D q n : ℕ} {B ε : ℝ}


structure Run (K : Type) [Field K] [NumberField K] (D : ℕ) where
  p : ℕ
  prime : p.Prime
  safe : p.Coprime D
  ι : Type
  [sites : Fintype ι]
  digits : Sites K p ι
  paid : ∑ i, digits.length i = finrank ℚ K * log p

attribute [instance] Run.sites

namespace Run

theorem allowed (R : Run K D) {m : ℕ} (h : m ∣ D^n) :
    Output.Permits (R.p:𝓞 K) m := by
  exact ⟨Nat.cast_ne_zero.mpr R.prime.ne_zero,Or.inr
    (R.safe.pow_right n |>.of_dvd_right h).cast⟩

theorem active (R : Run K D) : Nonempty R.ι := by
  by_contra! he
  have h := R.paid
  have ht := R.prime.one_lt
  have hz : 0 < (finrank ℚ K:ℝ)*log R.p :=
    mul_pos (by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K))
      (log_pos (by exact_mod_cast ht))
  exact hz.ne (by simpa using h)

def finish [IsGalois ℚ K] (v : FinPlace K) (hf : Free v)
    (hs : v.resPrime.val.Coprime D) : Run K D where
  p := v.resPrime.val
  prime := v.resPrime.property
  safe := hs
  ι := Gal(K/ℚ)
  digits := Sites.simultaneous v hf
  paid := hf.full

def plain (L : Low K p) (hp : p.Prime) (hs : p.Coprime D)
    (hu : ¬(p:ℤ) ∣ discr K) (a : Gal(K/ℚ)) : Run K D where
  p := p
  prime := hp
  safe := hs
  ι := L.ι
  digits := Sites.single L hp a
  paid := Sites.single_length L hp hu a

end Run

structure Runs (K : Type) [Field K] [NumberField K] (D : ℕ) where
  len : ℕ
  atIndex : Fin len → Run K D

namespace Runs

variable (R : Runs K D)

abbrev Index := (i : Fin R.len) × (R.atIndex i).ι
def length (x : R.Index) := (R.atIndex x.1).digits.length x.2
def label (x : R.Index) := (R.atIndex x.1).digits.label x.2
def multiplier := ∏ i, (R.atIndex i).p

theorem price :
    ∑ x, R.length x = finrank ℚ K * log R.multiplier := by
  rw [multiplier,Nat.cast_prod,log_prod (fun i _ => Nat.cast_ne_zero.mpr
    (R.atIndex i).prime.ne_zero),Finset.mul_sum,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (R.atIndex i).paid

theorem count :
    (Fintype.card R.Index:ℝ) * log 2 ≤ finrank ℚ K * log R.multiplier := by
  rw [←price,←Finset.card_univ,←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => (R.atIndex x.1).digits.lower x.2

theorem factor (hn : 1 < n) (hc : n.Coprime (D*(discr K).natAbs))
    (a : Gal(K/ℚ)) : ∃ R : Runs K D, R.multiplier = n ∧ ∀ x, R.label x = a := by
  let l := n.primeFactorsList
  let p := l.get
  have hm : ∏ i, p i = n := by
    rw [← List.prod_ofFn]
    simp [p,l,Nat.prod_primeFactorsList (by omega : n ≠ 0)]
  have hp (i) : (p i).Prime := Nat.prime_of_mem_primeFactorsList (l.get_mem i)
  have hp' (i) : (p i).Coprime D ∧ (p i).Coprime (discr K).natAbs := by
    rw [←Nat.coprime_mul_iff_right]
    exact hc.of_dvd_left (hm ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  have hu (i) : ¬ (p i:ℤ) ∣ discr K := by
    rw [Int.natCast_dvd]
    exact (hp i).coprime_iff_not_dvd.mp (hp' i).2
  let L (i) := Classical.choice (low_exists (K:=K) (hp i).one_lt)
  exact ⟨⟨_,fun i => Run.plain (L i) (hp i) (hp' i).1 (hu i) a⟩,hm,fun _ => rfl⟩

#print axioms factor
end Runs
end ErdosWoods.Comparison.Orders.Tree
