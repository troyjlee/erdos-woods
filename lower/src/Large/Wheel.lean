module

public import Large.WheelProduct
public import Grid.Comparison.ScreenWheel
import all Grid.Comparison.ScreenWheel

/-!
# Certification of both wheels

A composite through 524288 has a prime factor at most 724, because
725² exceeds the cutoff. The balanced product therefore retains
exactly the primes outside the tiny wheel, each once.
-/

@[expose] public section
namespace ErdosWoods.Comparison.ThreeRange

open WheelProduct

set_option maxRecDepth 20000 in
theorem tiny_wheel : Four.Screen.Wheel 724 tinyWheel := by
  rw [show tinyWheel = Four.Screen.build 724 by decide +kernel]
  exact Four.Screen.build_spec _

private theorem atom_value {n : ℕ} (hn : 0 < n) (hi : n ≤ 524288) :
    atom n = if 724 < n ∧ n.Prime then n else 1 := by
  by_cases one : n = 1
  · simp [atom,one]
  have good : Nat.gcd n tinyWheel = 1 ↔ 724 < n ∧ n.Prime := by
    constructor
    · intro h
      have hp := Nat.minFac_prime one
      have low : 724 < n.minFac := by
        refine lt_of_not_ge fun le => hp.not_dvd_one ?_
        have dvd := Nat.dvd_gcd (Nat.minFac_dvd n) ((tiny_wheel.mem _ hp).mpr le)
        rwa [h] at dvd
      refine ⟨low.trans_le (Nat.le_of_dvd hn (Nat.minFac_dvd n)), ?_⟩
      by_contra composite
      have bound := (Nat.pow_le_pow_left (show 725 ≤ n.minFac from low) 2).trans
        ((Nat.minFac_sq_le_self hn composite).trans hi)
      exact (by decide : ¬725^2 ≤ (524288 : ℕ)) bound
    · rintro ⟨lo,hp⟩
      exact hp.coprime_iff_not_dvd.mpr fun hd => lo.not_ge ((tiny_wheel.mem _ hp).mp hd)
  simp only [atom,Bool.cond_eq_ite,Nat.beq_eq,good]

/-- Primes over 724 in the half-open range (a,b]. -/
private structure Span (a b v : ℕ) : Prop where
  ordered : a ≤ b
  sq : Squarefree v
  mem : ∀ p : ℕ, p.Prime → (p ∣ v ↔ 724 < p ∧ a < p ∧ p ≤ b)

private theorem Span.join {a b c v w : ℕ} (l : Span a b v) (r : Span b c w) :
    Span a c (v*w) := by
  have co : Nat.Coprime v w := by
    apply Nat.coprime_of_dvd
    intro p hp hl hr
    exact ((r.mem _ hp).mp hr).2.1.not_ge ((l.mem _ hp).mp hl).2.2
  refine ⟨l.ordered.trans r.ordered,(Nat.squarefree_mul co).mpr ⟨l.sq,r.sq⟩,?_⟩
  intro p hp
  rw [hp.dvd_mul,l.mem p hp,r.mem p hp]
  have := l.ordered
  have := r.ordered
  omega

private theorem atom_span {i : ℕ} (he : 2 ∣ i) (hi : i+2 ≤ 524288) :
    Span i (i+2) (atom (i+1)) := by
  have only (p : ℕ) (hp : p.Prime) :
      (724 < p ∧ i < p ∧ p ≤ i+2) ↔ p = i+1 ∧ 724 < p := by
    have alt : 2 ∣ p → p = 2 := fun hd => ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    omega
  rw [atom_value (by omega) (by omega)]
  split
  · next h =>
      refine ⟨by omega,h.2.prime.squarefree,fun p hp => ?_⟩
      rw [only p hp,Nat.prime_dvd_prime_iff_eq hp h.2]
      have := h.1
      omega
  · next h =>
      refine ⟨by omega,squarefree_one,fun p hp => ?_⟩
      rw [only p hp]
      refine iff_of_false hp.not_dvd_one ?_
      rintro ⟨rfl,lt⟩
      exact h ⟨lt,hp⟩

private theorem tree_span (k i : ℕ) (he : 2 ∣ i) (hi : i+8*2^k ≤ 524288) :
    Span i (i+8*2^k) (tree i k) := by
  induction k generalizing i with
  | zero =>
    have a := atom_span (i := i) he (by omega)
    have b := atom_span (i := i+2) (by omega) (by omega)
    have c := atom_span (i := i+4) (by omega) (by omega)
    have d := atom_span (i := i+6) (by omega) (by omega)
    exact (a.join b).join (c.join d)
  | succ k ih =>
    let m := i + 8*2^k
    have eq : m + 8*2^k = i + 8*2^(k+1) := by
      dsimp [m]
      rw [Nat.pow_succ]
      omega
    rw [← eq] at hi ⊢
    rw [tree,Nat.shiftLeft_eq',Nat.shiftLeft_eq]
    exact (ih i he (by omega)).join (ih m (by dsimp [m]; omega) hi)

private theorem combine {m : ℕ} (part : Span 0 524288 m) :
    Four.Screen.Wheel 524288 (Nat.mul tinyWheel m) := by
  have co : Nat.Coprime tinyWheel m := by
    apply Nat.coprime_of_dvd
    intro p hp hl hr
    exact ((part.mem _ hp).mp hr).1.not_ge ((tiny_wheel.mem _ hp).mp hl)
  refine ⟨(Nat.squarefree_mul co).mpr ⟨tiny_wheel.sq,part.sq⟩,fun p hp => ?_⟩
  change p ∣ tinyWheel * m ↔ p ≤ 524288
  rw [hp.dvd_mul,tiny_wheel.mem p hp,part.mem p hp]
  omega

theorem big_wheel : Four.Screen.Wheel 524288 bigWheel :=
  Eq.mpr (congrArg (Four.Screen.Wheel 524288) WheelProduct.product)
    (combine (tree_span 16 0 (by decide) (by decide)))

#print axioms tiny_wheel
#print axioms big_wheel

end ErdosWoods.Comparison.ThreeRange
