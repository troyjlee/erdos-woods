import OrdersRegister

/-!
# A whole level completed at a split prime

All Galois labels contribute simultaneously. Their residue tests
determine the entire new digit vector. The real logarithmic width and
the rational multiplier are exact.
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

variable {v : FinPlace K} {D : ℕ} {s : Shape}
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

namespace Register

variable (hf : Free v) (hs : v.resPrime.val.Coprime D)

private theorem whole (x : Gal(K/ℚ) → Res v) (i : Gal(K/ℚ)) :
    (Sites.simultaneous v hf).coord i
      ((Sites.simultaneous v hf).group β Finset.univ x) = x i :=
  ((Sites.simultaneous v hf).groupRead β Finset.univ x i).trans (ite_eq_left (Finset.mem_univ _))

def finish (hf : Free v) (hs : v.resPrime.val.Coprime D) : Register v D where
  Digit := Gal(K/ℚ) → Res v
  labels := Finset.univ
  factor := v.resPrime.val
  simple := Or.inr rfl
  safe := hs
  write := (Sites.simultaneous v hf).group β Finset.univ
  usable := fun _ => True
  zero := trivial
  distinct := by
    intro x y he
    funext i
    have h := congrArg ((Sites.simultaneous v hf).coord i) he
    exact (whole β hf x i).symm.trans (h.trans (whole β hf y i))
  decode := by
    intro x y u w _ _ he
    funext i
    let S := Sites.simultaneous v hf
    have e := he i (Finset.mem_univ _)
    change S.coord i ((v.resPrime.val:𝓞 K)*x + S.group β Finset.univ u) =
      S.coord i ((v.resPrime.val:𝓞 K)*y + S.group β Finset.univ w) at e
    rw [S.bump,S.bump] at e
    exact (whole β hf u i).symm.trans (e.trans (whole β hf w i))

theorem drift_finish (z : 𝓞 K) (w : (finish β hf hs).Digit) :
    Drift β v.resPrime.val z ((finish β hf hs).store z w) := by
  have h := (Sites.simultaneous v hf).drift β v.resPrime.property
    Finset.univ_nonempty z w
  unfold Sites.stage at h
  rw [ite_eq_left Finset.univ_nonempty] at h
  exact h

theorem length_finish [IsGalois ℚ K] :
    (finish β hf hs).length = finrank ℚ K * log v.resPrime.val := by
  rw [length,← Nat.card_eq_fintype_card]
  change log (Nat.card (Gal(K/ℚ) → Res v)) = _
  rw [Nat.card_fun,IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card,Res.card,
    v.absNorm_eq,hf.short,pow_one,Nat.cast_pow,log_pow]

end Register
namespace Sites
variable (S : Sites K p ι) (hp : p.Coprime D) (i : ι)

def first (A : Finset ι) : Bool := decide (¬ A.Nonempty)

theorem usable_stage (A : Finset ι) (h : i ∉ A) (z : 𝓞 K)
    (x : ∀ i, Res (S.place i)) :
    (S.entry β hp i (first A)).usable (S.stage β A z x) := by
  change S.coord i ((stride p (first A):𝓞 K) * S.stage β A z x) = 0
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp only [first,Finset.not_nonempty_empty,not_false_eq_true,decide_true,stride,
      ite_true]
    simpa [coord] using S.bump i (S.stage β ∅ z x) 0
  simp only [first,ha,not_true_eq_false,decide_false,stride,Bool.false_eq_true,ite_false,
    Nat.cast_one,one_mul,stage,ite_true]
  rw [S.bump,S.groupRead,ite_eq_right h]

theorem entry_stage (A : Finset ι) (h : i ∉ A) (z : 𝓞 K)
    (x : ∀ i, Res (S.place i)) :
    (S.entry β hp i (first A)).store (S.stage β A z x) (x i) =
      S.stage β (insert i A) z x := by
  have hd : Disjoint A {i} := Finset.disjoint_singleton_right.mpr h
  have he := S.advance β hd (Finset.singleton_nonempty _) z x
  rw [Finset.union_singleton,group,Finset.sum_singleton,sub_eq_iff_eq_add'] at he
  have hs : (stride p (first A):𝓞 K) = scale p A K := by
    by_cases ha : A.Nonempty <;> simp [stride,first,ha,scale]
  exact (congrArg (fun r => r * S.stage β A z x + S.digit β i (x i)) hs).trans he.symm

#print axioms Register.finish
#print axioms Register.length_finish
#print axioms entry_stage
end Sites
end ErdosWoods.Comparison.Orders.Tree
