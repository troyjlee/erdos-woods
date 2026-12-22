import OrdersTensorRows

/-! # An integral pivot witness in one factor lifts with unchanged denominator -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Finset
open NumberField Real
open scoped Classical

namespace Tensor
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {R Y : Λ → Type} [∀ l, Fintype (R l)] [∀ l, Fintype (Y l)]
variable {K : Type} [Field K] [NumberField K]
variable {M : ∀ l, Matrix (R l) (Y l) (𝓞 K)} {p : ∀ l, R l → Finset (R l)}
variable {w : ∀ l, Y l → ℝ} {D : ∀ l, R l → Emb K → ℝ}
variable {idx : ∀ l, R l → ℕ} {d : ∀ l, R l → ℝ}

def Witness {R Y : Type} [Fintype R] (q : Nat.Primes) (M : Matrix R Y (𝓞 K)) (p : R → Finset R)
    (source : Y → ℕ) (target : R → ℕ) :=
  ∀ i, 0 < target i → ∃ (c : R → 𝓞 K) (d : 𝓞 K),
    d ≠ 0 ∧ |(Algebra.norm ℤ d : ℝ)| < q.val ∧
    (∀ r, r ∉ p i → c r = 0) ∧
    ∀ y, source y < target i → d * M i y = ∑ r, c r * M r y

variable {l : Λ} {source : Y l → ℕ} {target : R l → ℕ} {q : Nat.Primes}

omit [NumberField K] [∀ l, Fintype (Y l)] in
theorem lift_pivot (hp : ∀ l i j, j ∈ p l i → idx l j < idx l i)
    (hw : Witness q (M l) (p l) source target) :
    Witness q (box M) (past p) (fun y => source (y l)) (fun i => target (i l)) := by
  intro i hi
  obtain ⟨c,d,hd,hq,hc,hy⟩ := hw _ hi
  let C (a : Λ) (r : R a) : 𝓞 K := if h : a = l then c (h ▸ r) else if i a = r then 1 else 0
  refine ⟨fun j => ∏ a, C a (j a),d,hd,hq,?_,?_⟩
  · intro j hj
    by_contra hn
    have hz a : C a (j a) ≠ 0 := fun h => hn (prod_eq_zero (mem_univ _) h)
    have hd : j l ∈ p l (i l) := by
      by_contra h
      exact hz l (by simp [C,hc _ h])
    refine hj (mem_filter.mpr ⟨mem_univ _,fun h => ?_,fun a => ?_⟩)
    · have he := hp l _ _ hd
      exact (ne_of_lt he) (congrArg (fun r => idx l (r l)) h)
    · by_cases h : a = l
      · exact Or.inr (h.symm ▸ hd)
      · exact Or.inl <| by
          by_contra he
          exact hz a (by simp [C,h,Ne.symm he])
  · intro y h
    let f (a : Λ) (r : R a) := C a r * M a r (y a)
    have he a : (∑ r, f a r) = (if a = l then d else 1) * M a (i a) (y a) := by
      by_cases ha : a = l
      · subst a
        simpa [f,C] using (hy _ h).symm
      · simp [f,C,ha,ite_mul]
    have hprod : ∏ a, (if a = l then d else 1) = d := by simp
    have ht := Fintype.prod_sum (κ:=R) f
    simp only [he,prod_mul_distrib,hprod] at ht
    exact ht.trans <| sum_congr rfl fun j _ => prod_mul_distrib

#print axioms lift_pivot
end Tensor
end ErdosWoods.Comparison.Orders.Tree.Sweep
