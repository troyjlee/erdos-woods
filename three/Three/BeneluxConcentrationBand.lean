import Three.BeneluxConcentrationCount
import Three.BeneluxConcentrationSpacing

/-! # Simultaneous counting in three multiplier ranges -/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three.Benelux.Concentration
open Finset

variable {n m r : ℕ} {S : Finset (ℕ × ℕ)}

/-- The center interval has length 2^(n+1). The width of each
subinterval trades against the number of possible gaps. -/
def band (n m r : ℕ) : ℕ × ℕ → Prop :=
  box (2^(34+r)) (2^(n+r-(m+85)))

theorem count_band (rm : r≤m) (lim : ∀ a ∈ S, a.1+1<2^(n+1))
    (facts : ∀ a ∈ S, band n m r a) : S.card ≤ 2^(m+121) := by
  let j := n+r-(m+85)
  let M := 2^j
  let K := 2^(n+1-j)
  have mp : 0<M := by unfold M;positivity
  have step : K*M=2^(n+1) := by
    unfold K M
    rw [←pow_add,Nat.sub_add_cancel (by unfold j;omega)]
  have low : ∀ a ∈ S, a.1+1<K*M := by rw [step];exact lim
  have size : 2^(34+r)*K*2 ≤ 2^(m+121) := by
    unfold K
    rw [←pow_add,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold j;omega)
  apply le_trans _ size
  apply count mp low facts
  intro a b c p s V U W A B C ea eb ec i k
  by_cases big : 1<M
  · have eq := excess_bucket A.prime A.low.le (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) A.value B.value C.value A.div B.div C.div
      A.gap B.gap C.gap big ea eb ec i k
    exact eq.imp (A.equal B) (Or.imp (A.equal C) (B.equal C))
  · left
    apply A.equal B
    rwa [show M=1 by omega,Nat.div_one,Nat.div_one] at i

theorem count_three {r₀ r₁ r₂ : ℕ} (a : r₀≤m) (b : r₁≤m) (c : r₂≤m)
    (lim : ∀ i ∈ S, i.1+1<2^(n+1))
    (all : ∀ i ∈ S, band n m r₀ i ∨ band n m r₁ i ∨ band n m r₂ i) :
    S.card ≤ 2^(m+123) := by
  classical
  let T (r : ℕ) := S.filter (band n m r)
  have t (r : ℕ) (rm : r≤m) : (T r).card≤2^(m+121) :=
    count_band rm (fun i h => lim i (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have sub : S ⊆ T r₀ ∪ (T r₁ ∪ T r₂) := by
    intro i hi
    simp only [T,mem_union,mem_filter,hi,true_and]
    exact all i hi
  have u := (card_le_card sub).trans (card_union_le _ _)
  have v := card_union_le (T r₁) (T r₂)
  rw [show m+123=m+121+2 by omega,pow_add]
  have w := t r₀ a
  have x := t r₁ b
  have y := t r₂ c
  omega

#print axioms count_three
end ErdosWoods.Three.Benelux.Concentration
