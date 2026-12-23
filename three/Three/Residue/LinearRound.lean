import Three.Residue.SignedRound
import Three.Residue.Potential

/-!
# Linear costs under a common grid shift

For a pair of centred filtrations the difference of scalar products
has no endpoint term. It is a signed cost on the chain of subspaces,
also after reduction modulo a fixed prime. Thus a single grid shift
can control a linear combination of these costs and the global degree.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 w560912
open MeasureTheory
open scoped NNReal BigOperators

section Linear
variable {L : Type} [w694147 L]

def linear (x y v : w560912 L) : ℝ := w530770 v x - w530770 v y

theorem linear_zero (x y : w560912 L) : linear x y (v777704 ⊥) = 0 := by
  rw [linear,w390320,w468558,w468558,sub_self]

theorem linear_top {x y : w560912 L} (hx : x.v463997 = 0) (hy : y.v463997 = 0) :
    linear x y (v777704 ⊤) = 0 := by
  rw [linear,w226703,w120078,w120078,hx,hy,sub_self]

theorem linear_shift {x y : w560912 L} (hx : x.v463997 = 0) (hy : y.v463997 = 0)
    (v : w560912 L) (c : ℝ) : linear x y (v.v933416 c) = linear x y v := by
  simp only [linear,w129695,hx,hy,mul_zero,add_zero]

theorem linear_integral {x y : w560912 L} (hx : x.v463997 = 0) (hy : y.v463997 = 0)
    (v : w560912 L) : (∫ a, linear x y (v777704 (v.step a))) = linear x y v := by
  have H := integral_sub (w527455 v x) (w527455 v y)
  rw [←w447700,←w447700] at H
  simpa only [linear,hx,hy,ite_self,sub_zero] using H

theorem score_local {x y v : w560912 L} {B : ℝ} (hB : 10 ≤ B) (hv : dist v x ≤ 2) :
    score B (dist v y + 1/B) ≤
    score B (dist x y) * (1 + 16/B^2) + weight B (dist x y) * (linear x y v - linear x y x) := by
  have h₁ : dist v y ≤ dist x y + 2 := by linarith only [dist_triangle v x y,hv]
  have h₂ : dist x y ≤ dist v y + 2 := by linarith only [dist_triangle x v y,dist_comm x v,hv]
  apply score_change hB dist_nonneg dist_nonneg h₁ h₂
  have h := pow_le_pow_left₀ dist_nonneg hv 2
  rw [v758105] at h
  rw [v758105,v758105,linear,linear,w206583]
  linarith

end Linear

section All
variable {A : v746865} (d : v622112 A) {ι : Type} (P : ι → Nat.Primes)
  (x y : ∀ i, (A.res (P i)).M.F) (T : Finset ι) (β : ℝ) (w : ι → ℝ)

def bill (v : A.M.F) := β * d.D v +
  ∑ i ∈ T, w i * linear (x i) (y i) (A.w420401 (P i) v)

def term (S : A.M.Sub Unit) := -β * d.deg S +
  ∑ i ∈ T, w i * linear (x i) (y i) (v777704 (A.red (P i) S))

theorem term_zero : term d P x y T β w ⊥ = 0 := by
  simp only [term,d.w978364,mul_zero,zero_add]
  exact Finset.sum_eq_zero fun i _ => by
    rw [w560912.w309117 _ (A.w884336 (P i)),linear_zero,mul_zero]

variable (hx : ∀ i, (x i).v463997 = 0) (hy : ∀ i, (y i).v463997 = 0)
include hx hy

theorem term_top : term d P x y T β w ⊤ = 0 := by
  simp only [term,d.w379882,mul_zero,zero_add]
  exact Finset.sum_eq_zero fun i _ => by
    rw [A.w058615,linear_top (hx i) (hy i),mul_zero]

theorem bill_shift (v : A.M.F) (c : ℝ) :
    bill d P x y T β w (v.v933416 c) = bill d P x y T β w v := by
  have hc : d.D (v.v933416 c) = d.D v := by simpa using d.w179796 1 c v
  simp only [bill,hc,v746865.w997375]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [linear_shift (hx i) (hy i)]

theorem bill_integral {v : A.M.F} (hv : A.w152852 v) :
    (∫ a, term d P x y T β w (v.step a)) = bill d P x y T β w v := by
  have h : ∀ i, Integrable fun a =>
      w i * linear (x i) (y i) (v777704 (A.red (P i) (v.step a))) := by
    intro i
    have h₁ := (w527455 (A.w420401 (P i) v) (x i)).sub (w527455 (A.w420401 (P i) v) (y i))
    simpa only [linear,Pi.sub_apply,hx i,hy i,ite_self,sub_zero,v746865.w345391] using h₁.const_mul (w i)
  rw [bill]
  unfold term
  rw [integral_add ((d.w788067 hv).const_mul (-β)) (integrable_finsetSum _ fun i _ => h i),
    integral_const_mul,integral_finsetSum _ fun i _ => h i,v622112.D,neg_mul,mul_neg]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_const_mul]
    exact congrArg (w i * ·) (linear_integral (hx i) (hy i) (A.w420401 (P i) v))

theorem bill_round {u : A.M.F} {R B : ℝ} (hu : IsRat d u R B) :
    ∃ v, A.w152852 v ∧ w322661 v 1 (R+2) ∧ dist v u ≤ 2 ∧ |v.v463997| ≤ 2 ∧
      bill d P x y T β w v ≤ bill d P x y T β w u := by
  obtain ⟨θ,hθ,h⟩ := signed_round hu.fin.1 (term d P x y T β w) (term_zero d P x y T β w)
    (term_top d P x y T β w hx hy)
  have rng : u.v804745 R := ⟨fun _ ha => top_le_iff.1
    (hu.range.1.ge.trans (u.anti ha)),hu.range.2⟩
  have vl : dist ((u.v189190 1 θ one_pos).v933416 (-θ)) u ≤ 2 := by
    have shift := w560912.w287306 (w280452 A) (u.v189190 1 θ one_pos) (-θ)
    have round := w560912.w756577 (θ := θ) one_pos u
    rw [w280452 A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith only [dist_triangle ((u.v189190 1 θ one_pos).v933416 (-θ)) (u.v189190 1 θ one_pos) u,
      round,shift,hθ.2]
  have H := w558228 one_pos rng hθ
  rw [mul_one] at H
  refine ⟨_,(hu.fin.v189190 _ _).v933416 _,⟨H.1,H.2⟩,vl,
    (w473092 (w280452 A) _ hu.mean).2.trans vl,?_⟩
  rw [bill_shift d P x y T β w hx hy]
  rwa [bill_integral d P x y T β w hx hy (hu.fin.v189190 _ _),
    bill_integral d P x y T β w hx hy hu.fin] at h

end All
end ErdosWoods.Three.Residue
