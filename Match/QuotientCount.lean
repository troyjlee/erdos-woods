import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Counting factorizations with square factors -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.QuotientCode
open Finset

private theorem harmonic (H B : ℕ) :
    (∑ i ∈ range (2^B-1), H/(i+1)) ≤ H*B := by
  induction B with
  | zero => simp
  | succ B ih =>
    have bp : 0<2^B := by positivity
    have cap := sum_le_card_nsmul (range (2^B))
      (fun i => H/(2^B-1+i+1)) (H/2^B)
      (fun i _ => Nat.div_le_div_left (by omega) bp)
    rw [card_range,smul_eq_mul,Nat.mul_comm] at cap
    rw [show 2^(B+1)-1=2^B-1+2^B by rw [pow_succ];omega,
      sum_range_add,Nat.mul_succ]
    exact Nat.add_le_add ih (cap.trans (Nat.div_mul_le_self _ _))

private theorem squares (H n : ℕ) :
    (∑ i ∈ range n, H/(i+1)^2) ≤ 2*H := by
  suffices ∀ k : ℕ, (∑ i ∈ range (k+1), H/(i+1)^2) + H/(k+1) ≤ 2*H by
    cases n with
    | zero => simp
    | succ k => exact (Nat.le_add_right _ _).trans (this k)
  intro k
  induction k with
  | zero => simp [two_mul]
  | succ k ih =>
    rw [sum_range_succ,add_assoc]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    rw [Nat.le_div_iff_mul_le (by omega : 0<k+1),Nat.add_mul]
    have a : H/(k+1+1)^2*(k+1+1) ≤ H/(k+1+1) := by
      rw [sq,←Nat.div_div_eq_div_mul]
      exact Nat.div_mul_le_self _ _
    have b := Nat.div_mul_le_self H (k+1+1)
    rw [Nat.mul_succ] at a b
    exact le_trans (Nat.add_le_add_right (le_trans (Nat.le_add_right _ _) a) _) (by rwa [add_comm])

variable {α : Type} {H B R r : ℕ}

/-- An integer z, one linear factor b and r squared factors have
product at most H. There are R choices of the extra parameter a. -/
theorem count (S : Finset α) (a z b : α → ℕ) (d : α → ℕ → ℕ)
    (hb : H<2^B) (roots : ∀ t∈S, a t<R)
    (size : ∀ t∈S, 0<z t*b t*(∏ i ∈ range r, d t i^2) ∧
      z t*b t*(∏ i ∈ range r, d t i^2)≤H)
    (unique : ∀ t∈S, ∀ u∈S, a t=a u → z t=z u → b t=b u →
      (∀ i<r, d t i=d u i) → t=u) :
    S.card ≤ H*B*R*2^r := by
  classical
  induction r generalizing S H with
  | zero =>
    simp only [range_zero,prod_empty,mul_one] at size
    have f : Set.MapsTo (fun t => b t-1) S (↑(range (2^B-1))) := by
      intro t ht
      obtain ⟨pos,le⟩ := size t ht
      have bound := (Nat.le_of_dvd pos (dvd_mul_left _ _)).trans le
      have bp := Nat.pos_of_mul_pos_left pos
      exact mem_range.mpr (by change b t-1<2^B-1;omega)
    rw [card_eq_sum_card_fiberwise f,pow_zero,mul_one]
    refine le_trans ?_ (Nat.mul_le_mul_right R (harmonic H B))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    let T := S.filter fun t => b t-1=i
    have get (t : α) (ht : t∈T) : t∈S ∧ b t=i+1 ∧ 1≤z t ∧ z t≤H/(i+1) := by
      obtain ⟨h,e⟩ := mem_filter.mp ht
      obtain ⟨pos,le⟩ := size t h
      have zp := Nat.pos_of_mul_pos_right pos
      have bp := Nat.pos_of_mul_pos_left pos
      have eq : b t=i+1 := by omega
      exact ⟨h,eq,zp,(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [←eq])⟩
    have key : Set.MapsTo (fun t => (z t,a t)) T (↑(Icc 1 (H/(i+1)) ×ˢ range R)) := by
      intro t ht
      obtain ⟨h,_,p,q⟩ := get t ht
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨p,q⟩,mem_range.mpr (roots t h)⟩
    have one : Set.InjOn (fun t => (z t,a t)) T := by
      intro t ht u hu e
      obtain ⟨h,bt,_⟩ := get t ht
      obtain ⟨g,bu,_⟩ := get u hu
      exact unique t h u g (congrArg Prod.snd e) (congrArg Prod.fst e)
        (bt.trans bu.symm) (by simp)
    simpa only [card_product,Nat.card_Icc,card_range,Nat.add_sub_cancel] using
      card_le_card_of_injOn _ key one
  | succ r ih =>
    simp only [prod_range_succ,←mul_assoc] at size
    have f : Set.MapsTo (fun t => d t r-1) S (↑(range H)) := by
      intro t ht
      obtain ⟨pos,le⟩ := size t ht
      have bound : d t r≤H :=
        (Nat.le_of_dvd pos (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)).trans le
      have dp := Nat.pos_of_mul_pos_left pos
      have : d t r≠0 := fun e => by rw [e] at dp;norm_num at dp
      exact mem_range.mpr (by change d t r-1<H;omega)
    rw [card_eq_sum_card_fiberwise f]
    calc
      _ ≤ ∑ i ∈ range H, H/(i+1)^2*(B*R*2^r) := by
        refine sum_le_sum fun i _ => ?_
        let T := S.filter fun t => d t r-1=i
        have get (t : α) (ht : t∈T) : t∈S ∧ d t r=i+1 := by
          obtain ⟨h,e⟩ := mem_filter.mp ht
          have dp := Nat.pos_of_mul_pos_left (size t h).1
          have : d t r≠0 := fun u => by rw [u] at dp;norm_num at dp
          exact ⟨h,by omega⟩
        rw [←mul_assoc,←mul_assoc]
        apply ih T ((Nat.div_le_self _ _).trans_lt hb) (fun t ht => roots t (get t ht).1)
        · intro t ht
          obtain ⟨h,e⟩ := get t ht
          obtain ⟨pos,le⟩ := size t h
          exact ⟨Nat.pos_of_mul_pos_right pos,
            (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [←e])⟩
        intro t ht u hu ea ez eb de
        obtain ⟨h,et⟩ := get t ht
        obtain ⟨g,eu⟩ := get u hu
        apply unique t h u g ea ez eb
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with q|rfl
        · exact de _ q
        exact et.trans eu.symm
      _ = (∑ i ∈ range H, H/(i+1)^2)*(B*R*2^r) := by rw [sum_mul]
      _ ≤ (2*H)*(B*R*2^r) := Nat.mul_le_mul_right _ (squares H H)
      _ = _ := by ring

#print axioms count
end ErdosWoods.Three.QuotientCode
