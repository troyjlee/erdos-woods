import Match.QuotientCode
import Match.QuotientCount

/-! # Counting pairs from their gap multipliers and center quotients -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three.QuotientCode
open Finset

variable {r B R : ℕ}

theorem count_supported {α : Type} (S : Finset α) (N V : α → ℕ)
    (limits : ∀ t∈S, 0<N t ∧ N t<2^B ∧ 0<V t ∧ V t<R^(r+2))
    (support : ∀ t∈S, ∀ p : ℕ, p.Prime → p∣V t → p∣N t ∧ (p^2∣V t → p^2∣N t))
    (unique : ∀ t∈S, ∀ u∈S, N t=N u → V t=V u → t=u) :
    S.card≤2^B*B*R*2^r := by
  let z := fun t => N t/weight r (V t)
  have split (t : α) (h : t∈S) :
      z t * piece r (V t) 1 * ∏ i ∈ range r, piece r (V t) (i+2)^2 = N t := by
    rw [mul_assoc]
    exact Nat.div_mul_cancel (weight_dvd r (limits t h).1 (support t h))
  have hp : 0<2^B := by positivity
  refine le_trans (count (r:=r) (H:=2^B-1) (B:=B) (R:=R) S
    (fun t => root r (V t)) z (fun t => piece r (V t) 1)
    (fun t i => piece r (V t) (i+2)) (by omega) ?_ ?_ ?_) ?_
  case refine_4 => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  · intro t ht
    obtain ⟨_,_,vp,le⟩ := limits t ht
    exact (Nat.pow_lt_pow_iff_left (by omega : r+2≠0)).mp ((root_le r vp).trans_lt le)
  · intro t ht
    rw [split t ht]
    exact ⟨(limits t ht).1,Nat.le_sub_one_of_lt (limits t ht).2.1⟩
  intro t ht u hu a e b d
  have same (f : ℕ → ℕ) : (∏ i ∈ range r, piece r (V t) (i+2)^(f i)) =
      ∏ i ∈ range r, piece r (V u) (i+2)^(f i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [d i (mem_range.mp hi)]
  apply unique t ht u hu
  · rw [←split t ht,←split u hu,e,b,same (fun _ => 2)]
  rw [←rebuild r (limits t ht).2.2.1,←rebuild r (limits u hu).2.2.1,a,b,same (fun i => i+2)]

structure Record (t : ℕ × ℕ) (s V : ℕ) : Prop where
  low : 2<s
  pos : 0<V
  quotient : t.2+1=(t.1+1)*V
  gap : 2*V+(s-2)=s*(t.1+1)^2
  primes : ∀ p : ℕ, p.Prime → p∣V → p∣t.1+1

theorem Record.support {t : ℕ × ℕ} {s V : ℕ} (h : Record t s V) (p : ℕ)
    (pr : p.Prime) (d : p∣V) : p∣s-2 ∧ (p^2∣V → p^2∣s-2) := by
  have sq := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (h.primes p pr d) 2) s
  rw [←h.gap] at sq
  exact ⟨(Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 2)).mpr
    ((dvd_pow_self p (by decide : 2≠0)).trans sq),
    fun e => (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right e 2)).mpr sq⟩

theorem Record.unique {t u : ℕ × ℕ} {s g V W : ℕ} (h : Record t s V) (k : Record u g W)
    (ns : s-2=g-2) (v : V=W) : t=u := by
  have lo := h.low
  have low := k.low
  have ss : s=g := by omega
  subst g W
  have eq := Nat.eq_of_mul_eq_mul_left (show 0<s by omega) (h.gap.symm.trans k.gap)
  have e := (Nat.pow_left_inj (by decide : 2≠0)).mp eq
  have q := h.quotient
  rw [e,←k.quotient] at q
  exact Prod.ext (by omega) (by omega)

theorem count_records {n T : ℕ} {S : Finset (ℕ × ℕ)} (cap : B+2*n≤(r+2)*T)
    (facts : ∀ t∈S, t.1+1<2^n ∧ ∃ s V : ℕ, Record t s V ∧ s<2^B) :
    S.card≤B*2^(B+T+r) := by
  classical
  choose! s V h using fun t ht => (facts t ht).2
  have lim : ∀ t∈S, 0<s t-2 ∧ s t-2<2^B ∧ 0<V t ∧ V t<(2^T)^(r+2) := by
    intro t ht
    obtain ⟨A,b⟩ := h t ht
    have g := A.gap
    have lo := A.low
    refine ⟨by omega,by omega,A.pos,?_⟩
    calc
      V t ≤ s t*(t.1+1)^2 := by omega
      _ < 2^B*(2^n)^2 := Nat.mul_lt_mul_of_lt_of_le b
        (Nat.pow_le_pow_left (facts t ht).1.le _) (Nat.pow_pos (by positivity))
      _ = 2^(B+2*n) := by rw [pow_add,mul_comm 2 n,pow_mul]
      _ ≤ 2^((r+2)*T) := Nat.pow_le_pow_right (by decide) cap
      _ = _ := by rw [mul_comm (r+2),pow_mul]
  have c := count_supported S (fun t => s t-2) V lim (fun t ht => (h t ht).1.support)
    (fun t ht u hu => (h t ht).1.unique (h u hu).1)
  rw [pow_add,pow_add]
  convert c using 1
  ring

#print axioms count_supported
#print axioms count_records
end ErdosWoods.Three.QuotientCode
