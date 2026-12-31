import Three.BeneluxHighQuotient
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting possible gaps and centers

For a prime p write s = 2 + p²z. The integers H/p + z − 1
lie in disjoint intervals as p varies, provided p²z ≤ H.
This counts all choices of p and s together without a logarithmic loss.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Concentration
open Finset

variable {p q s t H M K z w : ℕ}

private theorem fits (hp : 2≤p) (hz : 0<z) (a : p^2*z≤H) :
    H/p+z-1 < H/(p-1) := by
  have zp : z*p ≤ H/p := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by simpa only [sq,mul_comm,mul_left_comm,mul_assoc] using a)
  have h : H/p+z ≤ H/(p-1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have e := congrArg (fun n : ℕ => (H/p+z)*n) (Nat.sub_add_cancel (show 1≤p by omega))
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul (H/p) z p] at e
    have d := Nat.div_mul_le_self H p
    omega
  omega

private theorem separates (hp : 2≤p) (hz : 0<z) (hw : 0<w) (a : q^2*w≤H)
    (e : H/p+z-1 = H/q+w-1) : q≤p := by
  by_contra! lt
  have b := (fits (by omega : 2≤q) hw a).trans_le
    (Nat.div_le_div_left (show p≤q-1 by omega) (by omega))
  omega

/-- Data for a pair of starts with a specified prime, multiplier and quotient. -/
structure Point (a : ℕ × ℕ) (p s V : ℕ) : Prop where
  prime : p.Prime
  low : 2<s
  div : p∣a.1+1
  value : a.2+1=(a.1+1)*V
  gap : 2*V+(s-2)=s*(a.1+1)^2
  square : p^2∣s-2

def value (a : ℕ × ℕ) (p : ℕ) := p^((tenExcess (a.1+1) (a.2+1)).factorization p)

def box (H M : ℕ) (a : ℕ × ℕ) : Prop :=
  ∃ p s V : ℕ, Point a p s V ∧ s≤H ∧ M≤value a p

variable {a b : ℕ × ℕ} {V U : ℕ}

theorem Point.equal (A : Point a p s V) (B : Point b p s U) (e : a.1+1=b.1+1) :
    a=b := by
  have g := A.gap
  rw [e,←B.gap] at g
  have v := A.value
  rw [e,show V=U by omega,←B.value] at v
  exact Prod.ext (by omega) (by omega)

private theorem record (A : Point a p s V) (small : s≤H) :
    ∃ z : ℕ, 0<z ∧ s-2=p^2*z ∧ p^2*z≤H := by
  obtain ⟨z,hz⟩ := A.square
  have low := A.low
  exact ⟨z,by by_contra! e;rw [show z=0 by omega,mul_zero] at hz;omega,hz,by omega⟩

/-- A box has two possible centers for each multiplier, prime and interval. -/
theorem count {S : Finset (ℕ × ℕ)} (mp : 0<M)
    (lim : ∀ a ∈ S, a.1+1<K*M) (facts : ∀ a ∈ S, box H M a)
    (spacing : ∀ {a b c : ℕ × ℕ} {p s V U W : ℕ}, Point a p s V → Point b p s U →
      Point c p s W → M≤value a p → M≤value b p → M≤value c p →
      (a.1+1)/M=(b.1+1)/M → (b.1+1)/M=(c.1+1)/M → a=b ∨ a=c ∨ b=c) :
    S.card ≤ H*K*2 := by
  classical
  unfold box at facts
  choose! f g v F using facts
  choose! u z using fun a h => record (F a h).1 (F a h).2.1
  let code (a : ℕ × ℕ) := H/f a + u a - 1
  let key (a : ℕ × ℕ) := (code a,(a.1+1)/M)
  have maps : Set.MapsTo key S (↑(range H ×ˢ range K)) := by
    intro a ha
    have r := z a ha
    have fp := (F a ha).1.prime.two_le
    exact mem_product.mpr ⟨mem_range.mpr ((fits fp r.1 r.2.2).trans_le
      (Nat.div_le_self _ _)),mem_range.mpr ((Nat.div_lt_iff_lt_mul mp).mpr (lim a ha))⟩
  have inj {a b : ℕ × ℕ} (ha : a∈S) (hb : b∈S) (e : key a=key b) :
      f a=f b ∧ g a=g b ∧ (a.1+1)/M=(b.1+1)/M := by
    have c : H/f a+u a-1=H/f b+u b-1 := congrArg Prod.fst e
    obtain ⟨pa,sa,da⟩ := z a ha
    obtain ⟨pb,sb,db⟩ := z b hb
    have t := separates (F a ha).1.prime.two_le pa pb db c
    have r := separates (F b hb).1.prime.two_le pb pa da c.symm
    have h : f a=f b := by omega
    rw [h] at c sa
    have eq : u a=u b := by
      have le := Nat.zero_le (H/f b)
      omega
    rw [eq] at sa
    have l := (F a ha).1.low
    have m := (F b hb).1.low
    exact ⟨h,by omega,congrArg Prod.snd e⟩
  have bound (j : ℕ × ℕ) (_hj : j∈range H ×ˢ range K) :
      (S.filter fun a => key a=j).card≤2 := by
    by_contra! bad
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp bad
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨hc,ec⟩ := mem_filter.mp hc
    obtain ⟨p,s,i⟩ := inj ha hb (ea.trans eb.symm)
    obtain ⟨q,t,k⟩ := inj hb hc (eb.trans ec.symm)
    have A := F a ha
    have B := F b hb
    have C := F c hc
    rw [p,s] at A
    rw [←q,←t] at C
    exact (spacing A.1 B.1 C.1 A.2.2 B.2.2 C.2.2 i k).elim ab
      (fun eq => eq.elim ac bc)
  rw [card_eq_sum_card_fiberwise maps]
  simpa only [smul_eq_mul,card_product,card_range] using
    sum_le_card_nsmul _ (fun j => (S.filter fun a => key a=j).card) 2 bound

#print axioms count
end ErdosWoods.Three.Benelux.Concentration
