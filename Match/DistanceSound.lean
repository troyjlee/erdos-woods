import Match.DistanceTest
import Match.DistanceException
import Match.TwoSmall

/-! # Correctness of the tests in both orientations -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.OddDistance
open PowerRemainder

theorem root_exact {k r a d : ℕ} (pos : 0<k) (lo : a≤r) (hi : r<a+2^d) :
    root (r^k) k a d=r := by
  induction d generalizing a with
  | zero => rw [root];simp only [pow_zero] at hi;omega
  | succ d ih =>
    rw [pow_succ] at hi
    rw [root]
    split
    · rename_i h
      rw [Nat.ble_eq] at h
      have l := (Nat.pow_le_pow_iff_left pos.ne').mp
        (show (a+2^d)^k≤r^k from h)
      exact ih l (show r<a+2^d+2^d by omega)
    rename_i h
    rw [Nat.ble_eq] at h
    have u : r<a+2^d := by
      by_contra! le
      exact h (Nat.pow_le_pow_left le k)
    exact ih lo u

theorem steps_clear {X P q i e n : ℕ} (ok : steps P q i n=true)
    (lo : i≤e) (hi : e < i+n) (pp : 2≤P) (qp : 2≤q) (ep : 0<e)
    (eq : X=P*q^e) (large : 1000<X) (high : X<2^100) (ne : X≠4304)
    (w : hit X P ∨ hit X (q^e)) : False := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [steps,Bool.or_eq_true,Nat.ble_eq] at ok
    rcases ok with h|h
    · exact high.not_ge (h.trans ((Nat.mul_le_mul_left P
        (Nat.pow_le_pow_right (by omega : 0<q) lo)).trans_eq eq.symm))
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le lo with e'|e'
    · subst i
      have a := h.1
      rw [Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true] at a
      subst X
      obtain ⟨l,r⟩ := a.resolve_left ne
      rcases w with left|right
      · exact check_clear l pp large high left
      exact check_clear r (qp.trans (Nat.le_self_pow ep.ne' _)) large high right
    exact ih h.2 e' (by omega)

theorem forward_clear {X Q e : ℕ} (ok : forward Q=true) (large : 1000<X)
    (high : X<2^100) (ne : X≠4304) (qbig : 256≤Q) (ep : 0<e)
    (shape : X=2^e*Q) (w : hit X (2^e) ∨ hit X Q) : False := by
  rw [forward,Bool.or_eq_true,Nat.ble_eq] at ok
  have a := ok.resolve_left (by omega)
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right (2^e) (by omega : 0<Q)).trans_lt (shape ▸ high : 2^e*Q<2^100))
  exact steps_clear a ep (by omega) (by omega) (by decide) ep
    (shape.trans (mul_comm _ _)) large high ne w.symm

theorem pow_bound {r k : ℕ} (rp : 256≤r) (lim : r^k<2^100) : k≤12 := by
  have a : 2^(8*k)<2^100 := by rw [pow_mul];exact (Nat.pow_le_pow_left rp k).trans_lt lim
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp a
  omega

theorem reverse_clear {X P r k e t : ℕ} (ok : reverse P (t*r^k) t=true)
    (tp : 0<t) (pp : 2≤P) (rp : 256≤r) (odd : Odd r) (kp : 0<k) (kl : r^k<2^100)
    (ep : 0<e) (shape : X=r^e*P) (large : 1000<X) (high : X<2^100)
    (ne : X≠4304) (w : hit X (r^e) ∨ hit X P) : False := by
  have rb : 256≤r^k := rp.trans (Nat.le_self_pow kp.ne' r)
  have par : r^k%2=1 := Nat.odd_iff.mp (show Odd (r^k) from odd.pow)
  have d : Nat.div (t*r^k) t = r^k := Nat.mul_div_cancel_left _ tp
  simp only [reverse,d,Bool.or_eq_true,Bool.not_eq_true',Nat.ble_eq] at ok
  have a := ok.resolve_left (by
    simp [show ¬r^k≤255 by omega]
    exact par)
  have h := Adjacent.take a kp (pow_bound rp kl)
  rw [Bool.or_eq_true,Bool.not_eq_true'] at h
  have z := Nat.ble_eq.mpr (Nat.pow_le_pow_left rp k)
  have sub := h.resolve_left (fun e => Bool.noConfusion (e.symm.trans z))
  have rootval : (if Nat.beq k 1 then r^k else root (r^k) k 0 100) = r := by
    split
    · rename_i hk
      rw [Nat.beq_eq] at hk
      rw [hk,pow_one]
    exact root_exact kp (by omega) (by rw [zero_add];exact (Nat.le_self_pow kp.ne' r).trans_lt kl)
  rw [rootval,Bool.or_eq_true,Bool.not_eq_true'] at sub
  have valid := sub.resolve_left (fun bad =>
    Bool.noConfusion (bad.symm.trans (Nat.beq_eq.mpr rfl)))
  have ehigh : r^e<2^100 := (Nat.le_mul_of_pos_right _ (by omega : 0<P)).trans_lt
    (shape ▸ high : r^e*P<2^100)
  have eb := pow_bound rp ehigh
  exact steps_clear valid ep (by omega) pp (by omega) ep (shape.trans (mul_comm _ _))
    large high ne w.symm

theorem pick {t c h : ℕ} (ok : sweep t c=true) (hp : 0<h) (hb : h≤100) :
    (forward (t*2^h+c)=true ∧ forward (t*2^h-c)=true) ∧
    (reverse (2^h) (2^h+c) t=true ∧ reverse (2^h) (2^h-c) t=true) := by
  unfold sweep at ok
  have a := Adjacent.take ok hp hb
  simp only [Bool.and_eq_true] at a
  exact ⟨a.1.1,a.1.2,a.2⟩

end ErdosWoods.Three.OddDistance
