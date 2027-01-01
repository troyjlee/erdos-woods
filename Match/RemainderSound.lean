import Match.RemainderNecessity

/-! # Why the finite remainder tests suffice -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1900
namespace ErdosWoods.Three.PowerRemainder

private theorem run_clear {L P T j i n : ℕ} (ok : run L P T j n=true)
    (pp : 0<P) (lo : j ≤ i) (hi : i < j+n)
    (bound : P^(5*(i+1))<T) (dv : (2*P^i%(L-1))∣2*L) : False := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [run,Bool.or_eq_true,Nat.ble_eq] at ok
    rcases ok with h|h
    · apply bound.not_ge
      exact h.trans (Nat.pow_le_pow_right pp (Nat.mul_le_mul_left 5 (Nat.succ_le_succ lo)))
    rw [Bool.and_eq_true,Bool.not_eq_true'] at h
    rcases eq_or_lt_of_le lo with e|e
    · subst j
      have yes := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd dv)
      exact Bool.noConfusion (h.1.symm.trans yes)
    exact ih h.2 e (by omega)

theorem check_clear {X P : ℕ} (ok : check X P=true) (pp : 2≤P)
    (large : 1000<X) (high : X<2^100) (w : hit X P) : False := by
  obtain ⟨u,i,h,b,d⟩ := w
  simp only [check,Bool.or_eq_true,Nat.ble_eq] at ok
  have ok' := ok.resolve_left (not_or.mpr ⟨large.not_ge,u.not_ge⟩)
  have lo : 5*(i+1)<1450 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    exact ((Nat.pow_le_pow_left pp _).trans_lt b).trans_le
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le _)).trans
        (by decide : (2:ℕ)^147*(2^100)^13≤2^1450))
  exact run_clear ok' (by omega) h (by omega) b d

private theorem column_clear {P q j m n X : ℕ} (ok : column P q j n=true)
    (pp : 2≤P) (qp : 0<q) (lo : j≤m) (hi : m<j+n)
    (eq : X=P*q^m) (large : 1000<X) (high : X<2^80) (w : hit X P) : False := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [column,Bool.or_eq_true,Nat.ble_eq] at ok
    rcases ok with h|h
    · exact high.not_ge (h.trans ((Nat.mul_le_mul_left P (Nat.pow_le_pow_right qp lo)).trans_eq
        eq.symm))
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le lo with e|e
    · subst j
      rw [eq] at large high w
      exact check_clear h.1 pp large (show P*q^m<2^100 by omega) w
    exact ih h.2 e (by omega)

private theorem pair_clear {p q j e m n X : ℕ} (ok : pair p q j n=true)
    (hp : 2≤p) (hq : 2≤q) (lo : j≤e) (hi : e<j+n) (ep : 0<e) (mp : 0<m)
    (eq : X=p^e*q^m) (large : 1000<X) (high : X<2^80) (w : hit X (p^e)) : False := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pair,Bool.or_eq_true,Nat.ble_eq] at ok
    rcases ok with h|h
    · have b := h.trans (Nat.pow_le_pow_right (by omega : 0<p) lo)
      apply w.1.not_ge
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le 13)).trans
        ((by decide : (2:ℕ)^147*(2^80)^13≤(2^27)^45).trans (Nat.pow_le_pow_left b _))
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le lo with a|a
    · subst j
      have mh := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        ((Nat.pow_le_pow_left hq m).trans_lt ((Nat.le_mul_of_pos_left _
          (Nat.pow_pos (show 0<p by omega) : 0<p^e)).trans_lt (eq ▸ high : p^e*q^m<2^80)))
      exact column_clear h.1 (hp.trans (Nat.le_self_pow ep.ne' p)) (by omega) mp
        (by omega) eq large high w
    exact ih h.2 a (by omega)

theorem exclude {p q e m X : ℕ} (ok : pair p q 1 27=true) (hp : 2≤p) (hq : 2≤q)
    (ep : 0<e) (mp : 0<m) (eq : X=p^e*q^m)
    (large : 1000<X) (high : X<2^80) (w : hit X (p^e)) : False := by
  have small : p^e<2^27 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 45≠0)).mp
    exact w.1.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le _)).trans
      (by decide : (2:ℕ)^147*(2^80)^13≤(2^27)^45))
  have eh := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left hp _).trans_lt small)
  exact pair_clear ok hp hq ep (by omega) ep mp eq large high w

end ErdosWoods.Three.PowerRemainder
