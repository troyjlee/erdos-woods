import Match.AdjacentScan

/-! # Correctness and coverage of the check for adjacent prime powers -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1800
namespace ErdosWoods.Three.Adjacent

private theorem blocks_clear {L T B a A n : ℕ} (ok : blocks L T B A n=true)
    (low : A≤a) (high : a<A+8*n) (lb : L≤2^a*B) (ub : (2^a*B)^5<T)
    (per : 2^a*B ≡ 1 [MOD L-1]) : False := by
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    rw [blocks,Bool.or_eq_true,Nat.ble_eq] at ok
    rcases ok with h|h
    · exact ub.not_ge (le_trans h (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) low)) 5))
    rw [Bool.and_eq_true] at h
    rcases le_or_gt (A+8) a with next|last
    · exact ih h.2 next (show a<A+8+8*n by omega)
    have le : L≤2^(A+7)*B := lb.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
    have m := per.mul_left (2^(A+7-a))
    rw [←mul_assoc,←pow_add,show A+7-a+a=A+7 by omega,mul_one] at m
    have sm : 2^(A+7)*B%(L-1)≤128 := by
      apply le_trans (le_of_eq m) ((Nat.mod_le _ _).trans ?_)
      exact Nat.pow_le_pow_right (by decide : 0<2) (show A+7-a≤7 by omega)
    have h₁ := h.1
    rw [Bool.or_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at h₁
    have hl := Nat.ble_eq.mpr le
    have hs := Nat.ble_eq.mpr sm
    change Nat.ble L (2^(A+7)*B)=false ∨ Nat.ble (2^(A+7)*B%(L-1)) 128=false at h₁
    simp [hl,hs] at h₁

private theorem columns_clear {L T r u w a b c n : ℕ} (ok : columns L T r u w c n=true)
    (rp : 0<r) (low : c≤b) (high : b<c+n) (ab : a<235)
    (jump : 9*u≤a ∨ 9*w≤b)
    (lb : L≤2^a*r^b) (ub : (2^a*r^b)^5<T)
    (per : 2^a*r^b ≡ 1 [MOD L-1]) : False := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    rw [columns,Bool.or_eq_true,Nat.ble_eq] at ok
    rcases ok with h|h
    · apply ub.not_ge
      exact le_trans h (Nat.pow_le_pow_left ((Nat.pow_le_pow_right rp low).trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a))) 5)
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le low with e|e
    · subst c
      have h₁ := h.1
      split at h₁
      · exact blocks_clear h₁ (Nat.zero_le _) (by omega) lb ub per
      · rename_i h'
        rw [Nat.ble_eq] at h'
        exact blocks_clear h₁ (jump.resolve_right h') (by omega) lb ub per
    exact ih h.2 e (by omega)

theorem clear {r u w a b : ℕ} (ok : check r u w=true) (rp : 2<r)
    (lt : 1000<2^u*r^w) (high : 2^u*r^w<2^79)
    (ub : (2^a*r^b)^5<2^147*(2^u*r^w)^13) (lb : (2^u*r^w)^2≤2^a*r^b)
    (per : 2^a*r^b ≡ 1 [MOD (2^u*r^w)^2-1]) (jump : 9*u≤a ∨ 9*w≤b) : False := by
  simp only [check,Bool.or_eq_true,Nat.ble_eq] at ok
  have valid := ok.resolve_left (by
    change ¬ ((r≤2 ∨ 2^u*r^w≤1000) ∨ 2^79≤2^u*r^w)
    omega)
  have v : 2^a*r^b<2^235 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
    exact ub.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le _)).trans
      (by decide : (2:ℕ)^147*(2^79)^13≤(2^235)^5))
  have ab := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ (by positivity : 0<r^b)).trans_lt v)
  have bb := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left rp.le b).trans_lt
      ((Nat.le_mul_of_pos_left _ (by positivity : 0<2^a)).trans_lt v))
  exact columns_clear valid (by omega) (Nat.zero_le b) (by omega) ab jump lb ub per


theorem take {f : ℕ → Bool} {i n : ℕ} (ok : every f n=true) (ip : 0<i) (hi : i≤n) :
    f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le hi with e|e
    · rw [e];exact ok.1
    exact ih ok.2 (by omega)

theorem ordinary {k i : ℕ} (kp : 0<k) (kh : k≤79) (ip : 0<i) (ih : i≤79) :
    (check (2^k+1) i 1=true ∧ check (2^k-1) i 1=true) ∧
    (check (2^k+1) k i=true ∧ check (2^k-1) k i=true) := by
  have ok := take checkRows kp kh
  unfold row at ok
  have h := take ok ip ih
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem exception {i : ℕ} (ip : 0<i) (ih : i≤79) :
    check 3 i 2=true ∧ check 3 3 i=true := by
  have h := take checkSpecial ip ih
  rwa [Bool.and_eq_true] at h

end ErdosWoods.Three.Adjacent
