import Three.BeneluxScanData

/-! # Every bounded divisor of a 41st power occurs in the generated list -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Search43.Trial

private theorem odd_eq {n k fuel : ℕ} (bound : n < (k + 2*fuel)^2) :
    odd n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    have h : n < k*k := by simpa [pow_two] using bound
    rw [odd,Nat.minFacAux.eq_1,ite_eq_left h]
  | succ m ih =>
    rw [odd,Nat.minFacAux.eq_1]
    simp only [Nat.ble_eq,Nat.beq_eq,←Nat.dvd_iff_mod_eq_zero,
      show n+1 ≤ k*k ↔ n < k*k from Iff.rfl]
    split
    · rfl
    split
    · rfl
    exact ih (by rwa [show k+2+2*m=k+2*(m+1) by omega])

private theorem least_eq {n : ℕ} (bound : n ≤ 3530) : least n = n.minFac := by
  rw [least,Nat.minFac_eq,odd_eq (by omega : n < (3+2*29)^2)]
  simp only [Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]

private def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,k)::ps => p^k * value ps

private def primeList : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,_)::ps => p.Prime ∧ primeList ps

private theorem add_factor {p : ℕ} {ps : List (ℕ × ℕ)}
    (hp : p.Prime) (ok : primeList ps) :
    value (insert p ps) = p*value ps ∧ primeList (insert p ps) := by
  cases ps with
  | nil => simp [insert,value,primeList,hp]
  | cons t ps =>
    obtain ⟨q,k⟩ := t
    rw [primeList] at ok
    rw [insert]
    split
    · rename_i h
      rw [Nat.beq_eq] at h
      subst p
      simp [value,primeList,pow_succ',mul_assoc,ok]
    simp [value,primeList,hp,ok]

private theorem complete {fuel n : ℕ} {ps : List (ℕ × ℕ)} (ok : primeList ps)
    (pos : 0 < n) (bound : n ≤ 3530) (small : n < 2^(fuel+1)) :
    value (collect fuel n ps) = n*value ps ∧ primeList (collect fuel n ps) := by
  induction fuel generalizing n ps with
  | zero => rw [collect,show n=1 by omega,one_mul]; exact ⟨rfl,ok⟩
  | succ m ih =>
    simp only [collect, Nat.ble_eq]
    split
    · rename_i high
      rw [least_eq bound]
      have hp := Nat.minFac_prime (by omega : n ≠ 1)
      have dv := Nat.minFac_dvd n
      have sz : n / n.minFac < 2^(m+1) := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
        rw [pow_succ] at small
        exact small.trans_le (Nat.mul_le_mul_left _ hp.two_le)
      obtain ⟨h,t⟩ := add_factor hp ok
      obtain ⟨v,o⟩ := ih t (Nat.div_pos (Nat.le_of_dvd pos dv) hp.pos)
        ((Nat.div_le_self _ _).trans bound) sz
      rw [v,h,←mul_assoc,Nat.div_mul_cancel dv]
      exact ⟨rfl,o⟩
    · rename_i high
      rw [show n=1 by omega,one_mul]
      exact ⟨rfl,ok⟩

private theorem in_branch {f : ℕ → List ℕ} {p cap n a i t : ℕ}
    (pos : 0 < p) (range : i < n) (bound : a*p^i ≤ cap) (h : t ∈ f (a*p^i)) :
    t ∈ Tight.branch f p cap n a := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have ha : a ≤ cap := (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)).trans bound
    rw [Tight.branch, ite_eq_left (Nat.ble_eq.mpr ha), List.mem_append]
    cases i with
    | zero => exact .inl (by simpa using h)
    | succ j =>
      rw [pow_succ', ←mul_assoc] at bound h
      exact .inr (ih (by omega) bound h)

private theorem in_list {ps : List (ℕ × ℕ)} (ok : primeList ps)
    {a d cap : ℕ} (pos : 0 < d) (div : d ∣ value ps ^ 41) (bound : a*d ≤ cap) :
    a*d ∈ Tight.enumerateAt 41 cap ps a := by
  induction ps generalizing a d with
  | nil =>
    have h := Nat.eq_one_of_dvd_one (by simpa [value] using div : d ∣ 1)
    simp [h,Tight.enumerateAt]
  | cons t ps ih =>
    obtain ⟨p,k⟩ := t
    rw [primeList] at ok
    rw [value, mul_pow,←pow_mul,mul_comm k 41] at div
    obtain ⟨u,v,hg,hv,rfl⟩ := Nat.dvd_mul.mp div
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow ok.1).mp hg
    have pv := Nat.pos_of_mul_pos_left pos
    rw [←mul_assoc] at bound ⊢
    rw [Tight.enumerateAt]
    exact in_branch (i:=i) ok.1.pos (by omega)
      ((Nat.le_mul_of_pos_right _ pv).trans bound) (ih ok.2 pv hv bound)

theorem mem_divisors {A D cap : ℕ} (low : 2 ≤ A) (high : A ≤ 3530)
    (div : D ∣ A^41) (cost : D ≤ cap) : D ∈ divisors A cap := by
  have pa : 0 < A := by omega
  have pd := Nat.pos_of_dvd_of_pos div (Nat.pow_pos pa)
  obtain ⟨h,ok⟩ := complete (ps:=[]) (fuel:=11) (by trivial) pa high (by omega)
  rw [value,mul_one] at h
  rw [divisors,ite_eq_left (Nat.ble_eq.mpr (by omega))]
  rw [←h] at div
  simpa only [one_mul] using in_list ok (a:=1) (cap:=cap) pd div (by simpa using cost)

private theorem branch_eq {α : Type} {p cap : ℕ} {f : ℕ → Option α}
    {run : ℕ → List α → List α} {ds : ℕ → List ℕ}
    (same : ∀ a acc, run a acc = (ds a).filterMap f ++ acc)
    (n a : ℕ) (acc : List α) :
    branch run p cap n a acc = (Tight.branch ds p cap n a).filterMap f ++ acc := by
  induction n generalizing a with
  | zero => simp [branch,Tight.branch]
  | succ n ih =>
    rw [branch,Tight.branch]
    cases h : Nat.ble a cap with
    | false => simp
    | true => simp [same,ih,List.filterMap_append]

private theorem walk_eq {α : Type} (cap : ℕ) (f : ℕ → Option α)
    (ps : List (ℕ × ℕ)) (a : ℕ) (acc : List α) :
    walk cap f ps a acc = (Tight.enumerateAt 41 cap ps a).filterMap f ++ acc := by
  induction ps generalizing a acc with
  | nil =>
    rw [walk,Tight.enumerateAt]
    cases h : f a <;> simp [h]
  | cons p ps ih =>
    obtain ⟨p,k⟩ := p
    rw [walk,Tight.enumerateAt]
    exact branch_eq ih _ _ _

/-- The fused traversal gives the same order and multiplicities as the
filtered divisor list. -/
theorem emits_eq {α : Type} (a cap : ℕ) (f : ℕ → Option α) :
    emits a cap f = (divisors a cap).filterMap f := by
  unfold emits divisors
  cases h : Nat.ble 1 cap <;> simp [walk_eq]

#print axioms mem_divisors
#print axioms emits_eq
end ErdosWoods.Three.Benelux.Search43.Trial
