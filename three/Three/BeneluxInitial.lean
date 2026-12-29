import Three.BeneluxRows
import Mathlib.Tactic.Positivity

/-! Coverage of the enumeration and the bound for b ≤ 1,000,000,000. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace Initial

private theorem visit_sound {f : ℕ → Bool} {r m : ℕ} {ps : List ℕ}
    (test : visit f r m ps = true) {t : ℕ} (ht : 0 < t)
    (hi : m*t ≤ cap) (sub : ∀ p : ℕ, p.Prime → p ∣ t → p ∈ ps) :
    f (m*t) = true := by
  induction r generalizing m t ps with
  | zero => simp [visit] at test
  | succ r ih =>
    have lo := (Nat.mul_le_mul_left m ht).trans hi
    rw [Nat.mul_one] at lo
    change (Nat.ble (cap+1) m || _) = true at test
    rw [Bool.or_eq_true, Nat.ble_eq] at test
    rcases test with beyond|test
    · exact False.elim ((by decide : ¬(cap+1) ≤ cap) (beyond.trans lo))
    cases ps with
    | nil =>
      have eq : t = 1 := Nat.eq_one_iff_not_exists_prime_dvd.mpr
        (fun p hp hd => List.not_mem_nil (sub p hp hd))
      rw [eq, Nat.mul_one]
      exact test
    | cons p qs =>
      change (visit f r m qs && visit f r (m*p) (p::qs)) = true at test
      obtain ⟨left, right⟩ := Bool.and_eq_true _ _ |>.mp test
      by_cases d : p ∣ t
      · obtain ⟨u, eq⟩ := d
        rw [eq, ← Nat.mul_assoc] at hi ⊢
        refine ih right (Nat.pos_of_ne_zero (fun h => ?_)) hi ?_
        · simp [h] at eq
          omega
        · intro q hq hqu
          exact sub q hq (eq.symm ▸ dvd_mul_of_dvd_right hqu p)
      · refine ih left ht hi ?_
        intro q hq hqt
        exact (List.mem_cons.mp (sub q hq hqt)).resolve_left (fun eq => d (eq ▸ hqt))

private theorem check_sound {r n : ℕ} {f : ℕ → Bool} (ok : check r f = true)
    (hn : 0 < n) (bound : n ≤ cap) (eq : oddRad n = r) : f n = true := by
  have dv : r ∣ n := by
    rw [← eq]
    exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset 2 n.primeFactors)).trans
      (Nat.prod_primeFactors_dvd _)
  have rp := Nat.pos_of_dvd_of_pos dv hn
  obtain ⟨t, ht⟩ := dv
  rw [ht] at hn bound ⊢
  apply visit_sound ok (Nat.pos_of_mul_pos_left hn) bound
  intro p hp d
  by_cases pt : p = 2
  · exact List.mem_cons.mpr (Or.inl pt)
  have h : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, ht.symm ▸ dvd_mul_of_dvd_right d r, by omega⟩
  have hit : p ∣ r := by
    rw [← eq]
    exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨pt,h⟩)
  refine List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨?_, ?_⟩))
  · exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd rp hit))
  · have ge := hp.two_le
    simp [Nat.ble_eq.mpr (show 3 ≤ p by omega), Nat.mod_eq_zero_of_dvd hit, hp]

private theorem supports {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hi : x ≤ cap)
    (same : x.primeFactors = y.primeFactors) : x ∣ y^30 := by
  rw [← Nat.factorization_le_iff_dvd hx.ne' (Nat.pow_pos hy).ne', Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases mem : p ∈ x.primeFactors
  · have hp := Nat.prime_of_mem_primeFactors mem
    have pos := hp.factorization_pos_of_dvd hy.ne'
      (Nat.dvd_of_mem_primeFactors (same.subset mem))
    exact (Nat.factorization_le_of_le_pow (hi.trans
      ((by decide : cap ≤ 2^30).trans (Nat.pow_le_pow_left hp.two_le 30)))).trans
        (Nat.le_mul_of_pos_right _ pos)
  rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at mem
  rw [mem]
  exact Nat.zero_le _

private theorem same_support {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (u : x ≤ cap) (v : y ≤ cap) (same : x.primeFactors = y.primeFactors) :
    mismatch x y = false := by
  simp [mismatch, Nat.mod_eq_zero_of_dvd (supports hx hy u same),
    Nat.mod_eq_zero_of_dvd (supports hy hx v same.symm)]

private theorem two {n : ℕ} (hn : 0 < n) (one : oddRad n ≤ 1) :
    n.primeFactors.card ≤ 1 := by
  have h : ∀ p ∈ n.primeFactors, p = 2 := by
    intro p hp
    by_contra ne
    have dv : p ∣ oddRad n := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨ne,hp⟩)
    have pos : 0 < oddRad n := Nat.pos_of_dvd_of_pos
      ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset 2 n.primeFactors)).trans
        (Nat.prod_primeFactors_dvd _)) hn
    have := Nat.le_of_dvd pos dv
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  exact Finset.card_le_one.mpr fun p hp q hq => (h p hp).trans (h q hq).symm

private theorem affordable {a b n m r q : ℕ} (ha : 0 < a) (lt : b ≤ n) (pos : 0 < b)
    (hm : 0 < m) (hi : m ≤ cap) (hq : oddRad m ≤ q)
    (cost : 2*r*(r+2)*q ≤ b-a) : r*(r+2)*price m < n := by
  calc r*(r+2)*price m ≤ r*(r+2)*(2*q) :=
         Nat.mul_le_mul_left _ ((price_le hm hi).trans (Nat.mul_le_mul_left _ hq))
       _ = 2*r*(r+2)*q := by ac_rfl
       _ ≤ b-a := cost
       _ < n := by omega

private theorem screened {r n c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (bn : n ≤ cap) (bc : c ≤ cap)
    (en : oddRad n = r) (ec : oddRad c = r) (low : 1 < r)
    (cube : 2*r^3 < cap) (cost : 2*r*(r+2)*r ≤ n-c)
    (keep : r*(r+2)*price (n+1) < n ∨ r*(r+2)*price (n-1) < n) :
    mismatch (c+1) (n+1) = true ∧ mismatch (c-1) (n-1) = true := by
  have hr : r < 794 := by
    by_contra! h
    exact (by decide : ¬2*794^3 < cap)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)).trans_lt cube)
  have ok := List.all_eq_true.mp checked r (List.mem_range.mpr hr)
  have odd : ¬ 2 ∣ r := en ▸ radical_odd n
  simp only [row, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at ok
  rcases ok with (small|even)|ok
  · omega
  · omega
  have a := check_sound ok hn bn en
  have pos : 0 < 2*r*(r+2)*r := by positivity
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at a
  have b := check_sound (a.resolve_left (by rcases keep with h|h <;> omega)) hc bc ec
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at b
  exact b.resolve_left (by omega)

end Initial

open Initial in
/-- Every Benelux pair with larger start at most one million
satisfies the proposed bound. All computation is checked in the kernel. -/
theorem initial_bound {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors) (hi : b ≤ 1000000000) :
    fresh a b ≤ min (oddRad b) (oddRad (b+1)) := by
  by_contra! bad
  let r := min (oddRad b) (oddRad (b+1))
  let q := max (oddRad b) (oddRad (b+1))
  obtain ⟨cube, cost⟩ := search_bound ha lt left right bad
  have upper : b+1 ≤ cap := Nat.succ_le_succ hi
  have h : r ≤ q := le_trans (min_le_left _ _) (le_max_left _ _)
  have hcost : 2*r*(r+2)*r ≤ b-a := (Nat.mul_le_mul_left _ h).trans cost
  have hc : 2*r^3 < cap := cube.trans_le (by omega)
  rcases min_choice (oddRad b) (oddRad (b+1)) with m | m
  · have ec : oddRad a = r := by rw [show r = _ from m]; unfold oddRad; rw [left]
    have hr : 1 < r := by
      by_contra! le
      exact bad.not_ge (single_prime_bound ha lt left right (i:=0) (by decide)
        (two ha (ec.le.trans le)))
    have screen := screened (by omega) ha (by omega) (by omega) m.symm ec hr hc hcost
      (Or.inl (affordable ha le_rfl (by omega) (by omega) upper (le_max_right _ _) cost))
    have fail := same_support (by omega) (by omega) (by omega) upper right
    exact Bool.false_ne_true (fail.symm.trans screen.1)
  · have ec : oddRad (a+1) = r := by rw [show r = _ from m]; unfold oddRad; rw [right]
    have hr : 1 < r := by
      by_contra! le
      exact bad.not_ge (single_prime_bound ha lt left right (i:=1) (by decide)
        (two (by omega) (ec.le.trans le)))
    have screen := screened (by omega) (by omega) upper (by omega) m.symm ec hr hc
      (by simpa using hcost)
      (Or.inr (by simpa only [Nat.add_sub_cancel] using
        (affordable ha (Nat.le_succ b) (by omega) (by omega : 0 < b) (by omega)
          (le_max_left _ _) cost)))
    have fail := same_support ha (by omega) (by omega) (by omega) left
    exact Bool.false_ne_true (fail.symm.trans (by simpa using screen.2))

#print axioms initial_bound
end ErdosWoods.Three.Benelux
