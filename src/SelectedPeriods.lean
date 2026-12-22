import SelectedOverlap

/-!
# Returning the reciprocal overlap to the base period

For a gap of e shifts, the product is evaluated in the higher
frequency, and only ten successive copies of the lower frequency are
needed. The self-overlap identity follows from disjointness, so the
order-two interval pays its square.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Four.Spectral.Contacts

theorem diagonal (s : Size) (b : Bool) :
    T s (power b) (power b) 1 = Finite.square s (power b) := by
  rw [double_sum s _ _ _ (pow_mem b),Finite.square]
  obtain ⟨h,g⟩ := column_check s (pow_mem b)
  have nodup : (column s (power b)).Nodup := by
    refine List.Pairwise.imp_of_mem (fun {I J} hi hj hle => ?_) h
    intro e
    subst J
    exact (g I hi).2.1.not_ge hle
  have apart (I) (hi : I ∈ column s (power b)) (J) (hj : J ∈ column s (power b)) :
      I ≠ J → weighted 1 I J = 0 := by
    let R := fun I J => I ≠ J → weighted 1 I J = 0
    have h₁ : List.Pairwise R (column s (power b)) := by
      apply List.Pairwise.imp _ h
      exact fun {_ _} hle _ => outside (.inl (by simpa using hle))
    have h₂ : List.Pairwise (flip R) (column s (power b)) := by
      apply List.Pairwise.imp _ h
      exact fun {_ _} hle _ => outside (.inr (by simpa using hle))
    exact List.Pairwise.forall_of_forall_of_flip (fun _ _ e => (e rfl).elim) h₁ h₂ hi hj
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hi
  rw [← List.sum_toFinset _ nodup,Finset.sum_eq_single_of_mem I (List.mem_toFinset.mpr hi)
    (fun J hj ne => apart I hi J (List.mem_toFinset.mp hj) ne.symm),weighted,
    overlap_eq (g I hi) (g I hi) Nat.one_pos]
  simp only [Nat.cast_one,div_one,min_self,max_self,Nat.cast_mul,sq]
  rw [show I.r - I.l = I.length from rfl,max_eq_right (g I hi).pos.le]

variable (s : Size) (p : Nat.Primes)

/-- Multiplicity of the relative slot at this unscaled base frequency. -/
def multiplicity (b : Bool) (i : ℕ) (u : ℝ) : ℕ := order s b ((p.val:ℝ)^i*u)

theorem ten : limit s ≤ p.val^10 :=
  (show limit s ≤ 2^10 by cases s <;> decide).trans (pow_le_pow_left' p.prop.two_le _)

theorem closed (b : Bool) {i : ℕ} {u : ℝ} (hi : 10 ≤ i) (hu : 1 ≤ u) :
    multiplicity s p b i u = 0 := by
  have le := (ten s p).trans (pow_le_pow_right₀ p.prop.one_le hi)
  apply order_zero
  exact (show (limit s:ℝ) ≤ (p.val:ℝ)^i by exact_mod_cast le).trans
    (le_mul_of_one_le_right (by positivity) hu)

def overlapPeriod (b c : Bool) (e : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, ((multiplicity s p b (i+e) u:ℝ)*multiplicity s p c i u) /
    (p.val:ℝ)^(i+e)

theorem overlapPeriod_total (b c : Bool) (e : ℕ) :
    Total 1 p.val (overlapPeriod s p b c e) (T s (power b) (power c) (p.val^e) : ℝ) := by
  have ht : limit s ≤ p.val^(10+e) :=
    (ten s p).trans (pow_le_pow_right₀ p.prop.one_le (by omega))
  have hc := overlap_total s b c ht
    (pow_le_pow_right₀ p.prop.one_le (show e ≤ 10+e by omega)) (pow_pos p.prop.pos e)
  simp only [Nat.cast_pow] at hc
  refine (Total.fold (by exact_mod_cast p.prop.one_le : (1:ℝ) ≤ p.val) e 10 hc).replace ?_
  intro u
  apply Finset.sum_congr rfl
  intro i _
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  have he : (p.val:ℝ)^(i+e)*u/(p.val:ℝ)^e = (p.val:ℝ)^i*u := by
    rw [pow_add]
    field_simp
  rw [he]
  rfl

theorem squarePeriod_total (b : Bool) :
    Total 1 p.val
      (fun u => ∑ i ∈ Finset.range 10, (multiplicity s p b i u:ℝ)^2 / (p.val:ℝ)^i)
      (Finite.square s (power b) : ℝ) := by
  simp_rw [sq]
  have h := overlapPeriod_total s p b b 0
  rw [pow_zero,diagonal] at h
  exact h

#print axioms squarePeriod_total
end ErdosWoods.Comparison.Orders.Haar
