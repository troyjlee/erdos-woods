import OrdersPivot

/-!
# The whole kernel after one rank-two pivot

A single extra vanishing condition in rank two becomes a full list of
orders i on symmetric rows. The proof advances one offset at a time in
the rationalized local ring. No division by a binomial coefficient
occurs, so the kernel description survives arbitrary residue characteristic.
-/

set_option autoImplicit false
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix

variable {R K : Type*} [CommRing R] [Field K]
variable {ξ : R} {M : Pairing R} {n : ℕ}

def conditions (ξ : R) (A : Block R n) (c : Rows n → R) : Prop :=
  ∀ i : Rows n, ξ^i.val ∣ ∑ l, A i l * c l

theorem clear_all (θ : R →+* K) (ker : ∀ a, θ a = 0 ↔ ξ ∣ a)
    (reg : IsRegular ξ) (h : ξ ∣ M 0 1)
    (hX : θ (M 0 0) ≠ 0) (hY : θ (M 1 1) ≠ 0) (c : Rows n → R) :
    conditions ξ (rho n M) c ↔ ∀ l : Rows n, ξ^l.val ∣ c l := by
  constructor
  · intro hg
    have go (b : ℕ) : ∀ l, ξ^(min b l.val) ∣ c l := by
      induction b with
      | zero => simp
      | succ b ih =>
        choose v hv using ih
        have he : ∀ l : Rows n, b < l.val → ξ ∣ v l := by
          apply (step θ ker reg h hX hY b v).mp
          intro i hi
          have hs := hg i
          simp_rw [hv] at hs
          exact (pow_dvd_pow ξ hi).trans hs
        intro l
        by_cases hl : b < l.val
        · rw [min_eq_left hl,hv,min_eq_left hl.le,pow_succ]
          exact mul_dvd_mul (dvd_refl _) (he l hl)
        · rw [min_eq_right (by omega : l.val ≤ b+1)]
          exact ⟨v l,by simpa only [min_eq_right (not_lt.mp hl)] using hv l⟩
    exact fun l => by simpa only [min_self] using go l.val l
  · intro hc i
    refine Finset.dvd_sum fun l _ => ?_
    have d := mul_dvd_mul (entry_dvd h i l) (hc l)
    rw [← pow_add] at d
    exact (pow_dvd_pow ξ (by omega : i.val ≤ i.val - l.val + l.val)).trans d

theorem basis_update (θ : R →+* K) (ker : ∀ a, θ a = 0 ↔ ξ ∣ a)
    (reg : IsRegular ξ) (h : ξ ∣ M 0 1)
    (hX : θ (M 0 0) ≠ 0) (hY : θ (M 1 1) ≠ 0)
    (B : Pairing R) (c : Rows n → R) :
    conditions ξ (rho n M) c →
    ∃ d : Rows n → R, (rho n B).mulVec c =
      (rho n (B * Matrix.diagonal ![ξ,1])).mulVec d := by
  intro hc
  choose d hd using (clear_all θ ker reg h hX hY c).mp hc
  refine ⟨d, ?_⟩
  rw [rho_mul, rho_diag, ← Matrix.mulVec_mulVec]
  apply congrArg
  funext i
  simp [Matrix.mulVec_diagonal,hd]

/-- The new stage must first discard the i*j previous conditions on
the i-th row. This equality makes that division algebraic. -/
theorem remove_previous (B : Pairing R) (j : ℕ) (i l : Rows n) :
    rho n (Matrix.diagonal ![ξ^j,1] * B) i l =
      ξ^(i.val*j) * rho n B i l := by
  rw [rho_mul,rho_diag,Matrix.diagonal_mul]
  simp [← pow_mul,Nat.mul_comm]

theorem clear_shifted (θ : R →+* K) (ker : ∀ a, θ a = 0 ↔ ξ ∣ a)
    (reg : IsRegular ξ) (h : ξ ∣ M 0 1)
    (hX : θ (M 0 0) ≠ 0) (hY : θ (M 1 1) ≠ 0) (c : Rows n → R) (j : ℕ) :
    (∀ i : Rows n, ξ^(i.val*(j+1)) ∣
        ∑ l, rho n (Matrix.diagonal ![ξ^j,1] * M) i l * c l) ↔
      ∀ l : Rows n, ξ^l.val ∣ c l := by
  rw [← clear_all θ ker reg h hX hY]
  refine forall_congr' fun i => ?_
  simp only [remove_previous,mul_assoc,← Finset.mul_sum,Nat.mul_succ,pow_add]
  exact (reg.pow _).1.dvd_cancel_left

#print axioms clear_shifted
end ErdosWoods.Comparison.Orders.Symmetric
