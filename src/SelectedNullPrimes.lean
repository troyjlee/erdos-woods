import SelectedNullCorrelate
import SpectralCoefficients

/-!
# Contacts and energy on a fine grid

Only prime powers up to H N are active, even if the grid has D H N
cells. The lower profile is zero on indices below D.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Real
open scoped ArithmeticFunction.vonMangoldt
variable {D H N J d : ℕ} {B : Finset ℕ} {f g : ℕ → ℝ}

theorem pair_zero (hD : 0 < D) (hg : ∀ n < D, g n = 0) (hd : H*N < d) :
    pair (D*H*N) f g d = 0 := by
  unfold pair rows
  refine sum_eq_zero fun n hn => ?_
  have hi : n+1 ≤ D*H*N := mem_range.mp hn
  have hj : n+1 < D*d := hi.trans_lt (by rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left hd hD)
  have hq : (n+1)/d < D := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hd)).mpr hj
  simp only [hg _ hq,mul_zero,zero_mul]

theorem weighted_powers (hB : Trace.Covers B H N) (hJ : H*N < 2^J)
    {R : ℕ} (hR : H*N ≤ R) (g : ℕ → ℝ) (off : ∀ d, H*N < d → g d = 0) :
    (∑ p ∈ B, log p * ∑ e ∈ range J, g (p^(e+1))) =
      rows R (fun d => Λ d * g d) := by
  let S := B ×ˢ range J
  let a (u : ℕ × ℕ) := u.1 ^ (u.2+1)
  let W := S.image a
  let term (d : ℕ) := Λ d * g d
  have inj : Set.InjOn a (S : Set (ℕ × ℕ)) := by
    rintro ⟨p,k⟩ hp ⟨q,m⟩ hq h
    have hp' := hB.1 p (mem_product.mp hp).1
    have hq' := hB.1 q (mem_product.mp hq).1
    change p^(k+1) = q^(m+1) at h
    have hdiv : p ∣ q^(m+1) := h ▸ dvd_pow_self p (Nat.succ_ne_zero k)
    have eq := (Nat.prime_dvd_prime_iff_eq hp' hq').mp (hp'.dvd_of_dvd_pow hdiv)
    subst q
    exact Prod.ext rfl (Nat.succ.inj (pow_right_injective₀ hp'.pos hp'.ne_one h))
  have out (d : ℕ) (hd : d ∉ range (R+1)) : term d = 0 := by
    have hh := Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hd))
    simp only [term,off d (hR.trans_lt hh),mul_zero]
  have onW (d : ℕ) (hd : d ∉ W) : term d = 0 := by
    by_cases h : H*N < d
    · simp only [term,off d h,mul_zero]
    have hm := not_lt.mp h
    suffices Λ d = 0 by simp only [term,this,zero_mul]
    by_contra ne
    obtain ⟨p,k,hp,hk,rfl⟩ :=
      (isPrimePow_nat_iff d).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp ne)
    have hpB := hB.2 p hp ((le_self_pow₀ hp.one_le hk.ne').trans hm)
    have hkJ : k < J := by
      by_contra! hh
      exact hJ.not_ge (((Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
        (Nat.pow_le_pow_left hp.two_le k)).trans hm)
    exact hd (mem_image.mpr ⟨(p,k-1),mem_product.mpr ⟨hpB,mem_range.mpr (by omega)⟩,
      by simp only [a,Nat.sub_add_cancel hk]⟩)
  have he : ∑ d ∈ W, term d = rows R term := by
    have he' : ∑ d ∈ W, term d = ∑ d ∈ range (R+1), term d :=
      (sum_subset (subset_union_left (s₁:=W) (s₂:=range (R+1))) (fun d _ => onW d)).trans
        (sum_subset subset_union_right (fun d _ => out d)).symm
    rw [he',sum_range_succ',rows];simp [term]
  rw [show rows R (fun d => Λ d * g d) = _ from he.symm,
    show W = (B ×ˢ range J).image a from rfl,sum_image inj,sum_product]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by
    simp only [term,a,ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime (hB.1 p hp)]

theorem local_sum (hD : 0 < D) (hB : Trace.Covers B H N) (hJ : H*N < 2^J)
    (k : Mode) (f : ℕ → ℝ) (hg : ∀ n < D, g n = 0) :
    (∑ p ∈ B, log p * ∑ e ∈ range J, k.char (p^(e+1)) *
      pair (D*H*N) f g (p^(e+1))) = contact k (D*H*N) f g := by
  have hR : H*N ≤ D*H*N := by rw [mul_assoc];exact Nat.le_mul_of_pos_left _ hD
  have he := weighted_powers hB hJ hR (fun d => k.char d * pair (D*H*N) f g d)
    fun d hd => by rw [pair_zero hD hg hd,mul_zero]
  simpa only [contact,mul_assoc] using he

def localContact (D H N J p : ℕ) (f : ℕ → ℝ) :=
  log p * ∑ e ∈ range J, D * pair (D*H*N) f f (p^(e+1))

def squares (D H N : ℕ) (f : ℕ → ℝ) := D * pair (D*H*N) f f 1

theorem principal_sum (hD : 0 < D) (hB : Trace.Covers B H N) (hJ : H*N < 2^J)
    (hf : ∀ n < D, f n = 0) :
    (∑ p ∈ B, localContact D H N J p f) = D * contact .principal (D*H*N) f f := by
  rw [← local_sum hD hB hJ .principal f hf,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  simp only [localContact,Mode.char,one_mul,← mul_sum];ring

end ErdosWoods.Comparison.Orders.Null
