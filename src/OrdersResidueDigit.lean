import OrdersDigitTable
import OAI.NumberTheory.Beal.Width.Low

/-!
# Chain-ring digits over a prime-power quotient

The distinguished element may generate the uniformizer ideal only
locally. Simultaneous uniformizers are therefore admissible without
a global principality assumption.
-/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open scoped Classical
open NumberField IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Width
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {N b n : ℕ} {δ : 𝓞 K}

abbrev Ring (v : FinPlace K) (N : ℕ) := 𝓞 K ⧸ v.asIdeal ^ N

abbrev reduce (v : FinPlace K) (N : ℕ) : 𝓞 K →+* Ring v N :=
  Ideal.Quotient.mk _

def Uniform (v : FinPlace K) (δ : 𝓞 K) : Prop :=
  v.intValuation δ = WithZero.exp (-1)

theorem Uniform.pow (h : Uniform v δ) (n : ℕ) :
    v.intValuation (δ ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [map_pow,h]
  simp

theorem Uniform.mem (h : Uniform v δ) (n : ℕ) :
    δ^n ∈ v.asIdeal^n := (v.intValuation_le_pow_iff_mem _ _).mp (h.pow n).le

theorem Uniform.out (h : Uniform v δ) (n : ℕ) :
    δ^n ∉ v.asIdeal^(n+1) := by
  rw [←v.intValuation_le_pow_iff_mem,h.pow n]
  exact not_le_of_gt (WithZero.exp_lt_exp.mpr (by omega))

theorem Uniform.belongs (h : Uniform v δ) : δ ∈ v.asIdeal := by simpa using h.mem 1

theorem Uniform.generate (h : Uniform v δ) (N : ℕ) :
    v.asIdeal ≤ v.asIdeal^N ⊔ Ideal.span {δ} := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((v.asIdeal.span_singleton_le_iff_mem).mpr h.belongs)
  have hmax : v.asIdeal ⊔ J = ⊤ := by
    by_contra hn
    have he := v.isMaximal.eq_of_le hn le_sup_left
    have hj : J ≤ v.asIdeal := he.symm ▸ le_sup_right
    have h₀ : Ideal.span {δ} ≤ v.asIdeal^2 := by
      rw [hJ,sq]
      exact Ideal.mul_mono le_rfl hj
    exact h.out 1 (by simpa using h₀ (Ideal.mem_span_singleton_self _))
  calc
    v.asIdeal = v.asIdeal * (v.asIdeal^N ⊔ J) := by rw [Ideal.pow_sup_eq_top hmax]; simp
    _ ≤ _ := by
      rw [Ideal.mul_sup,←hJ]
      exact sup_le_sup_right Ideal.mul_le_right _

theorem Uniform.kernel (h : Uniform v δ) {x : 𝓞 K} (hN : 0 < N) :
    reduce v N δ ∣ reduce v N x ↔ x ∈ v.asIdeal := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [←map_mul,Ideal.Quotient.eq] at hz
    have hl : v.asIdeal^N ≤ v.asIdeal := by simpa using
      (Ideal.pow_le_pow_right hN : v.asIdeal^N ≤ v.asIdeal^1)
    exact (v.asIdeal.sub_mem_iff_left (v.asIdeal.mul_mem_right t h.belongs)).mp (hl hz)
  · intro hx
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (h.generate N hx)
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨reduce v N w,?_⟩
    rw [←map_mul,Ideal.Quotient.eq,←he,add_sub_cancel_right]
    exact hy

end ErdosWoods.Comparison.Orders.Tree.Residue
