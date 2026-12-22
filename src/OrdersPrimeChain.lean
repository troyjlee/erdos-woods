import OrdersResidueDigit

/-!
# Simultaneous ramified alphabets over number rings
-/

set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open scoped Classical
open NumberField IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Width
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {N b n : ℕ} {δ : 𝓞 K}

def rep (v : FinPlace K) (x : Res v) : 𝓞 K :=
  if x = 0 then 0 else (Res.red_surjective v x).choose

theorem rep_red (v : FinPlace K) (x : Res v) : Res.red v (rep v x) = x := by
  unfold rep
  split
  · subst x
    exact map_zero _
  · exact (Res.red_surjective v x).choose_spec

def Uniform.base (h : Uniform v δ) (hN : 0 < N) : Digit (Ring v N) (Res v) N where
  pi := reduce v N δ
  red := Ideal.Quotient.factor (show v.asIdeal^N ≤ v.asIdeal by
    simpa using (Ideal.pow_le_pow_right hN : v.asIdeal^N ≤ v.asIdeal^1))
  lift x := reduce v N (rep v x)
  lift_zero := by simp [rep]
  section_eq x := rep_red v x
  kernel z := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (Res.red_eq_zero v).trans (h.kernel hN).symm
  zero := by rw [←map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (h.mem _)
  live := by
    rw [←map_pow,Ne,Ideal.Quotient.eq_zero_iff_mem]
    simpa [Nat.sub_add_cancel hN] using h.out (N-1)

theorem Uniform.lower (h : Uniform v δ) (hN : 0 < N)
    {n : ℕ} (hne : n ≤ N) {x : 𝓞 K} (hd : (h.base hN).pi^n ∣ reduce v N x) :
    x ∈ v.asIdeal^n := by
  obtain ⟨t,hx⟩ := hd
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective t
  change reduce v N x = reduce v N δ ^ n * reduce v N y at hx
  rw [← map_pow,← map_mul,Ideal.Quotient.eq] at hx
  exact ((v.asIdeal^n).sub_mem_iff_left ((v.asIdeal^n).mul_mem_right y (h.mem n))).mp
    (Ideal.pow_le_pow_right hne hx)

def Uniform.ramified (h : Uniform v δ) (hb : 0 < b) (hn : 0 < n) :=
  ((h.base hn).ramify hb).truncate hn (Nat.le_mul_of_pos_left _ hb)

def Uniform.project (h : Uniform v δ) (hb : 0 < b) (hn : 0 < n) :=
  (h.base hn).coefficient (reduce v n) hb n

theorem Uniform.correct (h : Uniform v δ) (hb : 0 < b) (hn : 0 < n) :
    Circuit.Correct (h.project hb hn) (Digit.twist δ) :=
  (h.base hn).multiply_rule (reduce v n) rfl hb n

theorem Uniform.readback (h : Uniform v δ) (hb : 0 < b) (hn : 0 < n) {t r : ℕ}
    (hl : b*t+r ≤ n) (x y : Fin b → 𝓞 K)
    (he : ∀ j < b*t+r,
      (h.ramified hb hn).readDigit (∑ i, h.project hb hn i (x i)) j =
      (h.ramified hb hn).readDigit (∑ i, h.project hb hn i (y i)) j) (i : Fin b) :
    x i - y i ∈ v.asIdeal ^ (t + if i.val<r then 1 else 0) := by
  unfold Uniform.project at he
  simp only [Digit.rows] at he
  have hd := (h.base hn).decode hb hn (Nat.le_mul_of_pos_left _ hb) hl
    (reduce v n ∘ x) (reduce v n ∘ y) he i
  apply h.lower hn
  · have := Nat.le_mul_of_pos_left t hb
    split <;> omega
  · rw [map_sub]; exact hd

#print axioms Uniform.readback
end ErdosWoods.Comparison.Orders.Tree.Residue
