import OrdersCRTStep
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Two ways to spend a rational prime

A simultaneous run at a split place uses every label once. A run
with a single label uses all places over an arbitrary unramified
prime in succession. The nominal log lengths in the two constructions
add to the same multiple of the rational log.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

namespace Sites
variable (S : Sites K p ι)
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))


theorem low_base (L : Low K p) (hp : p.Prime) (i : L.ι) :
    (L.v i).resPrime.val = p := by
  have h := Ideal.pow_le_pow_right (L.pos i) (L.mem i)
  exact ((L.v i).prime_mem_iff p hp).mp (by simpa [Low.prime] using h)

def single (L : Low K p) (hp : p.Prime) (τ : Gal(K/ℚ)) : Sites K p L.ι where
  place := L.v
  label _ := τ
  base := low_base L hp
  unique := (MulAction.injective τ).comp L.inj

theorem unramified (hp : p.Prime) (hu : ¬(p : ℤ) ∣ discr K) (v : FinPlace K)
    (hb : v.resPrime.val = p) : v.e = 1 := by
  subst p
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hu
  exact hun.ramificationIdx_eq_one ⟨v.under_int.symm⟩

theorem simple (L : Low K p) (hp : p.Prime) (hu : ¬(p : ℤ) ∣ discr K) (i : L.ι) :
    L.m i = 1 := by
  have he := unramified hp hu _ (low_base L hp i)
  have h := ((L.v i).mem_pow_iff _ (L.m i)).mp (L.mem i)
  have hab := (L.v i).abv_resPrime
  rw [← (L.v i).step_pow_e,he,pow_one, ← zpow_neg_one, low_base L hp i] at hab
  rw [RingOfIntegers.coe_eq_algebraMap,map_natCast,hab] at h
  have h' := (zpow_right_strictMono₀ (L.v i).one_lt_step).le_iff_le.mp h
  have := L.pos i
  omega

def length (i : ι) := log (Fintype.card (Res (S.place i)))

omit [Fintype ι] in
theorem length_eq (i : ι) : S.length i = (S.place i).f * log p := by
  rw [length,Res.card, FinPlace.absNorm_eq,S.base,Nat.cast_pow,log_pow]

omit [Fintype ι] in
theorem lower (i : ι) : log 2 ≤ S.length i := by
  rw [length]
  exact log_le_log (by positivity) (by exact_mod_cast (show 2 ≤ Fintype.card (Res (S.place i)) from Fintype.one_lt_card))

theorem single_length (L : Low K p) (hp : p.Prime)
    (hu : ¬(p : ℤ) ∣ discr K) (τ : Gal(K/ℚ)) :
    ∑ i, (single L hp τ).length i = finrank ℚ K * log p := by
  simpa only [length,single,Low.k, simple L hp hu,pow_one,Nat.cast_prod,
    Nat.cast_pow,log_pow,log_prod (f:=fun i => (Fintype.card (L.k i):ℝ))
      (fun _ _ => by positivity)] using!
    congrArg (fun x : ℕ => log x) L.prod_card

/-- At a place whose conjugates are all distinct. -/
def simultaneous (v : FinPlace K) (h : Function.Injective (fun τ : Gal(K/ℚ) => τ • v)) :
    Sites K v.resPrime.val Gal(K/ℚ) where
  place _ := v
  label := id
  base _ := rfl
  unique := h

theorem simultaneous_length [IsGalois ℚ K] (v : FinPlace K)
    (h : Function.Injective (fun τ : Gal(K/ℚ) => τ • v)) (hf : v.f = 1) :
    ∑ i, (simultaneous v h).length i = finrank ℚ K * log v.resPrime.val := by
  simp only [length_eq, simultaneous,hf,Nat.cast_one,one_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

#print axioms single_length
#print axioms simultaneous_length
end Sites
end ErdosWoods.Comparison.Orders.Tree
