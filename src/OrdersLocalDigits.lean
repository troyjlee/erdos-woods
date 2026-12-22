import OrdersTakeBack
import OrdersPrimeChain
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Recovering one residue digit in a low window

We allow an arbitrary finite place, with logarithmic period given by
its residue cardinality. A uniformizer in the number ring only needs to
generate the maximal ideal locally at this place.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter Profile ScaledModel Width
namespace Digits
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X} [L.WindowLaws]

open Residue
variable {δ : 𝓞 K}

omit [L.WindowLaws] in
theorem local_dvd (L : ScaledModel v κ) {c a : 𝓞 K} (ha : a ≠ 0)
    (hc : v.abv (c:K) ≤ v.abv (a:K)) :
    ∀ᶠ j in L.U, L.glob j a ∣ L.glob j c := by
  rw [L.eventually_iff]
  refine Eventually.of_forall fun i => ?_
  have ha' : (a:K) ≠ 0 := by simpa
  let z := L.emb (c:K) / L.emb (a:K)
  have hz : z ∈ (L.lab i).O := by
    apply (L.lab i).mem_O_of_alg
    · unfold z
      rw [map_div₀,L.av_emb,L.av_emb]
      exact (div_le_one (Real.rpow_pos_of_pos (v.abv.pos ha') _)).mpr
        (Real.rpow_le_rpow (v.abv.nonneg _) hc (L.t_pos i).le)
    · have alg (x : 𝓞 K) : IsAlgebraic ℚ (L.emb (x:K)) :=
        (x.property.map (L.emb.toIntAlgHom)).tower_top.isAlgebraic
      unfold z
      rw [div_eq_mul_inv]
      exact (alg c).mul (alg a).inv
  filter_upwards [(L.lab i).eventually_mem_S hz] with j hj
  refine ⟨(L.lab i).red j z,?_⟩
  rw [←L.red_emb,←L.red_emb]
  change (L.lab i).red j (L.emb c) = (L.lab i).red j (L.emb a) * _
  rw [←LocalModel.red_mul _ (L.emb_mem _ i j) hj]
  unfold z
  rw [mul_div_cancel₀ _ ((map_ne_zero L.emb).mpr ha')]

omit [L.WindowLaws] in
theorem val_uniform (h : Uniform v δ) : v.abv (δ:K) = v.step ^ (-(1:ℤ)) := by
  rw [FinPlace.abv_eq_step_zpow_iff,RingOfIntegers.coe_eq_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,h]

omit [L.WindowLaws] in
theorem uniform_ne (h : Uniform v δ) : δ ≠ 0 := by
  intro he
  rw [Uniform,he,map_zero] at h
  exact WithZero.exp_ne_zero h.symm

omit [L.WindowLaws] in
theorem divisible (L : ScaledModel v κ) (h : Uniform v δ) (a : 𝓞 K) :
    ∀ᶠ j in L.U, L.glob j δ ∣ L.glob j (rep v (Res.red v a)) - L.glob j a := by
  simp_rw [←map_sub]
  apply local_dvd _ (uniform_ne h)
  rw [val_uniform h,←Nat.cast_one (R:=ℤ),←FinPlace.mem_pow_iff,pow_one,
    ←Res.red_eq_zero,map_sub,rep_red,sub_self]

#print axioms divisible
end Digits
end ErdosWoods.Comparison.Orders.Tree
