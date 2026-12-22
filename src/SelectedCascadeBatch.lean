import SelectedCascadeDeform

/-!
# Empirical norm bound for jointly deformed outputs

The support count from OpenAI's `Gauss.BatchArch` depends only
on the original input and output alphabets. Here it applies to
an arbitrary coupling of the coordinates at infinity.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter Topology

variable {K A ν X J : Type} [Field K] [NumberField K] [Field A] [Fintype X] [Nonempty X]
  {i : K →+* A} {S : Gauss.System i} {T : Trial A ν X} {n : ℕ}
namespace Deform

variable {Q : Deform K T} {U : Finset (Fin n → X)}

def project (Q : Deform K T) (R : Rows X) (r : ℝ) (U : Finset (Fin n → X))
    (v : InfinitePlace K) : (T.batchTape R r U).idx → MvPolynomial (Option ν) A :=
  Q.batch R r U v

theorem axes (T : Trial A ν X) (n : ℕ) :
    (Nat.card ((Fin n → X) × (Fin n → T.gears.idx)):ℝ) = exp (n*T.dim) := by
  let (s : T.S) := Fintype.ofFinite (T.idx s)
  change (Nat.card ((Fin n → X) × (Fin n → ∀ s, T.idx s)):ℝ) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_pi,Fintype.card_fin,Trial.dim,exp_nat_mul,exp_add,exp_sum,mul_pow]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  simp_rw [Nat.card_eq_fintype_card,exp_log (by positivity : (0:ℝ) < Fintype.card X),
    exp_log (h _)]
  push_cast
  rfl

omit [NumberField K] in
theorem block_bound (Q : Deform K T) (R : Rows X) (r : ℝ)
    [Fintype (T.batchTape R r U).idx] (v : InfinitePlace K)
    (τ : A →+* ℂ) (z : Option ν → ℂ) {ε : ℝ} (hu : Trial.Typical U ε)
    {b : X → ℝ} (hb : ∀ x, 0 ≤ b x)
    (he : ∀ x j, ‖MvPolynomial.eval₂Hom τ z (Q.entry v x j)‖ ≤ exp (b x)) :
    anorm τ z (Q.project R r U v) ≤ exp (n*T.dim + n*(1+ε)*(𝔼 x, b x)) := by
  let := Fintype.ofFinite T.gears.idx
  let enc (p : U × (Fin n → T.gears.idx)) : (T.batchTape R r U).idx :=
    fun j => ((T.listen R r).encode (p.1.val j),p.2 j)
  let D := univ.image enc
  have hD : D.card ≤ Nat.card ((Fin n → X) × (Fin n → T.gears.idx)) := by
    refine Finset.card_image_le.trans ?_
    rw [card_univ,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun z => (z.1.val,z.2))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) h.2)
  have hv (a) (_ : a ∈ univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom τ z (Q.project R r U v a)‖ = 0 := by
    have he : Q.project R r U v a = 0 := by
      by_contra h
      obtain ⟨w,hw,e⟩ := Fam.total_batch_ne (V:=T.listen R r) (Q.gears v) a h
      exact ha (mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),mem_univ _,
        funext fun j => Prod.ext (e j) rfl⟩)
    simp [he]
  rw [anorm,← sum_subset (subset_univ D) hv,exp_add,← axes]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨w,q⟩,_,rfl⟩ := mem_image.mp ha
  have hit : Q.project R r U v (enc (w,q)) = ∏ j, Q.entry v (w.val j) (q j) :=
    Fam.total_batch_encode (Q.gears v) (T.listen_sep R r) w.val w.property q
  rw [hit,map_prod,norm_prod]
  apply (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => he (w.val j) (q j))).trans
  rw [← exp_sum,exp_le_exp,expect_eq_sum_div_card,card_univ,← Nat.card_eq_fintype_card]
  exact hu _ w.property b hb

variable [Fintype J] {d : Shift K ν} {M : (K →+* ℂ) → ℝ} {a : J → Twist A ν}

def Costed (Q : Deform K T) (i : K →+* A) (d : Shift K ν)
    (M : (K →+* ℂ) → ℝ) (a : J → Twist A ν) : Prop :=
  ∀ (τ : A →+* ℂ) (z : Option ν → ℂ),
    (∀ j, ‖z j‖ = exp (d.radius (τ.comp i) j)) →
    ∃ b : J → X → ℝ, (∀ j x, 0 ≤ b j x) ∧
      (∀ j x k, ‖MvPolynomial.eval₂Hom τ ((a j).lift.rotate τ z)
        (Q.entry (InfinitePlace.mk (τ.comp i)) x k)‖ ≤ exp (b j x)) ∧
      (𝔼 j, 𝔼 x, b j x) ≤ M (τ.comp i)

theorem Costed.rotate (hc : Q.Costed i d M a)
    {ε : ℝ} (he : 0 < ε) (hu : Trial.Typical U ε)
    (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r U).idx] :
    d.Rotated i (Q.project R r U) (fun σ => n*((1+ε) * M σ + T.dim)) a := by
  intro τ z hz
  obtain ⟨b,hb,hx,hc'⟩ := hc τ z hz
  apply (prod_le_prod₀ (fun _ _ => anorm_nonneg ..) (fun j _ =>
    Q.block_bound R r _ _ _ hu (hb j) (hx j))).trans
  rw [← exp_sum,exp_le_exp,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← card_mul_expect,card_univ]
  grw [hc']
  exact le_of_eq (by ring)

end Deform
end ErdosWoods.Comparison.Orders.Cascade
