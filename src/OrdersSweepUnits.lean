import OrdersSweepSubtract

/-!
# Small algebraic pivots are units at the auxiliary prime
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField


open OAI.NumberTheory.Transcendence.Arith Filter
open Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K}
variable {T : Frame L.series P b} {I : Sector} {W : World L.series}
variable {m j : ℕ} {t h : ℝ}
variable {r z : W.Val (fun _ => 𝓞 K)}

variable [IsGalois ℚ K] {d : 𝓞 K}

theorem divides (d : 𝓞 K) : d ∣ (Algebra.norm ℤ d:𝓞 K) := by
  have he : (Algebra.norm ℤ d:𝓞 K) = ∏ σ : Gal(K/ℚ), σ • d := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
    rw [map_intCast,map_prod,←map_intCast (algebraMap ℚ K),Algebra.coe_norm_int,
      Algebra.norm_eq_prod_automorphisms ℚ]
    exact Finset.prod_congr rfl fun σ _ => rfl
  rw [he]
  simpa only [one_smul] using
    Finset.dvd_prod_of_mem (fun σ : Gal(K/ℚ) => σ • d) (Finset.mem_univ 1)

theorem cofactor (hd : d ≠ 0) (h : |(Algebra.norm ℤ d : ℝ)| < v.resPrime.val) :
    IsCoprime d (v.resPrime.val:𝓞 K) := by
  have hp := v.resPrime.property
  have hn : Algebra.norm ℤ d ≠ 0 := Algebra.norm_ne_zero_iff.mpr hd
  have hw : (Algebra.norm ℤ d).natAbs < v.resPrime.val := by
    rw [← Nat.cast_lt (α:=ℝ),Nat.cast_natAbs,Int.cast_abs]
    exact h
  have hu := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Int.natAbs_pos.mpr hn) hw)).symm
  have hi : IsCoprime (Algebra.norm ℤ d) v.resPrime.val :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hu)
  exact IsCoprime.of_isCoprime_of_dvd_left (by
    simpa using hi.map (Int.castRingHom (𝓞 K))) (divides d)

theorem recoverPivot {A : BProbe L.series I T.X}
    (hd : d ≠ 0) (h : |(Algebra.norm ℤ d : ℝ)| < v.resPrime.val)
    (ha : A.Stable)
    (hr : W.Supplies (.full I) A (T.push W (d • r))) :
    W.Supplies (.full I) A (T.push W r) := by
  obtain ⟨w,e,hw⟩ := (cofactor hd h).pow_right (n:=b.n)
  have hh (i) : T.global i w * T.global i d = 1 := by
    have hn : T.global i ((v.resPrime.val:𝓞 K)^b.n) = 0 := by
      rw [←Nat.cast_pow,Frame.global,RingHom.comp_apply,modO_eq_zero.mpr dvd_rfl,map_zero]
    simpa only [map_add,map_mul,map_one,hn,mul_zero,add_zero] using congrArg (T.global i) hw
  have H : T.push W r = fun i ω => T.global i w * T.push W (d • r) i ω := by
    rw [T.push_smul]
    exact funext fun i => funext fun ω => by rw [← mul_assoc,hh i,one_mul]
  rw [H]
  exact hr.mul_const ha (fun i => T.global i w)

#print axioms recoverPivot
end ErdosWoods.Comparison.Orders.Tree.Sweep
