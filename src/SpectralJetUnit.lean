import SpectralJetReading

/-!
# Every small nonzero determinant is cancellable in the jet frame
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep (see)
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {X : Type} [Fintype X] [Nonempty X] {E : Env X} {I : Sector}
  {t a d h : ℝ} {g : Band} {W : World L.series} {r : X → 𝓞 K}
  (T : Frame L.series P b) (s : Jets.Slot v.resPrime K) (j : ℕ)

def CanCancel (T : Frame L.series P b) (z : 𝓞 K) :=
  ∃ d : 𝓞 K, ∀ i, T.global i d * T.global i z = 1

theorem cancel_of_norm {z : 𝓞 K} (hne : z ≠ 0)
    (hn : |(Algebra.norm ℤ z:ℝ)| < v.resPrime.val) : CanCancel T z := by
  let n := (Algebra.norm ℤ z).natAbs
  have hp : n < v.resPrime.val := by
    exact_mod_cast (show (n:ℝ) < v.resPrime.val by simpa [n] using hn)
  have hc : n.Coprime v.resPrime.val :=
    (v.resPrime.property.coprime_iff_not_dvd.mpr fun he =>
      hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hne)) he)).symm
  have hd : z ∣ (n:𝓞 K) := by
    rw [← Ideal.mem_span_singleton]
    simpa only [Ideal.absNorm_span_singleton,n] using
      Ideal.absNorm_mem (Ideal.span {z})
  obtain ⟨e,he⟩ := hd
  obtain ⟨a,ha⟩ := Sweep.invert (T:=T) hc
  refine ⟨a*e,fun i => ?_⟩
  rw [←map_mul,show a*e*z = a*(z*e) by ring,←he,map_mul,ha]

theorem cancel_short {G : ℝ} (hp : G^6 < Real.log v.resPrime.val)
    {z : 𝓞 K} (hne : z ≠ 0) (h : |(Algebra.norm ℤ z:ℝ)| < Real.exp (G^6)) :
    CanCancel T z :=
  cancel_of_norm T hne (h.trans ((Real.exp_lt_exp.mpr hp).trans_eq
    (Real.exp_log (by exact_mod_cast v.resPrime.property.pos))))

#print axioms cancel_short

end ErdosWoods.Comparison.Orders.Tree.Polar
