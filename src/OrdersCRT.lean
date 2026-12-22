import OrdersC4
import OrdersPrimeChain
import OAI.NumberTheory.Beal.Residue.Norm

/-!
# Conjugated residue coordinates over one rational prime

Lift simultaneous residue digits to the standard box modulo p. The
ideals over p need not be principal. Both the simultaneous use of
different labels at one place and the successive use of different
places for one label are included.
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


structure Sites (K : Type) [Field K] [NumberField K] (p : ℕ) (ι : Type) where
  place : ι → FinPlace K
  label : ι → Gal(K/ℚ)
  base (i : ι) : (place i).resPrime.val = p
  unique : Function.Injective (fun i => label i • place i)

namespace Sites
variable (S : Sites K p ι)

def coord (i : ι) (x : 𝓞 K) := Res.red (S.place i) ((S.label i)⁻¹ • x)

def ideal (i : ι) := (S.label i • S.place i).asIdeal

omit [Fintype ι] in
theorem agree (i : ι) (x y : 𝓞 K) :
    S.coord i x = S.coord i y ↔ x - y ∈ S.ideal i := by
  rw [←sub_eq_zero,coord,coord,←map_sub,←smul_sub,Res.red_eq_zero]
  rfl

omit [Fintype ι] in
theorem cast_mem (i : ι) : (p : 𝓞 K) ∈ S.ideal i :=
  ((S.label i • S.place i).natCast_mem p).mpr (by rw [FinPlace.resPrime_smul,S.base])

omit [Fintype ι] in
theorem coprime {i j : ι} (h : i ≠ j) : IsCoprime (S.ideal i) (S.ideal j) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  apply Ideal.IsMaximal.coprime_of_ne
  · unfold ideal; infer_instance
  · unfold ideal; infer_instance
  exact fun he => h (S.unique (IsDedekindDomain.HeightOneSpectrum.ext he))

theorem exists_lift (x : ∀ i, Res (S.place i)) :
    ∃ y : 𝓞 K, ∀ i, S.coord i y = x i := by
  let z (i : ι) : 𝓞 K := S.label i • (Res.red_surjective (S.place i) (x i)).choose
  obtain ⟨y,hy⟩ := Ideal.pi_quotient_surjective (I:=S.ideal) (fun _ _ => S.coprime)
    (fun i => Ideal.Quotient.mk (S.ideal i) (z i))
  refine ⟨y,fun i => ?_⟩
  trans S.coord i (z i)
  · rw [S.agree,←Ideal.Quotient.eq_zero_iff_mem, map_sub,sub_eq_zero]
    exact hy i
  · dsimp only [coord,z]
    rw [inv_smul_smul]
    exact (Res.red_surjective (S.place i) (x i)).choose_spec

variable [NeZero p] {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

def lift (x : ∀ i, Res (S.place i)) : 𝓞 K :=
  ModO.rep β (modO p (S.exists_lift x).choose)

omit [NeZero p] in
theorem reduce (x : ∀ i, Res (S.place i)) (i : ι) :
    S.coord i (S.lift β x) = x i := by
  trans S.coord i (S.exists_lift x).choose
  · rw [S.agree]
    have h : (p : 𝓞 K) ∣ S.lift β x - (S.exists_lift x).choose := by
      rw [← modO_eq_zero, map_sub, lift, ModO.modO_rep, sub_self]
    exact Ideal.mem_of_dvd _ h (S.cast_mem i)
  exact (S.exists_lift x).choose_spec i

theorem size (x : ∀ i, Res (S.place i)) (σ : K →+* ℂ) :
    ‖σ (S.lift β x)‖ ≤ ModO.repConstant β * p :=
  ModO.norm_rep_le β _ _

#print axioms reduce
end Sites
end ErdosWoods.Comparison.Orders.Tree
