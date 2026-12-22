import SpectralSelectedCost

/-!
# A lower bound on the mean forward reading of the common sweep

The same candidate must work for all prefixes. All six functions below are already
averaged over the prefix exponent. The discount appears twice in both estimates.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open Finset
open scoped BigOperators
variable {χ : Type} [Fintype χ] [Nonempty χ] {N H v y σ τ err forward : ℝ}
    {out mid high full back credit : χ → ℝ}

def Balanced (N v y σ : ℝ) (out mid high full back credit : χ → ℝ) :=
  2 * (𝔼 c, (mid c + high c - (y * (N*v + σ) - 𝔼 d, credit d))) ≤
    𝔼 c, (out c + full c + back c)

def costError (y σ τ err : ℝ) := 6*τ + 2*y*σ + err

theorem Balanced.average (hb : Balanced N v y σ out mid high full back credit)
    (hm : ∀ c, H/2*N*v - τ ≤ mid c)
    (hh : ∀ c, (H/2+y)*N*v - τ ≤ high c)
    (hf : ∀ c, full c ≤ H*N*v + τ)
    (hr : ∀ c, forward + back c ≤ H*N*v + 2*credit c + err + τ) :
    forward - costError y σ τ err ≤ 𝔼 c, out c := by
  have he := expect_le_expect (s:=univ) (fun c _ => hm c)
  have ht := expect_le_expect (s:=univ) (fun c _ => hh c)
  have hx := expect_le_expect (s:=univ) (fun c _ => hf c)
  have hr' := expect_le_expect (s:=univ) (fun c _ => hr c)
  simp only [Balanced,expect_add_distrib,expect_sub_distrib,
    expect_const univ_nonempty,←Finset.mul_expect] at he ht hx hr' hb
  unfold costError
  linarith only [he,ht,hx,hr',hb]

theorem Balanced.select (hb : Balanced N v y σ out mid high full back credit)
    (hm : ∀ c, H/2*N*v - τ ≤ mid c)
    (hh : ∀ c, (H/2+y)*N*v - τ ≤ high c)
    (hf : ∀ c, full c ≤ H*N*v + τ)
    (hr : ∀ c, forward + back c ≤ H*N*v + 2*credit c + err + τ) :
    ∃ c, forward - costError y σ τ err ≤ out c := by
  obtain ⟨c,_,hc⟩ := exists_le_of_le_expect univ_nonempty (hb.average hm hh hf hr)
  exact ⟨c,hc⟩

theorem Balanced.mean {J : Type} [Fintype J] [Nonempty J]
    {width : J → ℝ} {o m h f b : χ → J → ℝ}
    (hb : ∀ j, Balanced N (width j) y σ (fun c => o c j) (fun c => m c j)
      (fun c => h c j) (fun c => f c j) (fun c => b c j) credit) :
    Balanced N (𝔼 j, width j) y σ (fun c => 𝔼 j, o c j) (fun c => 𝔼 j, m c j)
      (fun c => 𝔼 j, h c j) (fun c => 𝔼 j, f c j) (fun c => 𝔼 j, b c j) credit := by
  unfold Balanced at *
  have he := expect_le_expect (s:=univ) (fun j _ => hb j)
  simp only [expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,
    ←Finset.mul_expect] at he ⊢
  simp_rw [expect_comm (ι:=J)] at he
  exact he

#print axioms Balanced.average
#print axioms Balanced.select
#print axioms Balanced.mean

end ErdosWoods.Comparison.Orders.Tree.Polar
