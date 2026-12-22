import SpectralAtLayout

/-!
# Choose all parameters and pass to the fixed row inequality

First fix the core, the number of clipping rounds and the baseline
cap. The catalogue and the dyadic splitting are chosen next. Only then
do we choose the truncation, degree, prime set and panel samples.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

open Settings Settings.Presentation

variable {ε : ℝ} {p : ℕ}

theorem choose_grid (hy : Row.Ready y s.cut) (he : 0 < ε)
    (small : r.ScalarBounds s) (raw : r.Transfer s) :
    ∃ S, Prices.primes s y ⊆ S ∧ (∀ p ∈ S, Nat.Prime p) ∧ r.gap s S ≤ 30*ε := by
  obtain ⟨l,core,u,_,rat,carries,narrow,en,charge⟩ := Null.core_ready s he
  obtain ⟨n,hn,hclip⟩ := r.clip_exists s he
  obtain ⟨C,hc,hcap⟩ := cap_exists core u
  have hn' : 0 < n := by obtain ⟨w,rfl⟩ := hn; positivity
  have hc' : 0 < C := by obtain ⟨w,rfl⟩ := hc; positivity
  let c := widthFactor E core C n
  let η := ε / (|c|+1)
  have hη : 0 < η := by unfold η; positivity
  have hw : c * η ≤ ε := by
    calc
      _ ≤ (|c|+1) * η :=
        mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) hη.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have hx := core.domain.hi_pos
  obtain ⟨B,hB⟩ := Null.catalogue core rat
    (show core.domain.hi ≤ 4*core.domain.hi by linarith) hη
  obtain ⟨D,H,hD,hr,hH,plan⟩ := B.lattice core rat (2*core.domain.hi)
  obtain ⟨K,hK,k,hk,hs⟩ := small core u B C n D H _ _ ε he hc' hn' narrow en rat
    hB hD hr hH.le plan
  have large := plan.larger hD hr (by linarith : core.domain.hi ≤ H) carries en C he
  obtain ⟨N,split,F,o,ht,en',hfee⟩ := (hs.and large).exists
  refine r.at_layout hy he raw en hcap hn hc hk hK le_rfl hη.le hB hclip hw o ht en' ?_ split
  intro S hS
  linarith only [(abs_lt.mp charge).2,(abs_lt.mp (hfee S hS)).2]

theorem equation_of_transfer (hy : Row.Ready y s.cut)
    (small : r.ScalarBounds s) (raw : r.Transfer s) :
    r.EquationFour s (Prices.primes s y) (Local.reading j (Row.ratio y j)) := by
  refine r.gap_close hy (fun δ hd => ?_)
  obtain ⟨S,hS,hp,h⟩ := r.choose_grid hy (show 0 < δ/30 by positivity) small raw
  exact ⟨S,hS,hp,by linarith only [h]⟩

#print axioms equation_of_transfer
end ErdosWoods.Comparison.Orders.Radicals
