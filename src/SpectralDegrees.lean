import SpectralTransfer

/-!
# Compatible integer degrees, clipping rounds and step sizes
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

omit [IsGalois ℚ E] in
theorem degree_exists {n C k K : ℕ} (hn : ∃ u : ℕ, n = 2^u)
    (hc : ∃ u : ℕ, C = 2^u) (hk : 1 ≤ k) (hK : 0 < K)
    {g : ℕ → Prop} (h : ∀ᶠ m in atTop, g m) :
    ∃ m p d : ℕ, 0 < m ∧ K ≤ m ∧ m = n*p ∧ g m ∧
      2*(m*C) ≤ K*d ∧ K*d ≤ 2*(m*C)+K ∧
      ∃ l : ℕ, m*C = (2^k-1)*2^l := by
  obtain ⟨u,rfl⟩ := hn
  obtain ⟨v,rfl⟩ := hc
  obtain ⟨w,hw⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop K))
  let p := (2^k-1) * 2^w
  let m := 2^u * p
  have hk' : 2 ≤ (2:ℕ)^k := by
    simpa using (Nat.pow_le_pow_right (show 0 < 2 by decide) hk)
  have hw' : w ≤ m := by
    refine Nat.lt_two_pow_self.le.trans ?_
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < (2:ℕ)^k-1)).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^u))
  obtain ⟨hg,h₀⟩ := hw m hw'
  let a := 2*(m*2^v)
  exact ⟨m,p,a/K+1,hK.trans_le h₀,h₀,rfl,hg,(Nat.lt_mul_div_succ a hK).le,
    by rw [Nat.mul_add,Nat.mul_one]; exact Nat.add_le_add (Nat.mul_div_le a K) le_rfl,
    u+w+v,by unfold m p; rw [pow_add,pow_add];ring⟩

omit [IsGalois ℚ E] in
theorem cap_exists :
    ∃ C : ℕ, (∃ u : ℕ, C = 2^u) ∧ ∀ m, ∀ i : A.Label,
      2*m*t i.2 + A.main i*m ≤ m*C := by
  let f (i : A.Label) := 2*t i.2 + A.main i
  let v := univ.sup f
  refine ⟨2^v,⟨v,rfl⟩,fun m i => ?_⟩
  have h : f i ≤ v := le_sup (f:=f) (mem_univ i)
  refine le_trans (b:=m*f i) (le_of_eq ?_) (Nat.mul_le_mul_left _ (h.trans Nat.lt_two_pow_self.le))
  unfold f
  ring

theorem clip_exists (s : Size) (he : 0 < ε) :
    ∃ n : ℕ, (∃ u : ℕ, n = 2^u) ∧ clipError r s n ≤ ε := by
  have hh : Tendsto (fun n : ℕ => clipError r s n) atTop (𝓝 0) := by
    unfold clipError
    have hh' : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact le_self_pow₀ (by exact_mod_cast hn) (by decide)
    exact hh'.const_div_atTop _
  obtain ⟨w,hw⟩ := eventually_atTop.mp (hh.eventually (gt_mem_nhds he))
  exact ⟨2^w,⟨w,rfl⟩,(hw _ Nat.lt_two_pow_self.le).le⟩

#print axioms degree_exists
#print axioms clip_exists
end ErdosWoods.Comparison.Orders.Radicals
