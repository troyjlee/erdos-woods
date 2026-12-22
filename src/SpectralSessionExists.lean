import SpectralDepthChoice

/-!
# One sequence of depths works throughout the refinement
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
variable (t₀ : Index P.plan.process.grade → ℝ) {u : ℝ} (hu : 0 ≤ u) (c : 𝓞 E)

local notation "main₀" => Index.main P.plan.process.grade
local notation "scalar₀" => Index.scalar P.plan.process.grade
local notation "x₀" => (sample Ω:ℝ)
local notation "q₀" => Row.ratio y j
variable (hΩ : (sample Ω:ℝ) ∈ Set.Ico (1:ℝ) v.resPrime.val) (h : F.Enough (V.trace F))

variable {W : ℝ} {x x' : ℝ}

namespace StageBudget
variable {P c t₀} (R : P.StageBudget v D c W)
    (ht : Depths W t₀) (h₀ : 1 < u) (h₂ : u ≤ 2)
    (hr : (sample Ω:ℝ)/Ω.lo ≤ u)
include R

include h₂ in
theorem move_le (i : Index P.plan.process.grade) : u * P.bias v i ≤ W :=
  (mul_le_mul_of_nonneg_right h₂ (P.bias_nonneg i)).trans (R.bias i)

include h₂ ht in
theorem before (i : Index P.plan.process.grade) (k : Rows (P.Dimensions i)) :
    0 ≤ t₀ i + (P.localFlags hu v i).weight k := by
  have hl := P.depth_floor (v:=v) hu i k
  linarith only [hl,R.move_le h₂ i,ht.floor i]

include ht h₀ h₂ hΩ h hr in
theorem height (hl : 1 ≤ Ω.lo) (hb : P.Starts b₀ Ω t₀ u)
    (i : Index P.plan.process.grade) :
    (P.stages L₀ b₀ i).cost (P.Dimensions i) c ≤ Ω.lo * (W * (1+t₀ i)) := by
  obtain ⟨hc,hm⟩ := R.cap _ hΩ i
  have hW := zero_le_one.trans R.pos
  have hp := (P.starts_upper b₀ t₀ h₀ hr
    (fun i => (R.move_le h₂ i).trans (ht.floor i)) hb i).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (zero_lt_one.trans h₀).le
      (P.bias_nonneg _))) Ω.pos.le)
  refine (P.stage_cap L₀ b₀ c hΩ h i).trans ?_
  have hh := mul_le_mul_of_nonneg_right hl hW
  have hm₀ : 0 ≤ P.massAt v i x₀ := Nat.cast_nonneg _
  refine le_trans (add_le_add (hc.trans (by simpa only [one_mul] using hh))
    (mul_le_mul_of_nonneg_left hp hm₀)) ?_
  have he := mul_le_mul_of_nonneg_right hm (mul_nonneg Ω.pos.le (hW.trans (ht.floor i)))
  linarith only [he]

include ht h₀ h₂ h hr in
theorem session (hy : Row.Ready y s.cut) (hB : Ω ≤ Haar.base v.resPrime) :
    Nonempty (P.Session v D Ω hu t₀ c) := by
  have hl : 1 ≤ Ω.lo := (hB Ω.lo_mem).1
  have hx : x₀ ∈ Set.Ico (1:ℝ) v.resPrime.val := hB (Haar.sample_mem Ω)
  have hW := zero_le_one.trans R.pos
  have hbias := fun i => (R.move_le h₂ i).trans (ht.floor i)
  obtain ⟨L⟩ := r.sampled v D Ω hy hx
  obtain ⟨b,hb⟩ := P.choose_starts t₀ h₀ hx.1 hbias D
  refine ⟨L,b,fun i => W * (1+t₀ i),?_,?_,?_,?_,?_,?_⟩
  · exact fun i => mul_nonneg hW (add_nonneg zero_le_one (hW.trans (ht.floor i)))
  · exact R.height (L₀:=L) (b₀:=b) (hΩ:=hx) (h:=h) ht h₀ h₂ hr hl hb
  · intro i k hki
    have hg := ht.gap k.1 i hki
    have hf := P.depth_floor (v:=v) hu k.1 k.2
    linarith only [hg,hf,R.move_le h₂ k.1]
  · exact fun k => R.before hu ht h₂ k.1 k.2
  · exact P.stage_taps L b t₀ hu h₀ hr hbias hb
  · exact P.stage_intake L b t₀ hb hx.1 h

#print axioms session

end StageBudget

include h in
theorem prepare_sessions (hy : Row.Ready y s.cut) (S : Finset ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ t₀, Depths W t₀ → ∀ᶠ w : ℕ in atTop,
      ∀ v ∈ points E S, ∀ Ω ∈ (F.refineAt q₀ v w).parts,
        Nonempty (P.Session v (r.paired v) Ω (zero_le_one.trans (tol_scale w)) t₀ c) := by
  have hW := (points E S).eventually_all.mpr
    (fun v _ => P.eventually_budget c v (r.paired v))
  filter_upwards [hW] with W hw
  intro t₀ ht
  filter_upwards [Haar.tol_limit.eventually (gt_mem_nhds zero_lt_one)] with w hh
  intro v hv Ω hΩ
  have hp : 1 < 1 + Haar.tol w := lt_add_of_pos_right _ (Haar.tol_pos _)
  have h₂ : 1 + Haar.tol w ≤ 2 := by linarith only [show Haar.tol w < 1 from hh]
  exact (hw v hv).session (zero_le_one.trans (tol_scale w)) h ht hp h₂
    (F.refine_ratio q₀ v w hΩ) hy ((F.refineAt q₀ v w).under Ω hΩ)

#print axioms prepare_sessions


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
