import Three.Volume.Profile
import Three.Simplex.Content

/-! # The simplex window and its two three-unit error margins -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
open MeasureTheory
noncomputable section
namespace ErdosWoods.Three.Simplex
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (v080436 w478944)
open w357961.w560388.w846893 (v973332)
open Volume.Two

variable {B : Type} [Fintype B]

def zone (P : w478944) (c : ℝ) (h : B → ℝ) : Set (B → ℝ) :=
  {z | (fun i => z i - h i - (P.Δ + c)) ∈ region B (Fintype.card B * (P.Δ + 6 - 2*c))}

def chamber (P : w478944) (c : ℝ) (h : B → ℝ) : Set (v080436 B) :=
  P.w682062 ∩ {ω | P.y ω ∈ zone P c h}

def offset [DecidableEq B] (P : w478944) (U : Finset B) : B → ℝ :=
  fun i => if i ∈ U then (⌈P.N⌉₊:ℝ) else 0

def lattice (p : ℕ) {ι : Type} [Fintype ι] {dep : ι → ℕ} (P : w478944)
    (h : v973332 dep → ℝ) : Set (v973332 dep → ℕ) :=
  {t | w614340 p t ∈ zone P 3 h}

def retains {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {n : ℕ} {a e σ : ℝ} {w : ℝ × ℝ} (S : Chart p dep n a e σ w) (v : ℝ) : Prop :=
  let b := Fintype.card (v973332 dep)
  let P := parameters b n a e σ w
  let V := S.Z.G.v121055 (lattice p P 0)
  v - 3 / 2 * b / σ ≤ w553964 V - w553964 (V ⊓ S.Z.kernel ⌈P.N⌉₊)

theorem chamber_measurable (P : w478944) (c : ℝ) (h : B → ℝ) :
    MeasurableSet (chamber P c h) := by
  have hy := P.w880542 (B := B)
  have hm : Measurable (fun ω : v080436 B => fun i => P.y ω i - h i - (P.Δ + c)) := by
    refine Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp hy).sub_const _ |>.sub_const _
  exact P.w041753.inter (hm (measurable_region _))

variable {P : w478944} {c : ℝ} {h z z' : B → ℝ}

theorem local_bounds (hz : z ∈ zone P c h) (i : B) :
    P.Δ + c ≤ z i - h i ∧ z i - h i ≤ P.Δ + c + Fintype.card B * (P.Δ + 6 - 2*c) := by
  have a := hz.1 i
  have b := (Finset.single_le_sum (s := Finset.univ)
    (fun j _ => hz.1 j) (Finset.mem_univ i)).trans hz.2
  exact ⟨sub_nonneg.mp a, by linarith only [b]⟩

theorem thickening (hz : z ∈ zone P c h) (hd : ∀ i, |z i - z' i| ≤ 3) :
    z' ∈ zone P (c-3) h := by
  refine ⟨fun i => ?_,?_⟩
  · linarith only [hz.1 i,(abs_le.mp (hd i)).2]
  · calc
      _ ≤ ∑ i, (z i - h i - (P.Δ+c) + 6) :=
        Finset.sum_le_sum fun i _ => by linarith only [(abs_le.mp (hd i)).1]
      _ = (∑ i, (z i - h i - (P.Δ+c))) + Fintype.card B * 6 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := by linarith only [hz.2]

end ErdosWoods.Three.Simplex
