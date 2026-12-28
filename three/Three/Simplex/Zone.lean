import Three.Volume.Profile
import Three.Simplex.Content

/-! # The simplex window with extra space at the first Witt digit -/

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

def zone [DecidableEq B] (P : w478944) (c : ℝ) (h : B → ℝ) (D : Finset B) : Set (B → ℝ) :=
  {z | (∀ i, (if i ∈ D then c else P.Δ+c) ≤ z i - h i) ∧
    ∑ i, max 0 (z i - h i - (P.Δ + c)) ≤ Fintype.card B * (P.Δ + 6 - 2*c)}

def chamber [DecidableEq B] (P : w478944) (c : ℝ) (h : B → ℝ) (D : Finset B) :
    Set (v080436 B) := P.w682062 ∩ {ω | P.y ω ∈ zone P c h D}

/-- Reserve one level-one index to process last among the level-one shifts.
Its displacement is still zero whenever the tail charge is nonzero. -/
def extra {ι : Type} [Fintype ι] (dep : ι → ℕ) : Finset (v973332 dep) := by
  classical
  exact if h : ∃ i : v973332 dep, i.1.2 = 1 then {h.choose} else ∅

def free {ι : Type} [Fintype ι] (dep : ι → ℕ) : Finset (v973332 dep) :=
  by
    classical
    exact Finset.univ.filter fun i => i.1.2 = 0 ∨ i ∈ extra dep

def offset [DecidableEq B] (P : w478944) (U : Finset B) : B → ℝ :=
  fun i => if i ∈ U then (⌈P.N⌉₊:ℝ) else 0

def lattice (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (P : w478944)
    (h : v973332 dep → ℝ) : Set (v973332 dep → ℕ) :=
  {t | w614340 p t ∈ zone P 3 h (free dep)}

def retains {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {n : ℕ} {a e σ : ℝ} {w : ℝ × ℝ} (S : Chart p dep n a e σ w) (v : ℝ) : Prop :=
  let b := Fintype.card (v973332 dep)
  let P := parameters b n a e σ w
  let V := S.Z.G.v121055 (lattice p P 0)
  v - 3 / 2 * b / σ ≤ w553964 V - w553964 (V ⊓ S.Z.kernel ⌈P.N⌉₊)

variable [DecidableEq B]

theorem chamber_measurable (P : w478944) (c : ℝ) (h : B → ℝ) (D : Finset B) :
    MeasurableSet (chamber P c h D) := by
  have hy := P.w880542 (B := B)
  refine P.w041753.inter (hy ?_)
  change MeasurableSet {z : B → ℝ | (∀ i, (if i ∈ D then c else P.Δ+c) ≤ z i - h i) ∧
    ∑ i, max 0 (z i - h i - (P.Δ + c)) ≤ Fintype.card B * (P.Δ + 6 - 2*c)}
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact MeasurableSet.inter (MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const ((measurable_pi_apply i).sub_const _))
    (measurableSet_le (by fun_prop) measurable_const)

variable {P : w478944} {c : ℝ} {h z z' : B → ℝ} {D : Finset B}

theorem local_bounds (hz : z ∈ zone P c h D) (i : B) :
    (if i ∈ D then c else P.Δ+c) ≤ z i - h i ∧
    z i - h i ≤ P.Δ + c + Fintype.card B * (P.Δ + 6 - 2*c) := by
  have b := (Finset.single_le_sum (s := Finset.univ)
    (fun j _ => le_max_left (0:ℝ) (z j - h j - (P.Δ+c))) (Finset.mem_univ i)).trans hz.2
  exact ⟨hz.1 i, by linarith only [(le_max_right _ _).trans b]⟩

theorem subset (hz : z ∈ zone P c 0 D) (T : Finset B) :
    ∑ i ∈ T, (z i - (P.Δ+c)) ≤ Fintype.card B * (P.Δ + 6 - 2*c) := by
  have h := hz.2
  simp only [Pi.zero_apply,sub_zero] at h
  exact le_trans (Finset.sum_le_sum fun _ _ => le_max_right (0:ℝ) _)
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      fun _ _ _ => le_max_left _ _).trans h)

theorem thickening (hz : z ∈ zone P c h D) (hd : ∀ i, |z i - z' i| ≤ 3) :
    z' ∈ zone P (c-3) h D := by
  refine ⟨fun i => ?_,?_⟩
  · have t := hz.1 i
    split_ifs at t ⊢ <;> linarith only [t,(abs_le.mp (hd i)).2]
  · calc
      _ ≤ ∑ i, (max 0 (z i - h i - (P.Δ+c)) + 6) := by
        refine Finset.sum_le_sum fun i _ => max_le ?_ ?_
        · linarith only [le_max_left (0:ℝ) (z i - h i - (P.Δ+c))]
        · linarith only [(abs_le.mp (hd i)).1,le_max_right (0:ℝ) (z i - h i - (P.Δ+c))]
      _ = (∑ i, max 0 (z i - h i - (P.Δ+c))) + Fintype.card B * 6 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := by linarith only [hz.2]

end ErdosWoods.Three.Simplex
