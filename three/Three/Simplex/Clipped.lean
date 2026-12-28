import Three.Simplex.Content
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Volume of a simplex with upper bounds on selected coordinates

Shifting one coordinate by d identifies the part beyond the new cut
with a smaller copy of the old simplex. Iterating gives a finite sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ErdosWoods.Three.Simplex

variable {I : Type} [Fintype I]

def clipped (J : Finset I) (a d : ℝ) : Set (I → ℝ) :=
  region I a ∩ {f | ∀ i ∈ J, f i < d}

theorem measurable_clipped (J : Finset I) (a d : ℝ) : MeasurableSet (clipped J a d) := by
  refine (measurable_region a).inter ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) measurable_const

theorem clipped_finite (J : Finset I) {a d : ℝ} (ha : 0 ≤ a) :
    volume (clipped J a d) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono (show clipped J a d ⊆ region I a from inter_subset_left))
  rw [← content I a ha]
  exact ENNReal.ofReal_ne_top

theorem clipped_volume (J : Finset I) {a d : ℝ} (hd : 0 ≤ d) (ha : J.card * d ≤ a) :
    volume.real (clipped J a d) = ∑ L ∈ J.powerset, (-1:ℝ)^L.card *
      ((a-L.card*d)^(Fintype.card I) / ((Fintype.card I).factorial:ℝ)) := by
  classical
  induction J using Finset.induction_on generalizing a with
  | empty =>
    have h : 0 ≤ a := by simpa using ha
    simp [clipped, measureReal_def, ← content I a h, ENNReal.toReal_ofReal (by positivity :
      0 ≤ a ^ Fintype.card I / ((Fintype.card I).factorial:ℝ))]
  | @insert i J hJ ih =>
    rw [Finset.card_insert_of_notMem hJ,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ha
    have had : J.card*d ≤ a-d := le_sub_iff_add_le.mpr ha
    have ha0 : 0 ≤ a := by linarith only [ha,hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) J.card) hd]
    let u : I → ℝ := fun j => if j = i then d else 0
    let S := clipped J a d ∩ {f | d ≤ f i}
    have e : S = (fun f : I → ℝ => f + (-u)) ⁻¹' clipped J (a-d) d := by
      ext f
      have eu : ∑ j, (f + -u) j = ∑ j, f j - d := by
        simp [Pi.add_apply,Pi.neg_apply,Finset.sum_add_distrib,u,sub_eq_add_neg]
      change (((∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ a) ∧ (∀ j ∈ J, f j < d)) ∧ d ≤ f i ↔
        ((∀ j, 0 ≤ (f + -u) j) ∧ ∑ j, (f + -u) j ≤ a-d) ∧ (∀ j ∈ J, (f + -u) j < d)
      rw [eu,sub_le_sub_iff_right]
      have off (j : I) (hj : j ≠ i) : (f + -u) j = f j := by simp [u,hj]
      have on : 0 ≤ (f + -u) i ↔ d ≤ f i := by simp [u,← sub_eq_add_neg]
      constructor
      · rintro ⟨⟨⟨pos,small⟩,lt⟩,cut⟩
        refine ⟨⟨fun j => ?_,small⟩,fun j hj => by
          rw [off j (by rintro rfl; contradiction)]; exact lt j hj⟩
        rcases eq_or_ne j i with rfl|ne
        · exact on.mpr cut
        rw [off j ne]
        exact pos j
      rintro ⟨⟨pos,small⟩,lt⟩
      have cut := on.mp (pos i)
      refine ⟨⟨⟨fun j => ?_,small⟩,fun j hj => by
        rw [← off j (by rintro rfl; contradiction)]; exact lt j hj⟩,cut⟩
      rcases eq_or_ne j i with rfl|ne
      · exact hd.trans cut
      rw [← off j ne]
      exact pos j
    have hm : MeasurableSet S := (measurable_clipped J a d).inter
      (measurableSet_le measurable_const (measurable_pi_apply i))
    have eq : clipped (insert i J) a d = clipped J a d \ S := by
      ext f
      simp [S,clipped] <;> tauto
    have shift : volume.real S = volume.real (clipped J (a-d) d) := by
      rw [measureReal_def,measureReal_def,e,(measurePreserving_add_right volume (-u)).measure_preimage
        (measurable_clipped _ _ _).nullMeasurableSet]
    rw [eq,measureReal_sdiff (show S ⊆ clipped J a d from inter_subset_left) hm
      (clipped_finite J ha0),shift,ih (had.trans (sub_le_self _ hd)),ih had,
      Finset.sum_powerset_insert hJ,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [Finset.card_insert_of_notMem (fun h => hJ (Finset.mem_powerset.mp hL h)),
      Nat.cast_add,Nat.cast_one,pow_succ, show a-((L.card:ℝ)+1)*d=a-d-L.card*d by ring]
    ring

def sectionCost (k : ℕ) : ℝ :=
  (-1:ℝ)^k * ((28-(k:ℝ))^28 / (Nat.factorial 28:ℝ))

def pooledCost : ℝ := ∑ k ∈ Finset.range (12+1), (12:ℕ).choose k • sectionCost k

theorem pooled_pos : 0 ≤ pooledCost := by
  norm_num [pooledCost, sectionCost, Finset.sum_range_succ, Nat.factorial, Nat.choose]

theorem twelve_cuts (J : Finset I) (h : Fintype.card I = 28) (hj : J.card = 12)
    {d : ℝ} (hd : 0 ≤ d) :
    volume (clipped J (28*d) d) = ENNReal.ofReal (pooledCost * d^28) := by
  rw [← ENNReal.ofReal_toReal (clipped_finite J (by positivity : 0 ≤ 28*d)),← measureReal_def,
    clipped_volume J hd (by rw [hj];push_cast;linarith),h]
  have eq := Finset.sum_powerset_apply_card sectionCost (x := J)
  rw [hj] at eq
  rw [pooledCost,← eq,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [← sub_mul, mul_pow]
  unfold sectionCost
  ring

end ErdosWoods.Three.Simplex
