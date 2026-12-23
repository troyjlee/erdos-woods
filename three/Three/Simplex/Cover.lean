import Three.Simplex.Pieces
import Three.Simplex.Zone

/-! # Relating the pieces of known volume to the Gaussian windows -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Set
noncomputable section
namespace ErdosWoods.Three.Simplex
open w357961.w560388.w779380 (w478944 v080436 w340883)

variable {B : Type} [Fintype B] [DecidableEq B] {P : w478944} {h : B → ℝ} {D : Finset B}

private theorem positive_sum {J : Finset B} {f : B → ℝ} (hn : ∀ i ∈ J, f i ≤ 0)
    (hp : ∀ i ∉ J, 0 ≤ f i) :
    ∑ i, max 0 (f i) = ∑ i : {i // i ∉ J}, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ J)]
  rw [Finset.sum_eq_zero (f := fun i : {i // i ∈ J} => max 0 (f i))
    (fun i _ => max_eq_left (hn i i.property)),zero_add]
  exact Finset.sum_congr rfl fun i _ => max_eq_right (hp i i.property)

theorem inside (hB : Fintype.card B = 16) (hr : 17*P.Δ ≤ P.R) :
    cover P.A (P.Δ-6) (fun _ : B => P.A-6) D ⊆ chamber P 6 0 D := by
  intro ω hω
  obtain ⟨J,hJ,hω⟩ := mem_iUnion₂.mp hω
  have hj : J ⊆ D := Finset.mem_powerset.mp hJ
  have neg : ∀ i ∈ J, P.A < (ω i).1 ∧ 0 ≤ (ω i).2 ∧ (ω i).1 + (ω i).2 < P.A + (P.Δ-6) :=
    fun i hi => hω.1 ⟨i,hi⟩ (mem_univ _)
  have pos : ∀ i ∉ J, P.A ≤ (ω i).1 + (ω i).2 ∧ (ω i).1 + (ω i).2 < P.A + (P.Δ-6) :=
    fun i hi => hω.2.1 ⟨i,hi⟩
  have ab : ∀ i ∉ J, 0 ≤ P.A - 6 - (ω i).1 ∧ P.A - 6 - (ω i).1 ≤ 16*(P.Δ-6) := by
    intro i hi
    refine ⟨hω.2.2.1 ⟨i,hi⟩,?_⟩
    exact (Finset.single_le_sum (s := Finset.univ) (fun j _ => hω.2.2.1 j)
      (Finset.mem_univ ⟨i,hi⟩)).trans hω.2.2.2
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,fun i => ?_,?_⟩
  · simp only [w340883]
    by_cases hi : i ∈ J
    · constructor <;> linarith only [neg i hi]
    · constructor <;> linarith only [pos i hi]
  · by_cases hi : i ∈ J
    · exact ⟨(neg i hi).2.1,by linarith only [neg i hi,hr]⟩
    · constructor <;> linarith only [pos i hi,ab i hi,hr]
  · simp only [w478944.y,Pi.zero_apply,sub_zero]
    by_cases hi : i ∈ J
    · simp only [hj hi, ite_true]
      linarith only [neg i hi]
    · split <;> linarith only [pos i hi,ab i hi]
  · have eq : ∀ i, P.y ω i - (0 : B → ℝ) i - (P.Δ + 6) = P.A - 6 - (ω i).1 := by
      intro i
      simp only [w478944.y,Pi.zero_apply]
      ring
    simp_rw [eq]
    rw [positive_sum (J:=J) (fun i hi => by linarith only [neg i hi])
      (fun i hi => (ab i hi).1),hB,Nat.cast_ofNat,
      show P.Δ + 6 - 2 * 6 = P.Δ - 6 by ring]
    exact hω.2.2.2

theorem outside (P : w478944) (hB : Fintype.card B = 16) (hh : ∀ i ∈ D, h i = 0) :
    chamber P 0 h D ⊆ cover P.A (P.Δ+6) (fun i => P.A-h i) D := by
  intro ω hω
  let J := Finset.univ.filter fun i => P.A - h i < (ω i).1
  have neg (i : B) (hi : i ∈ J) : P.A - h i < (ω i).1 := (Finset.mem_filter.mp hi).2
  have pos (i : B) (hi : i ∉ J) : 0 ≤ P.A - h i - (ω i).1 :=
    sub_nonneg.mpr (not_lt.mp (fun hn => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))
  have hj : J ⊆ D := by
    intro i hi
    by_contra hD
    have p := hω.2.1 i
    simp only [hD,↓reduceIte,w478944.y] at p
    linarith only [p,neg i hi]
  refine mem_iUnion₂.mpr ⟨J,Finset.mem_powerset.mpr hj,?_,?_,?_,?_⟩
  · intro i _
    have hn := neg i i.property
    rw [hh i (hj i.property),sub_zero] at hn
    have hp := (hω.1.1 i).2
    simp only [w340883] at hp
    exact ⟨hn,(hω.1.2 i).1,by change (ω i).1 + (ω i).2 < _; linarith only [hp]⟩
  · intro i
    have hp := hω.1.1 i
    simp only [w340883] at hp
    exact ⟨hp.1,by change (ω i).1 + (ω i).2 < _; linarith only [hp.2]⟩
  · exact fun i => pos i i.property
  · have hy := hω.2.2
    have eq : ∀ i, P.y ω i - h i - (P.Δ+0) = P.A - h i - (ω i).1 := by
      intro i
      unfold w478944.y
      ring
    simp_rw [eq] at hy
    rw [positive_sum (J:=J) (fun i hi => by linarith only [neg i hi]) pos,hB,Nat.cast_ofNat,
      mul_zero,sub_zero] at hy
    exact hy

end ErdosWoods.Three.Simplex
