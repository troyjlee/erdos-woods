import Three.Simplex.Clipped

/-!
# A common budget for the sixteen displacements

For twelve free coordinates use y and the unused strip width q − x − y.
In the other four coordinates use b − x and that same width. The second
variable has a separate upper bound in every coordinate. Only twelve
of them contribute to the simplex constraint. After reserving the four
mandatory widths, thirteen of the seventeen units remain.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ErdosWoods.Three.Simplex

variable {B : Type} [Fintype B] [DecidableEq B]

def plane (free : Prop) [Decidable free] (q b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (if free then z.2 else b - z.1, q - (z.1 + z.2))

private theorem plane_preserves (free : Prop) [Decidable free] (q b : ℝ) :
    MeasurePreserving (plane free q b) := by
  rw [Measure.volume_eq_prod]
  by_cases h : free
  · convert ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume.measurePreserving_sub_left q)).comp
      (measurePreserving_prod_add_swap volume volume) using 1
    funext z
    simp [plane,h,add_comm]
  · exact (show MeasurePreserving (plane free q b) _ _ from by
      convert ((volume.measurePreserving_sub_left b).prod
        (volume.measurePreserving_sub_left q)).comp
        (measurePreserving_prod_add volume volume) using 1
      funext z
      simp [plane,h])

abbrev Free (D : Finset B) := {i : B // i ∈ D}
abbrev Other (D : Finset B) := {i : B // i ∉ D}

def pack (D : Finset B) (z : B → ℝ × ℝ) :
    ((B ⊕ Free D) → ℝ) × (Other D → ℝ) :=
  (Sum.elim (fun i => (z i).1) (fun i => (z i.val).2),fun i => (z i.val).2)

theorem pack_preserves (D : Finset B) : MeasurePreserving (pack D) := by
  have step : MeasurePreserving
      (fun z : B → ℝ × ℝ => ((fun i => (z i).1), (fun i : Free D => (z i.val).2),
          (fun i : Other D => (z i.val).2))) :=
    by
      rw [Measure.volume_eq_prod]
      convert ((MeasurePreserving.id (volume : Measure (B → ℝ))).prod
        (volume_preserving_piEquivPiSubtypeProd (fun _ : B => ℝ) (· ∈ D))).comp
        (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B) using 1
      · rfl
      rw [show (Finset.Subtype.fintype D) = (Subtype.fintype (fun x => x ∈ D)) from Subsingleton.elim ..]
  have pair := (measurePreserving_prodAssoc (volume : Measure (B → ℝ))
    (volume : Measure (Free D → ℝ)) (volume : Measure (Other D → ℝ))).symm
    MeasurableEquiv.prodAssoc
  exact ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : B ⊕ Free D => ℝ)).prod
    (MeasurePreserving.id volume)).comp (pair.comp step)

def cuts (D : Finset B) : Finset (B ⊕ Free D) := Finset.univ.map
  (Function.Embedding.inr : Free D ↪ B ⊕ Free D)

def pool (q d : ℝ) (b : B → ℝ) (D : Finset B) : Set (B → ℝ × ℝ) :=
  {ω | (∀ i, 0 ≤ (if i ∈ D then (ω i).2 else b i - (ω i).1)) ∧
    (∀ i, q - ((ω i).1 + (ω i).2) ∈ Ico 0 d) ∧
    (∑ i, if i ∈ D then q - (ω i).1 else b i - (ω i).1) ≤ 13*d}

private theorem pool_eq (q d : ℝ) (b : B → ℝ) (D : Finset B) :
    pool q d b D = (fun ω => pack D (fun i => plane (i ∈ D) q (b i) (ω i))) ⁻¹'
      (clipped (cuts D) (13*d) d ×ˢ Set.univ.pi fun _ : Other D => Ico 0 d) := by
  ext ω
  let z := fun i => plane (i ∈ D) q (b i) (ω i)
  have eq : ∑ i, (pack D z).1 i =
      ∑ i, if i ∈ D then q - (ω i).1 else b i - (ω i).1 := by
    rw [Fintype.sum_sum_type]
    change (∑ i, (z i).1) + (∑ i : Free D, (z i.val).2) = _
    have s : (∑ i : Free D, (z i.val).2) = ∑ i : B, if i ∈ D then (z i).2 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_attach D (fun i => (z i).2)
    rw [s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ D <;> simp [z,plane,hi]
    ring
  change _ ↔ (((∀ j, 0 ≤ (pack D z).1 j) ∧ ∑ j, (pack D z).1 j ≤ 13*d) ∧
    (∀ j ∈ cuts D, (pack D z).1 j < d)) ∧ (pack D z).2 ∈ Set.univ.pi _
  rw [eq,mem_univ_pi]
  constructor
  · rintro ⟨pos,strip',bound⟩
    refine ⟨⟨⟨?_,bound⟩,?_⟩,fun i => strip' i.val⟩
    · rintro (i|i)
      · exact pos i
      exact (strip' i.val).1
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    exact (strip' i.val).2
  rintro ⟨⟨⟨pos,bound⟩,less⟩,other⟩
  refine ⟨fun i => pos (.inl i),fun i => ?_,bound⟩
  by_cases hi : i ∈ D
  · exact ⟨pos (.inr ⟨i,hi⟩),less _ (Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩)⟩
  exact other ⟨i,hi⟩

theorem pool_volume (hB : Fintype.card B = 16) (q : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (b : B → ℝ) (D : Finset B) (hD : D.card = 12) :
    volume (pool q d b D) = ENNReal.ofReal (pooledCost * (d*d)^(Fintype.card B)) := by
  have keep : Fintype.card (Free D) = 12 := (Fintype.card_coe D).trans hD
  have off : Fintype.card (Other D) = 4 := by
    change Fintype.card {i : B // ¬i ∈ D} = 4
    rw [Fintype.card_subtype_compl, hB,keep]
  have card : Fintype.card (B ⊕ Free D) = 28 := by rw [Fintype.card_sum,hB,keep]
  have nc : (cuts D).card = 12 := by rw [cuts,Finset.card_map,Finset.card_univ,keep]
  have eq := (pack_preserves D).comp (volume_preserving_pi
    (fun i : B => plane_preserves (i ∈ D) q (b i)))
  simp only [Function.comp_def] at eq
  rw [pool_eq,eq.measure_preimage (((measurable_clipped _ _ _).prod
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)).nullMeasurableSet),
    Measure.volume_eq_prod,Measure.prod_prod,twelve_cuts _ card nc hd,volume_pi_pi]
  simp only [Real.volume_Ico,sub_zero,Finset.prod_const,Finset.card_univ,off,hB,
    ← ENNReal.ofReal_pow hd,← ENNReal.ofReal_mul (mul_nonneg pooled_pos (pow_nonneg hd 28))]
  congr 1
  ring

end ErdosWoods.Three.Simplex
