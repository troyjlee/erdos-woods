import Three.Simplex.Triangle

/-! # Disjoint decomposition by the coordinates with negative displacement -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
open MeasureTheory Set
noncomputable section
namespace ErdosWoods.Three.Simplex

variable {B : Type} [Fintype B] [DecidableEq B]

def piece (A d : ℝ) (b : B → ℝ) (J : Finset B) : Set (B → ℝ × ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : B => ℝ × ℝ) (· ∈ J)) ⁻¹'
    ((Set.univ.pi fun _ : {i // i ∈ J} => triangle A d) ×ˢ
      strip A d (16*d) (fun i : {i // i ∉ J} => b i))

theorem piece_measurable (A d : ℝ) (b : B → ℝ) (J : Finset B) :
    MeasurableSet (piece A d b J) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : B => ℝ × ℝ) (· ∈ J)).measurable
    ((MeasurableSet.univ_pi fun _ => measurable_triangle A d).prod (measurable_strip _ _ _ _))

def indexCost (k : ℕ) : ℝ := (1/2)^k * (16^(16-k) / ((16-k).factorial:ℝ))

theorem indexCost_pos (k : ℕ) : 0 ≤ indexCost k := by unfold indexCost; positivity

theorem piece_volume (hB : Fintype.card B = 16) (A : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (b : B → ℝ) (J : Finset B) :
    volume (piece A d b J) = ENNReal.ofReal (indexCost J.card * (d*d)^(Fintype.card B)) := by
  let _ : Fintype {i // i ∈ J} := Subtype.fintype (· ∈ J)
  unfold piece
  rw [(volume_preserving_piEquivPiSubtypeProd (fun _ : B => ℝ × ℝ)
    (· ∈ J)).measure_preimage (((MeasurableSet.univ_pi fun _ => measurable_triangle A d).prod
      (measurable_strip _ _ _ _)).nullMeasurableSet),Measure.volume_eq_prod,Measure.prod_prod,
    volume_pi_pi,strip_volume _ _ _ _ hd (by positivity)]
  simp only [Finset.prod_const,Finset.card_univ,
    Fintype.card_subtype_compl,hB,triangle_volume A d hd]
  have eq : Fintype.card {i // i ∈ J} = J.card := by
    exact Fintype.card_congr (Equiv.refl _ : {i // i ∈ J} ≃ ↥J) |>.trans (Fintype.card_coe _)
  simp only [eq, ← ENNReal.ofReal_pow (by positivity : 0 ≤ d^2/2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (d^2/2)^J.card)]
  have lt := J.card_le_univ
  rw [hB] at lt
  congr 1
  unfold indexCost
  conv_rhs => rhs; rhs; rw [← Nat.sub_add_cancel lt]
  rw [pow_add,mul_pow,mul_pow,mul_pow]
  ring

theorem member {A d : ℝ} {b : B → ℝ} {J : Finset B} {ω : B → ℝ × ℝ}
    (h : ω ∈ piece A d b J) (hb : ∀ i, b i ≤ A) (i : B) :
    i ∈ J ↔ A < (ω i).1 := by
  constructor
  · exact fun hi => (h.1 ⟨i,hi⟩ (mem_univ _)).1
  · intro hx
    by_contra hn
    have t : 0 ≤ b i - (ω i).1 := h.2.2.1 ⟨i,hn⟩
    linarith only [t,hb i,hx]

def cover (A d : ℝ) (b : B → ℝ) (D : Finset B) : Set (B → ℝ × ℝ) :=
  ⋃ J ∈ D.powerset, piece A d b J

def allCost : ℝ := ∑ k ∈ Finset.range (11+1), (11:ℕ).choose k • indexCost k

theorem allCost_nonneg : 0 ≤ allCost := by
  exact Finset.sum_nonneg fun _ _ => nsmul_nonneg (indexCost_pos _) _

theorem cover_volume (hB : Fintype.card B = 16) {A d : ℝ} (hd : 0 ≤ d) (b : B → ℝ)
    (hb : ∀ i, b i ≤ A) {D : Finset B} (hD : D.card = 11) :
    volume (cover A d b D) = ENNReal.ofReal (allCost * (d*d)^(Fintype.card B)) := by
  have disj : (D.powerset:Set (Finset B)).PairwiseDisjoint (piece A d b) := by
    intro J _ L _ ne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ =>
      ne (Finset.ext fun i => (member h₁ hb i).trans (member h₂ hb i).symm)
  rw [cover,measure_biUnion_finset disj (fun J _ => piece_measurable _ _ _ J)]
  simp_rw [piece_volume hB A hd b]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ =>
    mul_nonneg (indexCost_pos J.card) (by positivity)),← Finset.sum_mul,
    Finset.sum_powerset_apply_card indexCost,hD,allCost]

end ErdosWoods.Three.Simplex
