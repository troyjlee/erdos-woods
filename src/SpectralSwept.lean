import SpectralEliminate

/-!
# Integral elimination of the least remaining order in the current row
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {K R X : Type} [CommRing K] [IsDomain K] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R K} {i k : R} {s : Finset R} {t : ℝ}
  {v : X → K →+* ℂ}

def First (W : Matrix R R K) (q : R → ℕ) (i k : R) : Prop :=
  W i k ≠ 0 ∧ (∀ l, q l < q k → W i l = 0) ∧ ∀ j, i < j → W j k = 0

structure Swept (v : X → K →+* ℂ) (M : Matrix R R K) (q : R → ℕ) (t : ℝ)
    (s : Finset R) (C : Matrix R R K) : Prop where
  lower : C.IsLowerTriangular
  diag : ∀ i, C i i ≠ 0
  coeff : smallAt v C (rowHeight s.card t)
  product : smallAt v (C*M) (rowHeight s.card t)
  hit : ∀ i ∈ s, ∃ k, First (C*M) q i k

omit [IsDomain K] [Fintype R] in
theorem First.persist {W : Matrix R R K} {j l : R}
    (h : First W q j l) (hj : j < i) : First (sweep W W i k) q j l := by
  refine ⟨by simpa [sweep,hj.not_gt] using h.1,
    fun a ha => by simpa [sweep,hj.not_gt] using h.2.1 a ha,?_⟩
  intro a ha
  simp [sweep,h.2.2 a ha,h.2.2 i hj]

omit [IsDomain K] [Fintype R] in
theorem First.make {W : Matrix R R K}
    (h : W i k ≠ 0) (hh : ∀ a, q a < q k → W i a = 0) :
    First (sweep W W i k) q i k := by
  refine ⟨by simpa [sweep] using h,fun a ha => by simpa [sweep] using hh a ha,?_⟩
  intro a ha
  simp [sweep,ha,mul_comm]

theorem Swept.next (d : Swept v M q t s C) (ht : 0 ≤ t) (hs : ∀ j ∈ s, j < i)
    (h : (C*M) i k ≠ 0) (hh : ∀ a, q a < q k → (C*M) i a = 0) :
    Swept v M q t (insert i s) (sweep (C*M) C i k) := by
  have ns : i ∉ s := fun hi => (hs _ hi).false
  have hc := card_insert_of_notMem ns
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b hab
    change a < b at hab
    by_cases hi : i < a
    · simp [sweep,hi,d.lower hab,d.lower (hi.trans hab)]
    · simp [sweep,hi,d.lower hab]
  · intro j
    by_cases hi : i < j
    · simp [sweep,hi,d.lower hi,h,d.diag]
    · simpa [sweep,hi] using d.diag j
  · rw [hc]
    exact sweep_short ht d.product d.coeff
  · rw [hc,sweep_mul]
    exact sweep_short ht d.product d.product
  · rw [sweep_mul]
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨_,First.make h hh⟩
    obtain ⟨l,hl⟩ := d.hit j hj
    exact ⟨l,hl.persist (hs j hj)⟩

#print axioms Swept.next

end ErdosWoods.Comparison.Orders.Metric
