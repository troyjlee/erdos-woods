import SpectralPivotBasis

/-!
# Decompose every matched jet into available literal rows and active markers

After multiplying by the determinant of the fixed triangular basis,
the reverse readings of a whole layer are linear combinations of two
lists, the forward taps at sufficient depth and the marked coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {K R X : Type} [CommRing K] [IsDomain K] [Fintype R] [LinearOrder R]
  {M C : Matrix R R K} {v : X → K →+* ℂ} {t : ℝ} {w h : R → ℝ} {H : ℝ}
variable {A T B D : Matrix R R K} {q : R → ℕ} {f : R ≃ R}

def portion (D : Matrix R R K) (s : Finset R) : Matrix R R K :=
  Matrix.of fun i k => if k ∈ s then D i k else 0

def layerSet (q : R → ℕ) (f : R ≃ R) (a : ℕ) := univ.filter fun i => a ≤ q (f i)

omit [IsDomain K] in
theorem mixture (C T B M : Matrix R R K) (s : Finset R) :
    let D := C*(T*B.adjugate)
    B.det • (C*(T*M)) = (portion D sᶜ * B)*M + portion D s * (B*M) := by
  intro D
  have hc : portion D sᶜ + portion D s = D := by
    ext i k
    by_cases hk : k ∈ s <;> simp [portion,hk]
  rw [Matrix.mul_assoc,←Matrix.add_mul,hc]
  unfold D
  rw [←Matrix.mul_assoc C T B.adjugate,←Matrix.mul_assoc _ B,Matrix.mul_assoc (C*T) B.adjugate,
    Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_assoc]

omit [IsDomain K] in
theorem PivotBasis.source (b : PivotBasis M q f B) (a : ℕ) (D : Matrix R R K)
    (i k : R) (hk : q k < a) :
    (portion D (layerSet q f a) * (B*M)) i k = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ layerSet q f a
  · rw [b.active j k (hk.trans_le (mem_filter.mp hj).2),mul_zero]
  simp [portion,hj]

omit [IsDomain K] in
theorem PivotBasis.literal (b : PivotBasis M q f B) (hh : Antitone h)
    {s : Finset R} {p : R ≃ R} (m : Matched (T*B.adjugate) (promote h H s) C p)
    (i k : R) (hk : h k < promote h H s (p i)) :
    (portion (C*(T*B.adjugate)) sᶜ * B) i k = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ s
  · simp [portion,hj]
  rcases lt_or_ge j k with hjk|hkj
  · rw [b.lower hjk,mul_zero]
  have hm := m.high i j (by
    rw [show promote h H s j = h j by simp [promote,hj]]
    exact (hh hkj).trans_lt hk)
  simp [portion,hm]

#print axioms PivotBasis.literal
#print axioms mixture

end ErdosWoods.Comparison.Orders.Metric
