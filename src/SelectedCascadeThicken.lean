import SelectedCascadeBlock
/-! Transport of a gate under a common positive scaling. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Matrix
namespace Gauge

variable {D I : Type} {Y : I → Type}
  [Fintype D] [Fintype I] [∀ i, Fintype (Y i)]
  (e : (Σ i, Y i) ≃ D) {b : D → Band}


variable (g : Gauge b) {a t : ℝ} (ht : 0 < t) (ha : 0 < a) (f : D → Band)
    (hd : ∀ i, f i = (b i).scale a ha)

omit [Fintype D] in
private theorem transpose_smul (x : ℝ) (M : Matrix D D ℝ) : (x • M)ᵀ = x • Mᵀ := rfl

private theorem cancel (h : 0 < t) (M N R : Matrix D D ℝ) :
    ((√t)⁻¹ • M) * (t • N) * ((√t)⁻¹ • R) = M * N * R := by
  rw [Matrix.smul_mul _ M, Matrix.mul_smul M t, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul t,smul_smul]
  rw [show (√t)⁻¹ * (t*(√t)⁻¹) = 1 by
    field_simp; exact (sq_sqrt h.le).symm,one_smul]

include ht ha hd in
def thicken : Gauge f where
  G := t • g.G
  K := t • g.K
  L := √t • g.L
  U := (√t)⁻¹ • g.U
  herm := by rw [transpose_smul,g.herm]
  symm := by rw [transpose_smul,g.symm]
  posL i := mul_pos (sqrt_pos.mpr ht) (g.posL i)
  posU i := mul_pos (inv_pos.mpr (sqrt_pos.mpr ht)) (g.posU i)

  triangularL i j hij := by
    refine (g.triangularL i j (right_ne_zero_of_mul hij)).imp_right ?_
    rw [hd,hd]
    exact fun h => mul_lt_mul_of_pos_left h ha
  triangularU i j hij := by
    refine (g.triangularU i j (right_ne_zero_of_mul hij)).imp_right ?_
    rw [hd,hd]
    exact fun h => mul_lt_mul_of_pos_left h ha
  unit := by rw [transpose_smul,cancel ht,g.unit]
  schur := by
    have hw : ((√t)⁻¹ • g.U) * ((√t)⁻¹ • g.Uᵀ) = t⁻¹ • (g.U * g.Uᵀ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul,smul_smul,←mul_inv, mul_self_sqrt ht.le]
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_self_sqrt ht.le,
      g.schur,smul_sub,transpose_smul,hw,Matrix.smul_mul t,Matrix.mul_smul g.K,
      smul_smul,mul_inv_cancel₀ ht.ne',one_smul,Matrix.mul_smul]


theorem thicken_value (x : D → ℂ) :
    (g.thicken ht ha f hd).value x = t * g.value x := by
  simp only [thicken,value,Matrix.smul_apply,smul_eq_mul,mul_sum,mul_sub,mul_assoc]

theorem thicken_moment {X : Type} [Finite X] (z : X → D → ℂ) :
    (g.thicken ht ha f hd).moment z = t * g.moment z := by
  have htrace : (∑ i, (g.thicken ht ha f hd).G i i) = t * ∑ i, g.G i i := by
    simp [thicken,mul_sum]
  simp only [moment,thicken_value,htrace,←mul_expect,mul_add,←mul_div_assoc]


def terminal {p : ℝ} (hp : 0 < p) (b : Unit → Band) : Gauge b where
  G := p • 1
  K := 0
  L := √p • 1
  U := (√p)⁻¹ • 1
  herm := by simp
  symm := by simp
  posL i := by simpa using sqrt_pos.mpr hp
  posU i := by simpa using inv_pos.mpr (sqrt_pos.mpr hp)
  triangularL i j _ := .inl (Subsingleton.elim ..)
  triangularU i j _ := .inl (Subsingleton.elim ..)
  unit := by
    rw [transpose_smul,cancel hp,transpose_one,one_mul,one_mul]
    ext i j; simp
  schur := by
    rw [transpose_smul,transpose_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_self_sqrt hp.le,one_mul,zero_mul,zero_mul,sub_zero]

#print axioms thicken_moment
end Gauge
end ErdosWoods.Comparison.Orders.Cascade
