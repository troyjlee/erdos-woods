import OrdersHistory
import SelectedExtensions

/-!
# Recording a pending change of basis in a pivot history

We record the cost less the full unordered interaction.  This makes
the increment independent of how many other lifts of the same relative
request have already been imposed.  The matrix may still be changed
by any determinant-one transformation before the next layer.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

/-- Rescale the first column. -/
def dilate (x : R) : Pairing R := Matrix.diagonal ![x,1]

@[simp] theorem dilate_one : dilate (1:R) = 1 := by
  rw [dilate,show (![1,1] : Fin 2 → R) = (fun _ => 1) by funext i; fin_cases i <;> rfl]
  rfl

theorem dilate_mul (x y : R) : dilate (x*y) = dilate x * dilate y := by
  unfold dilate
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

theorem map_dilate (m : R →+* S) (x : R) :
    m.mapMatrix (dilate x) = dilate (m x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilate,RingHom.mapMatrix_apply]

@[simp] theorem dilate_det (x : R) : (dilate x).det = x := by simp [dilate]

theorem dilate_raise (Q : Prism p E) (j : Slot p E) (n : ℕ) :
    dilate (Q.eta j ^ n) = raise Q j n := rfl

end Algebra

def Ready (Q : Prism p E) (D : Slot p E → Pairing Q.R)
    (L : List (Slot p E)) (V : Pairing Q.R) (z : ℝ) : Prop :=
  ∃ T y A B, History Q D L T (z + interaction Q L) y ∧ A * B = 1 ∧ B * A = 1 ∧
    A.det = 1 ∧ T * A = V

variable {D : Slot p E → Pairing Q.R} {L : List (Slot p E)} {V : Pairing Q.R} {z : ℝ}

theorem Ready.one (Q : Prism p E) (D : Slot p E → Pairing Q.R) : Ready Q D [] 1 0 := by
  refine ⟨1,fun _ => 0,1,1,?_,by simp,by simp,by simp,by simp⟩
  simpa using History.start (P:=Q) (D:=D)

theorem Ready.turn (h : Ready Q D L V z) {C G : Pairing Q.R}
    (hc : C * G = 1) (hg : G * C = 1) (hd : C.det = 1) : Ready Q D L (V * C) z := by
  obtain ⟨T,y,A,B,hh,ha,hb,he,rfl⟩ := h
  refine ⟨T,y,A*C,G*B,hh,?_,?_,?_,(mul_assoc ..).symm⟩
  · rw [mul_assoc,← mul_assoc C,hc,one_mul,ha]
  · rw [mul_assoc,← mul_assoc B,hb,one_mul,hg]
  · rw [Matrix.det_mul,he,hd,mul_one]

theorem Ready.rotate {u : Q.Rˣ} (h : Ready Q D L (V * dilate u.val) z)
    {A B : Pairing Q.R} (ha : A * B = 1) (hb : B * A = 1) (hd : A.det = 1) :
    Ready Q D L (V * A * dilate u.val) z := by
  let U := dilate u.val
  let I := dilate (u⁻¹).val
  have hu : U * I = 1 := by rw [show U * I = _ from (dilate_mul _ _).symm,Units.mul_inv,dilate_one]
  have cancel (A B : Pairing Q.R) (h : A * B = 1) : (I * A * U) * (I * B * U) = 1 := by
    rw [mul_assoc,← mul_assoc U,← mul_assoc U,hu,one_mul,← mul_assoc,
      mul_assoc I,h,mul_one]
    exact (dilate_mul _ _).symm.trans (by rw [Units.inv_mul,dilate_one])
  have he : (I * A * U).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul,hd,mul_one]
    exact (congrArg₂ (· * ·) (dilate_det _) (dilate_det _)).trans (Units.inv_mul u)
  have ht := h.turn (cancel _ _ ha) (cancel _ _ hb) he
  change Ready Q D L (V * U * (I * A * U)) z at ht
  rwa [mul_assoc,← mul_assoc U,← mul_assoc U,hu,one_mul,← mul_assoc] at ht

theorem Ready.next (h : Ready Q D L V z) {j : Slot p E} {W : Pairing Q.R}
    (factor : D j * V = raise Q j (L.count j) * W) (clear : Q.eta j ∣ W 0 1)
    (x : Q.ev j (W 0 0) ≠ 0) (y : Q.ev j (W 1 1) ≠ 0) :
    Ready Q D (j::L) (V * raise Q j 1) (z + (first Q D j W - prior Q j L)) := by
  obtain ⟨T,t,A,B,H,ha,hb,he,hT⟩ := h
  have eq : W * B * A = W := by rw [mul_assoc,hb,mul_one]
  have k : Pivot Q D L T j (W * B) A B := by
    refine ⟨?_,ha,hb,he,eq.symm ▸ clear,eq.symm ▸ x,eq.symm ▸ y⟩
    rw [← mul_assoc,← factor,← hT,mul_assoc,mul_assoc,ha,mul_one]
  have k' := H.append k
  rw [eq,hT,show z + interaction Q L + first Q D j W =
      z + (first Q D j W - prior Q j L) + interaction Q (j::L) by rw [interaction_cons]; ring] at k'
  exact ⟨_,_,1,1,k',by simp,by simp,by simp,mul_one _⟩

end ErdosWoods.Comparison.Orders.Descent
