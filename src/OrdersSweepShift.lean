import OrdersSweepConvex

/-! # Secant bound from the terminal uniform comparisons -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep

open Real Finset
open scoped Classical BigOperators

variable {R : Type} [Fintype R] [Nonempty R]
variable {a x y : R → ℝ} {f : (R → ℝ) → ℝ}
variable {p : R → Finset R} {T ε δ B V L : ℝ}

variable {Y : Type} [Fintype Y] {g : Y → ℝ → ℝ} {unit head : ℝ}
variable {ref : Y → ℝ} {c : R → ℝ}

variable {v z : ℝ}

def Mixtures (f : (R → ℝ) → ℝ) : Prop :=
  ∀ x y t, t ∈ Set.Icc (0:ℝ) 1 →
    f (fun i => (1-t)*x i + t*y i) ≤ (1-t)*f x + t*f y

omit [Nonempty R] in
theorem Mixtures.normalize (hf : Mixtures f) (hu : 0 ≤ unit) (head : ℝ) :
    Mixtures (normalized unit head f) := by
  intro x y t ht
  unfold normalized
  exact (sub_le_sub
    (div_le_div_of_nonneg_right (hf x y t ht)
      (mul_nonneg hu (Nat.cast_nonneg (Fintype.card R)))) le_rfl).trans_eq (by ring)

omit [Nonempty R] in
theorem Mixtures.discrepancy (hf : Mixtures f) (a : R → ℝ) :
    Mixtures (Sweep.discrepancy f a) := by
  intro x y t ht
  unfold Sweep.discrepancy density
  simp only [add_mul,mul_assoc,expect_add_distrib,←Finset.mul_expect]
  exact (sub_le_sub (hf x y t ht) le_rfl).trans_eq (by ring)

/-- A comparison from any interior point to a point at distance at most ρ. -/
theorem secant {a b x y ρ A : ℝ} {F : ℝ → ℝ}
    (hm : ∀ u v t, t ∈ Set.Icc (0:ℝ) 1 →
      F ((1-t)*u + t*v) ≤ (1-t)*F u + t*F v)
    (h : ∀ z, a ≤ z → z ≤ b → |F z| ≤ A)
    (hρ : 0 < ρ) (hl : a + ρ ≤ x) (hu : x + ρ ≤ b)
    (hd : |y-x| ≤ ρ) :
    F y - F x ≤ 2*A*|y-x|/ρ := by
  let t := |y-x|/ρ
  let z := if x ≤ y then x+ρ else x-ρ
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) hρ.le,(div_le_one hρ).mpr hd⟩
  have hz : a ≤ z ∧ z ≤ b := by
    unfold z
    split <;> constructor <;> linarith
  have hy : (1-t)*x+t*z = y := by
    unfold t z
    split
    next hh =>
      rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      field_simp
      ring
    next hh =>
      rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp hh).le)]
      field_simp
      ring
  have hw := hm x z t ht
  rw [hy] at hw
  have hy' : F z - F x ≤ 2*A :=
    (sub_le_sub (abs_le.mp (h z hz.1 hz.2)).2
      (abs_le.mp (h x (by linarith) (by linarith))).1).trans_eq (by ring)
  calc F y - F x ≤ t*(F z-F x) := by linarith
       _ ≤ t*(2*A) := mul_le_mul_of_nonneg_left hy' ht.1
       _ = _ := by unfold t; ring

end ErdosWoods.Comparison.Orders.Tree.Sweep


namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
open Real Finset
open scoped Classical BigOperators

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {R : Λ → Type}
    [∀ l, Fintype (R l)] [∀ l, Nonempty (R l)]
    {d : ∀ l, R l → ℝ} {p : ∀ l, R l → Finset (R l)}
    {a : (∀ l, R l) → ℝ} {f : ((∀ l, R l) → ℝ) → ℝ}
    {T ε δ B V L t H D : ℝ}


theorem discrepancy_secant (F : Accurate (past p) T ε V L f a)
    (hf : Mixtures f)
    (h : ∀ l i, 0 ≤ d l i ∧ d l i ≤ H)
    (hp : ∀ l i j, j ∈ p l i → d l i ≤ d l j)
    (ht : 0 < t) (hs : t * H ≤ 1) (hB : 0 ≤ B)
    {ρ D' : ℝ} (hρ : 0 < ρ) (hl : ρ ≤ D)
    (hu : D + ρ + Fintype.card Λ * H ≤ T) (hd : |D'-D| ≤ ρ) :
    discrepancy f a (profile D' d) - discrepancy f a (profile D d) ≤
      2 * spread (Fintype.card Λ) H t B V L ε * |D'-D| / ρ := by
  refine secant (F:=fun x => discrepancy f a (profile x d))
    (a:=0) (b:=T - Fintype.card Λ * H) ?_ ?_ hρ (by simpa) (by linarith) hd
  · intro x y s hs
    have hu := hf.discrepancy a (profile x d) (profile y d) s hs
    convert hu using 2
    ext i
    simp only [profile]
    ring
  · exact fun z hz hz' => discrepancy_bound F h hp hz (by linarith) ht hs hB

#print axioms discrepancy_secant
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
