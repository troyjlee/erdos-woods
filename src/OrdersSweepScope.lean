import OrdersSweepFold

/-!
# Nominal and relative frequencies of a folding
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal Cone Jets
open NumberField Real Finset
open scoped Classical
variable {p : Nat.Primes} {A Y : Type} [Fintype A] [Fintype Y]
variable {t : Y → ℝ} {H : ℝ}

namespace Bands
variable (B : Bands p A) {κ : ℝ} (hk : 0 < κ)


def visible (a : A) : Band :=
  (B.band a).scale (p.val^B.shift a) (pow_pos (one_pos.trans (prime_gt p)) _)

def relative : Bands p A where
  base := B.base.scale (κ⁻¹) (inv_pos.mpr hk)
  period := by
    rw [Period, Band.hi_scale,Band.lo_scale,B.period,mul_left_comm]
  band a := (B.band a).scale (κ⁻¹) (inv_pos.mpr hk)
  under a _ hr := (Band.mem_scale _ _ _).mpr (B.under a ((Band.mem_scale _ _ _).mp hr))
  apart a c hn := Set.disjoint_left.mpr fun _ hr hr' =>
    Set.disjoint_left.mp (B.apart a c hn)
      ((Band.mem_scale _ _ _).mp hr) ((Band.mem_scale _ _ _).mp hr')
  shift := B.shift

omit [Fintype A] in
theorem visible_scale (a : A) {x : ℝ} :
    x ∈ (B.relative hk).band a ↔ κ * p.val^B.shift a * x ∈ B.visible a := by
  have hp : (p.val:ℝ)^B.shift a ≠ 0 := (pow_pos (one_pos.trans (prime_gt p)) _).ne'
  rw [relative,visible,Band.mem_scale,Band.mem_scale,div_inv_eq_mul,mul_comm x,
    mul_right_comm κ, mul_div_cancel_right₀ _ hp]

omit [Fintype A] in
theorem relative_length (a : A) : ((B.relative hk).band a).len = (B.band a).len :=
  Band.len_scale _ _ (inv_pos.mpr hk)

end Bands

namespace Seam
variable (S : Seam p t H)
variable (group : A → Y) (D : A → Band)
variable (h : ∀ a, 1 ≤ (D a).lo ∧ log (D a).hi ≤ H) (hs : Simple p t H)
    (hu : ∀ a c, group a = group c → ∀ x : ℝ, x ∈ D a → x ∈ D c → a = c)

omit [Fintype A] [Fintype Y] in
theorem visible (a : A) : (S.bands group D h hs hu).visible a =
    (D a).scale (exp (t (group a))) (exp_pos _) := by
  let n := S.index (group a)
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  change ((D a).scale (exp (S.atTime (group a))) (exp_pos _)).scale
    ((p.val:ℝ)^n) _ = _
  refine (Band.scale_scale _ _ (exp_pos _) _ (pow_pos hp n)).trans ?_
  have he : (p.val:ℝ)^n * exp (S.atTime (group a)) = exp (t (group a)) := by
    rw [←exp_log hp,←exp_nat_mul,←exp_add]
    simp only [atTime,n,add_sub_cancel]
  exact congrArg (fun x : {x : ℝ // 0 < x} => (D a).scale x.val x.property)
    (Subtype.ext (p:=fun x : ℝ => 0 < x) (a1:=⟨_, mul_pos (pow_pos hp n) (exp_pos (S.atTime (group a)))⟩)
      (a2:=⟨_, exp_pos (t (group a))⟩) he)

#print axioms visible
end Seam
end ErdosWoods.Comparison.Orders.Tree.Sweep
