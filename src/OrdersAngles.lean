import OAI.NumberTheory.Beal.Angle.Small
import OAI.NumberTheory.Beal.Cone.Geometry

/-!
# A coherent family of equal-mass sectors for an arbitrary binary tree

All sectors are measured in one common slope coordinate. Moving by ±η/8
at each fork leaves the child's centre exactly the one used at its next fork.
The mass of each sector is exactly η²/100, by choosing the two endpoints
by continuity around its centre.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open OAI.NumberTheory.Beal Cone
open scoped Classical

variable {η : ℝ}

structure Pitch (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/10

namespace Pitch

variable (h : Pitch η)
include h

theorem small_radius : (1+η)*(η^2/100) ≤ η^2/50 := by
  linarith [sq_nonneg η, mul_le_mul_of_nonneg_right h.small (sq_nonneg η)]

theorem tiny_radius : (1+η)*(η^2/100) ≤ η/24 := by
  linarith [h.small_radius, mul_le_mul_of_nonneg_left h.small h.pos.le, h.pos]

theorem sqrt_ge : η ≤ Real.sqrt η := by
  exact (Real.le_sqrt h.pos.le h.pos.le).2
    (by nlinarith [mul_le_mul_of_nonneg_left h.small h.pos.le, h.pos])

theorem sqrt_le : Real.sqrt η ≤ 1 :=
  (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith [h.small]⟩

private theorem derivative (x : ℝ) (hx : |x| ≤ Real.sqrt η / 4) :
    Real.sqrt (1+x^2)^3 < 1+η := by
  have h₁ : x^2 ≤ η/16 := by
    have hx' := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, div_pow, Real.sq_sqrt h.pos.le] at hx'
    linarith
  let r := Real.sqrt (1+x^2)
  have h₂ : r^2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have h₃ : r ≤ 1 + η/16 := by nlinarith [sq_nonneg (r-1)]
  change r^3 < _
  rw [pow_succ,h₂]
  apply lt_of_le_of_lt (mul_le_mul (add_le_add_right h₁ _) h₃ (Real.sqrt_nonneg _) (by linarith [h.pos]))
  nlinarith [mul_le_mul_of_nonneg_left h.small h.pos.le, h.pos]

theorem sector_exists (c : ℝ) (hc : |c| ≤ Real.sqrt η/8) :
    ∃ I : Sector, c-(1+η)*(η^2/100) < I.lo ∧ I.hi < c+(1+η)*(η^2/100) ∧
      I.mass = η^2/100 := by
  let R := (1+η)*(η^2/100)
  have Rpos : 0 < R := by have := h.pos; unfold R; positivity
  let sin (u : ℝ) := u / Real.sqrt (1+u^2)
  let f (r : ℝ) := (sin (c+r) - sin (c-r))/2
  have low : f 0 < η^2/100 := by simp [f]; have := h.pos; positivity
  have high : η^2/100 < f R := by
    let I : Sector := ⟨c-R,c+R,by linarith⟩
    have hm : I.mass = f R := Sector.mass_eq I
    obtain ⟨s, ⟨hs,hs'⟩, he⟩ := I.mass_mvt
    rw [← hm, he, lt_div_iff₀ (by positivity)]
    change η^2 / 100 * (2 * Real.sqrt (1 + s^2)^3) < c + R - (c - R)
    change c-R ≤ s at hs
    change s ≤ c+R at hs'
    have H := h.derivative s (by
      have hl : R ≤ η/24 := h.tiny_radius
      rw [abs_le]; constructor <;> linarith [abs_le.mp hc,h.sqrt_ge,h.pos])
    dsimp [R]
    linarith [mul_lt_mul_of_pos_left H (pow_pos h.pos 2)]
  have cont : Continuous f := by unfold f sin; fun_prop (disch := intro; positivity)
  obtain ⟨r, ⟨hr,hr'⟩, hm⟩ := intermediate_value_Ioo Rpos.le cont.continuousOn ⟨low,high⟩
  exact ⟨⟨c-r,c+r,by linarith⟩, sub_lt_sub_left hr' c, by simpa [R] using hr',
    (Sector.mass_eq _).trans hm⟩

def sector (c : ℝ) (hc : |c| ≤ Real.sqrt η/8) : Sector := (h.sector_exists c hc).choose

theorem sector_spec {c : ℝ} {hc : |c| ≤ Real.sqrt η/8} :
    c-(1+η)*(η^2/100) < (h.sector c hc).lo ∧
    (h.sector c hc).hi < c+(1+η)*(η^2/100) ∧
    (h.sector c hc).mass = η^2/100 := (h.sector_exists c hc).choose_spec

private theorem equilibrium {x y z c R r a b : ℝ}
    (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (xl : c-η/8-R ≤ x) (xh : x ≤ c-η/8+R)
    (yl : c+η/8-R ≤ y) (yh : y ≤ c+η/8+R)
    (zl : c-R ≤ z) (zh : z ≤ c+R)
    (hr : 0 ≤ r) (he : a+b=r) (hv : a*x+b*y=r*z) :
    a ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ b ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have low : η/6 ≤ y-x := by linarith
  have pos : 0 < y-x := by linarith [h.pos]
  have bound : |2*z-x-y| ≤ η*(y-x) := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg η, mul_le_mul_of_nonneg_left low h.pos.le]
  have id : (b-a)*(y-x)=r*(2*z-x-y) := by
    linear_combination 2*hv - (x+y)*he
  have speed : |b-a| ≤ r*η := by
    apply le_of_mul_le_mul_right _ pos
    calc |b-a| * (y-x) = |(b-a)*(y-x)| := by rw [abs_mul, abs_of_pos pos]
      _ = r * |2*z-x-y| := by rw [id,abs_mul,abs_of_nonneg hr]
      _ ≤ r * η * (y-x) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left bound hr
  rw [abs_le] at speed
  constructor <;> constructor <;> linarith

def fork (c : ℝ) (hl : |c-η/8| ≤ Real.sqrt η/8) (hr : |c+η/8| ≤ Real.sqrt η/8)
    (hm : |c| ≤ Real.sqrt η/8) : Angle := by
  let R := (1+η)*(η^2/100)
  have hR : R ≤ η/24 := h.tiny_radius
  have Rpos : 0 < R := by have := h.pos; unfold R; positivity
  have L := (h.sector_spec (hc:=hl)).1
  have L' := (h.sector_spec (hc:=hl)).2.1
  have Lm := (h.sector_spec (hc:=hl)).2.2
  have H := (h.sector_spec (hc:=hr)).1
  have H' := (h.sector_spec (hc:=hr)).2.1
  have Hm := (h.sector_spec (hc:=hr)).2.2
  have M := (h.sector_spec (hc:=hm)).1
  have M' := (h.sector_spec (hc:=hm)).2.1
  have Mm := (h.sector_spec (hc:=hm)).2.2
  rw [← show R = (1+η)*(η^2/100) from rfl] at L L' H H' M M'
  have lo := abs_le.mp hm
  have hi := h.sqrt_le
  have hs := h.small
  exact {
    η := η
    pos := h.pos
    small := hs
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1,1,by norm_num⟩
    left := h.sector _ hl
    right := h.sector _ hr
    mid := h.sector _ hm
    wide := ⟨c-R,c+R,by linarith⟩
    left_le := by simp only [Sector.le_iff]; constructor <;> linarith
    right_le := by simp only [Sector.le_iff]; constructor <;> linarith
    mid_le_wide := by simp only [Sector.le_iff]; exact ⟨M.le,M'.le⟩
    wide_le := by simp only [Sector.le_iff]; constructor <;> linarith
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp only; linarith
    wide_lt_right := by dsimp only; linarith
    mass_left := Lm
    mass_right := Hm
    mass_mid := Mm
    mass_wide_le := by
      let I : Sector := ⟨c-R,c+R,by linarith⟩
      change I.mass ≤ R
      obtain ⟨s,_,he⟩ := I.mass_mvt
      rw [he, div_le_iff₀ (by positivity)]
      change c+R-(c-R) ≤ R * _
      have one := one_le_pow₀ (Real.one_le_sqrt.mpr (show 1 ≤ 1+s^2 by nlinarith)) (n:=3)
      linarith [mul_le_mul_of_nonneg_left one Rpos.le]
    mean_lo := by dsimp only; linarith
    mean_hi := by dsimp only; linarith
    radii_wide := fun x y z => h.equilibrium hR h.small_radius
      (L.le.trans x.1) (x.2.trans L'.le) (H.le.trans y.1) (y.2.trans H'.le) z.1 z.2
  }

#print axioms fork
end Pitch
end ErdosWoods.Comparison.Orders.Tree
