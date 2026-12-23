import Three.Bridge.Normalize

/-! # The four strict support and translated-order conditions of project 11 -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open w357961.w560388.w846893

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}


variable {w : Index → ℕ} {ω : Axis → ℝ} {r : ℝ}

omit [Fact p.Prime] in
theorem below_iff (hw : Normal p w ω r) (hr : 0 < r) (hL : 0 < L) :
    Below (cost K w) (L*r) P ↔ P ∈ w240864 p depth K ω L := by
  erw [w240864,mem_restrictSupport_iff]
  change _ ↔ ∀ ⦃d⦄, d ∈ P.support → v957260 (dep:=depth) p ω d < L
  constructor
  · rintro ⟨n,q,lt⟩ d hd
    apply (mul_lt_mul_iff_left₀ hr).mp
    rw [← hw.weight]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (q d hd)) lt
  intro h
  by_cases hn : P.support.Nonempty
  · obtain ⟨d,hd,ma⟩ := Finset.exists_max_image P.support (Finsupp.weight w) hn
    refine ⟨Finsupp.weight w d,ma,?_⟩
    rw [hw.weight]
    exact mul_lt_mul_of_pos_right (h hd) hr
  exact ⟨0,fun _ t => (hn ⟨_,t⟩).elim,by simp [mul_pos hL hr]⟩

omit [Fact p.Prime] in
theorem above_iff (hw : Normal p w ω r) (hr : 0 < r) (hL : 0 ≤ L) :
    Above (order K w) (L*r) P ↔ P ∈ w518310 p depth K ω L := by
  erw [w518310,mem_restrictSupport_iff]
  change _ ↔ ∀ ⦃d⦄, d ∈ P.support → L < v957260 (dep:=depth) p ω d
  constructor
  · rintro ⟨n,q,lt⟩ d hd
    apply (mul_lt_mul_iff_left₀ hr).mp
    rw [← hw.weight]
    exact lt_of_lt_of_le lt (Nat.cast_le.mpr (q d hd))
  intro h
  refine ⟨⌊L*r⌋₊+1,?_,by push_cast;exact Nat.lt_floor_add_one _⟩
  intro d hd
  apply Nat.succ_le_of_lt
  apply (Nat.floor_lt (mul_nonneg hL hr.le)).mpr
  rw [hw.weight]
  exact mul_lt_mul_of_pos_right (h hd) hr

omit [Fact p.Prime] in
theorem mem_closed (h : P ∈ w240864 p depth K ω L) :
    P ∈ w271546 p depth K ω L := by
  erw [w240864,mem_restrictSupport_iff] at h
  erw [w271546,mem_restrictSupport_iff]
  intro d hd
  change v957260 p ω d ≤ L
  exact le_of_lt (h hd)

theorem ordinary (hL : 0 < L) :
    Below (cost K (standard p)) (L*p) P ↔ P ∈ w722469 p depth K L :=
  below_iff (plain_normal p) (by exact_mod_cast (Fact.out : p.Prime).pos) hL

theorem weighted (hL : 0 < L) :
    Below (cost K (tau p)) (L*p*38500000) P ↔ P ∈ w240864 p depth K heights L := by
  have hp := (Fact.out : p.Prime).pos
  rw [mul_assoc]
  exact below_iff (tau_normal p) (by positivity) hL

theorem vanish (a : Point p K) (T : Finset Axis) (hL : 0 ≤ L) :
    Above (translated T a) (L*p) P ↔ P ∈ w084218 depth K a (w502878 T) L :=
  above_iff (P:=translate a P) (set_normal p T)
    (by exact_mod_cast (Fact.out : p.Prime).pos) hL

theorem grid_vanish {J : Type} (g : J → Point p K) (hL : 0 ≤ L) :
    Above (tests g).grid (L*p) P ↔
      ∀ j, P ∈ w084218 depth K (g j) (w502878 Finset.univ) L := by
  constructor
  · rintro ⟨n,t,b⟩ j
    exact (vanish _ _ hL).mp ⟨n,t j,b⟩
  intro h
  have hp := (Fact.out : p.Prime).pos
  refine ⟨⌊L*p⌋₊+1,?_,by push_cast;exact Nat.lt_floor_add_one _⟩
  intro j
  obtain ⟨n,t,b⟩ := (vanish _ _ hL).mpr (h j)
  exact (translated _ (g j)).mono t
    (Nat.succ_le_of_lt ((Nat.floor_lt (mul_nonneg hL (by positivity))).mpr b))

end ErdosWoods.Three.Bridge
