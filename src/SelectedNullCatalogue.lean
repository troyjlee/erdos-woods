import SelectedNullBook
import SpectralCore

/-!
# Simultaneous generators for the rational core layout

The alphabet and its estimates are independent of the truncation
length, of the requested orders and of the size of the symmetric power.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount OAI.NumberTheory.Beal ErdosWoods.Comparison.Four.Spectral
variable {s : Size} (A : Layout s)

structure Fits (B : Book A.Label) (H ε : ℝ) : Prop where
  clearance : A.domain.hi ≤ H
  agrees : ∀ y c x, 0 ≤ x → x ≤ H →
    B.gain y c x = if y.1 = c ∧ x ∈ y.2.val then 1 else 0
  tail : Cheap (exterior A.domain.hi (fun c x => ∑ y, (B.gain y c x:ℝ))) ε

theorem catalogue (hA : A.Rational) {H ε : ℝ} (hH : A.domain.hi ≤ H) (hε : 0 < ε) :
    ∃ B : Book A.Label, Fits A B H ε := by
  let δ := ε / (Fintype.card A.Label + 1 : ℝ)
  have hd : 0 < δ := by unfold δ;positivity
  have one (y : A.Label) := generator y.1 (hA y.2).1 (hA y.2).2
    ((Band.le_iff.mp (A.cells.under _ y.2.property)).1.trans' A.start.ge)
    y.2.val.lt (Band.le_iff.mp (A.cells.under _ y.2.property)).2 H hd
  choose f hf using one
  choose L M hdif using (fun y => (hf y).built)
  have hv (y : A.Label) (c : Bool) (x : ℝ) (hx : 0 ≤ x) :
      total (M y) c x ≤ total (L y) c x := by
    have hh := (hf y).nonneg c x hx
    rw [hdif y c x hx,← total_eq _ _ hx,← total_eq _ _ hx,sub_nonneg] at hh
    exact_mod_cast hh
  let B : Book A.Label := ⟨L,M,hv⟩
  have eg (y : A.Label) (c : Bool) (x : ℝ) (hx : 0 ≤ x) :
      (B.gain y c x:ℝ) = f y c x := (B.gain_cast y c hx).trans (hdif y c x hx).symm
  refine ⟨B,hH,?_,?_⟩
  · intro y c x hx h
    have he := (eg y c x hx).trans ((hf y).core c x hx h)
    rw [Band.mem_iff]
    split_ifs at * <;> exact_mod_cast he
  have ht := Cheap.total (f:=fun y => exterior A.domain.hi (f y)) (ε:=fun _ => δ)
    fun y => (hf y).cost
  refine (ht.bound (δ:=ε) ?_).mono ?_
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    rw [show δ = ε / (Fintype.card A.Label+1:ℝ) from rfl,
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  intro c x hx
  simp only [exterior,eg _ _ _ hx]
  split <;> simp

variable {A} {B : Book A.Label} {H ε : ℝ}

theorem Fits.on_core (h : Fits A B H ε) (q : A.Label → ℕ) (z : A.Label)
    {x : ℝ} (hx : x ∈ z.2.val) :
    B.apply q z.1 x = q z := by
  have hx' := A.cells.under _ z.2.property hx
  refine B.single _ _ fun y => ?_
  rw [h.agrees _ _ _ (A.domain.mem_pos hx').le (hx'.2.le.trans h.clearance)]
  by_cases he : y = z
  · subst y;simp [hx]
  have hh : ¬(y.1 = z.1 ∧ x ∈ y.2.val) := fun h => he (A.apart _ _ h.1 x h.2 hx)
  simp [hh,he]

theorem Fits.gap (h : Fits A B H ε) (q : A.Label → ℕ) (c : Bool) {x : ℝ}
    (hx : A.domain.hi ≤ x) (hh : x ≤ H) : B.apply q c x = 0 := by
  refine sum_eq_zero fun y _ => ?_
  have hn : x ∉ y.2.val := fun hy => (A.cells.under _ y.2.property hy).2.not_ge hx
  simp [h.agrees _ _ _ (A.domain.hi_pos.le.trans hx) hh,hn]

theorem Fits.bound (h : Fits A B H ε) (m : ℕ) :
    Cheap (exterior A.domain.hi (fun c x => (B.apply (fun _ => m) c x:ℝ))) (m*ε) := by
  refine (h.tail.times (Nat.cast_nonneg (α:=ℝ) m)).mono ?_
  intro c x _
  simp only [exterior,Book.apply,Nat.cast_sum,Nat.cast_mul]
  split <;> simp [mul_sum]

end ErdosWoods.Comparison.Orders.Null
