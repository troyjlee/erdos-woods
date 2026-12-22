import SelectedTraceLayout
import SelectedNullEnergy

/-!
# Comparing arbitrary rational intervals to a common mesh

No regularity is needed for the increment function. Hence this works
for all the archimedean endpoint kernels as well as widths and lengths.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real

/-- On a grid of spacing 1/D, record values on cells [n/D,(n+1)/D). -/
def grid (D : ℝ) (N : ℕ) (f : ℕ → ℝ) (z : ℝ) :=
  if 1 ≤ D*z ∧ D*z < ↑(N+1:ℕ) then f ⌊D*z⌋₊ else 0

structure Represents {ι : Type} (D : ℝ) (N : ℕ) (f : ℕ → ℝ)
    (J : Finset ι) (a b t : ι → ℝ) : Prop where
  pos : 0 < D
  lt : ∀ i ∈ J, a i < b i
  hits : ∀ z, (∑ i ∈ J, if z ∈ Set.Ico (a i) (b i) then t i else 0) = grid D N f z

namespace Represents

variable {ι κ : Type} {D : ℝ} {N : ℕ} {f g : ℕ → ℝ} {J : Finset ι} {L : Finset κ}
  {a b t : ι → ℝ} {c d v : κ → ℝ}

theorem grid_hits (hD : 0 < D) (N : ℕ) (f : ℕ → ℝ) (z : ℝ) :
    grid D N f z = ∑ i ∈ range N,
      if z ∈ Set.Ico (↑(i+1:ℕ)/D) (↑(i+1+1:ℕ)/D) then f (i+1) else 0 := by
  have he (i : ℕ) : z ∈ Set.Ico (↑(i+1:ℕ)/D) (↑(i+1+1:ℕ)/D) ↔
      D*z ∈ Set.Ico (↑(i+1:ℕ):ℝ) ↑(i+1+1:ℕ) := by
    simp only [Set.mem_Ico,div_le_iff₀ hD,lt_div_iff₀ hD,mul_comm z]
  simp only [he,grid]
  split
  · next h => exact (Trace.unit_hits h.1 h.2 f).symm
  next h =>
    symm;refine sum_eq_zero fun i hi => ite_eq_right fun hx => h ?_
    exact ⟨le_trans (by exact_mod_cast Nat.succ_pos i) hx.1,
      lt_of_lt_of_le hx.2 (by exact_mod_cast Nat.succ_le_succ (mem_range.mp hi))⟩

theorem span (h : Represents D N f J a b t) (F : ℝ → ℝ) :
    (∑ i ∈ J, t i * (F (a i) - F (b i))) =
      rows N (fun n => f n * (F (n/D) - F (↑(n+1:ℕ)/D))) := by
  let S := (J.image a ∪ J.image b) ∪ ((range (N+2)).image fun i : ℕ => (i:ℝ)/D)
  obtain ⟨u,hu⟩ := Trace.interpolate S F
  rw [Trace.span_sum J a b t hu
    (fun i hi => mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hi)))
    (fun i hi => mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi))) h.lt,rows]
  rw [Trace.span_sum (range N) (fun i => (↑(i+1:ℕ):ℝ)/D) (fun i => ↑(i+1+1:ℕ)/D)
    (fun i => f (i+1)) hu
      (fun i hi => mem_union_right _ (mem_image_of_mem _ (mem_range.mpr
        (Nat.succ_lt_succ (Nat.lt_succ_of_lt (mem_range.mp hi))))))
      (fun i hi => mem_union_right _ (mem_image_of_mem _ (mem_range.mpr
        (Nat.succ_lt_succ (Nat.succ_lt_succ (mem_range.mp hi))))))
      (fun i _ => div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (i+1)) h.pos)]
  simp only [h.hits,grid_hits h.pos]

theorem mass (h : Represents D N f J a b t) :
    (∑ i ∈ J, t i * (1/a i - 1/b i)) = D * Null.mass N f := by
  rw [h.span (fun z => 1/z),Null.mass,← rows_mul]
  refine rows_congr fun n _ _ => ?_
  simp only [thick,div_div_eq_mul_div];ring

theorem length (h : Represents D N f J a b t) :
    (∑ i ∈ J, t i * (log (b i) - log (a i))) = Null.length N f := by
  have he := h.span (fun z => -log z)
  simp only [neg_sub_neg] at he
  rw [he,Null.length]
  exact rows_congr fun n hn _ => by
    rw [log_div (by positivity) h.pos.ne',log_div (by positivity) h.pos.ne',sub_sub_sub_cancel_right]

theorem arch (h : Represents D N f J a b t) (h' : Represents D N g L c d v) (k : Mode) :
    (∑ i ∈ J, ∑ j ∈ L, t i * v j *
      rect (kernel k) (1/b i) (1/a i) (1/d j) (1/c j)) = D * Null.arch k N f g := by
  let K (x y : ℝ) := kernel k (1/x) (1/y)
  let u (x : ℝ) := ∑ j ∈ L, v j * (K x (c j) - K x (d j))
  have he (x y : ℝ) : u x - u y =
      ∑ j ∈ L, v j * ((K x (c j)-K y (c j)) - (K x (d j)-K y (d j))) := by
    unfold u
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have ht : (∑ i ∈ J, ∑ j ∈ L, t i * v j *
      rect (kernel k) (1/b i) (1/a i) (1/d j) (1/c j)) =
      ∑ i ∈ J, t i * (u (a i) - u (b i)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [he,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold K rect;ring
  rw [ht,h.span,Null.arch,← rows_mul]
  refine rows_congr fun m _ _ => ?_
  rw [he,h'.span (fun z => K (m/D) z - K (↑(m+1:ℕ)/D) z),← rows_mul,← rows_mul]
  refine rows_congr fun n _ _ => ?_
  have hd (x : ℝ) : 1/(x/D) = D * (1/x) := by rw [div_div_eq_mul_div];ring
  simp only [K,hd,unitCost,rect,kernel_scale k h.pos];ring

end Represents
end ErdosWoods.Comparison.Orders.Null
