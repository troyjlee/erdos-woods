import OrdersGradientNode

/-!
# Passing from ambient products to projected finite shadows

Only the displayed congruences on the parent sector are needed. Both
the raw product and its field image can use fresh shadow coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I : Sector} {a : Angle} {s t H C J γ β : ℝ}

namespace Digit
variable {F D : Type} [Field F] [CommRing D] {N : ℕ} {p : Digit D F N}
variable {x w : Signal W D} {y z : ℕ → Signal W F}

variable [Finite D] [Finite F]
abbrev Seen (W : World L) (a : Angle) (H : ℝ) (x : Signal W D) : Prop :=
  W.Has (Probe.mask (I:=a.all) a.mid 0 (up H)) x

structure Projects (W : World L) (a : Angle) (H : ℝ) (x x' : Signal W D) : Prop where
  typed : W.Typed a.mid x'
  floor : W.At 0 x'
  seen : Seen W a H (x-x')

namespace Projects

theorem move {x' : Signal W D} (pr : Projects W a H x x')
    (ht : t ≤ H) (h : Seen W a t x) : Warm W a.mid t x' := by
  have hh : (Probe.tap (up t) : Probe L a.mid (fun _ => D)) ≤ Probe.tap (up H) :=
    Probe.tap_mono fun _ _ => by simpa using ht
  have k := (World.has_focus_iff (x:=x) a.mid_le hh pr.typed pr.seen).mp h
  exact ⟨pr.typed,pr.floor,(World.has_tap.mp k).2⟩

theorem map {x' : Signal W D} (pr : Projects W a H x x')
    {E : Type} [CommRing E] [Finite E] (f : D →+ E) :
    Projects W a H (fun i v => f (x i v)) (fun i v => f (x' i v)) := by
  refine ⟨pr.typed.map (fun _ => f),pr.floor.map (fun _ => f),?_⟩
  have hv := pr.seen.mask_map a.mid_le (fun _ => f)
  refine hv.congr (Eventually.of_forall fun i => funext fun v => ?_)
  exact map_sub f _ _

theorem sub {x' w' : Signal W D} (hx : Projects W a H x x') (hy : Projects W a H w w') :
    Projects W a H (x-w) (x'-w') := by
  refine ⟨hx.typed.sub hy.typed,hx.floor.sub hy.floor,?_⟩
  rw [sub_sub_sub_comm]
  exact hx.seen.sub hy.seen

end Projects

def mixed (N : ℕ) (y z : ℕ → Signal W F) (j : ℕ) : Signal W F :=
  fun i v => mix N (word y i v) (word z i v) j

theorem warm_mix {j : ℕ} (_hj : j < N)
    (g : ∀ i < N, Warm W a.left (C+γ-2*β*i) (y i))
    (h : ∀ i < N, Warm W a.right (C+γ-2*β*i) (z i))
    (slack : ∀ i < N, 2*a.η*(C-2*β*i) ≤ γ) :
    Seen W a (C-β*j) (mixed N y z j) := by
  let T : ℕ → ℕ → Signal W F := fun k l =>
    if k+l=j then y k * z l else 0
  have he : Seen W a (C-β*j)
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, T k l) := by
    refine World.has_sum fun k hk => World.has_sum fun l hl => ?_
    rw [Finset.mem_range] at hk hl
    dsimp only [T]
    split_ifs with eq
    · have gy := g k hk
      have gz := h l hl
      rw [show C+γ-2*β*k = C-2*β*k+γ by ring] at gy
      rw [show C+γ-2*β*l = C-2*β*l+γ by ring] at gz
      exact gy.combine gz (slack k hk) (slack l hl) (by rw [← eq]; push_cast; linarith)
        (· * ·)
    · exact World.has_zero
  apply he.congr
  refine Eventually.of_forall fun i => funext fun v => ?_
  simp [T,mixed,word,mix,ite_apply]

theorem next {x' : Signal W D} {y' : ℕ → Signal W F}
    (g : Gradient p W a.left (C+γ) (2*β) (2*J) x y)
    (h : Gradient p W a.right (C+γ) (2*β) (2*J) w z)
    (slack : 2*a.η*(C+2*J) ≤ γ) (hH : C+J ≤ H)
    (X : Projects W a H (x*w) x')
    (Y : ∀ i < N, Projects W a H (mixed N y z i) (y' i))
    (late : ∀ i, N ≤ i → y' i = 0) :
    Gradient p W a.mid C β J x' y' := by
  have h0 : 0 ≤ 2*J := g.boost
  have h1 : 2*J ≤ 2*β := g.step
  have bpos : 0 ≤ β := by linarith
  have le (i : ℕ) : C-β*i + J ≤ H := by
    linarith [mul_nonneg bpos (Nat.cast_nonneg (α:=ℝ) i)]
  refine ⟨by linarith,by linarith,fun i => ?_,fun i hi => ?_⟩
  · rcases lt_or_ge i N with hi|hi
    · apply (Y i hi).move (by linarith [le i])
      apply warm_mix hi (fun k _ => g.data k) (fun k _ => h.data k)
      intro k _
      apply le_trans _ slack
      exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg g.slope (Nat.cast_nonneg (α:=ℝ) k)])
        (by have := a.pos; positivity)
    · rw [late i hi]; exact Warm.const 0
  · exact ((X.map (p.front i)).sub ((Y i hi).map p.embed)).move (le i) (product_error g h slack hi)

#print axioms next
end Digit
end ErdosWoods.Comparison.Orders.Tree
