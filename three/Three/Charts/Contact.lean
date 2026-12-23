import Three.Charts.Mapping

/-! # Returning from the expanded tests to local relative lengths -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Charts
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)
open Volume (Scale)
open Arithmetic (Bounded Allowed Atom LatticeData)
variable {T : w673368} {s : Scale} {k m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open w403962.w300987 (w440872 w303583)
open Arithmetic (OriginBound)

namespace Test
variable (a : Test T w)

open Arithmetic (sites costs)
variable {p q : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}
variable {ζ : w075803.w745122 W T.n} {σ : ℝ}
variable {X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)}
variable {y y' : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}


theorem distance (wf : T.v855993) (L : LatticeData T s.base k dp w ε) (he : 0 ≤ ε)
    (low : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (fit : L.w784696 T (a.list s a₀) (@ζ) σ X (sites T p y'))
    (b : Bool) (x : Expr T)
    (hx : (expand T s true (a.src a₀) ⊓ expand T s b x) ∈ a.list s a₀) :
    |w919496.rel (value s L.val true (a.src a₀)) (value s L.val b x) -
      w919496.rel (Volume.realize s (@ζ) X σ y' (a.src a₀)) (Volume.realize s (@ζ) X σ y' x)| ≤
      2*(w*ε) := by
  have hs : expand T s true (a.src a₀) ∈ a.list s a₀ := List.mem_cons_self
  have size : ∀ z ∈ a.list s a₀, (w756867 z:ℝ)*ε ≤ w*ε :=
    fun z hz => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.each s a₀ wf z hz)) he
  have e₁ := (fit _ hs).trans (size _ hs)
  have e₂ := (fit _ hx).trans (size _ hx)
  rw [realized low true (a.src a₀), realized low b x]
  exact le_of_le_of_eq (w403962.w402382 (value s L.val true (a.src a₀))
    (value s L.val b x) _ _ (w*ε) (w*ε) e₁ e₂) (two_mul _).symm

private theorem perturb {c γ u v x y z x' y' z' : ℝ}
    (hc : 0 ≤ c) (h₁ : c ≤ 1) (hg : 0 ≤ γ) (h₂ : γ ≤ 1)
    (hx : |x - x'| ≤ 2*u) (hy : |y-y'| ≤ 2*u) (hz : |z-z'| ≤ 2*u)
    (h : (c-γ)*x ≤ c*(y+z)+v) :
    (c-γ)*x' ≤ c*(y'+z') + (v+6*u) := by
  have shift (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 2*u) : a*b ≤ 2*u :=
    (le_abs_self _).trans (by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb)
  have p : |c| ≤ 1 := by rwa [abs_of_nonneg hc]
  have ex := shift (γ-c) _ (abs_le.mpr ⟨by linarith,by linarith⟩) hx
  linarith only [h,ex,shift c _ p hy,shift c _ p hz]

/-- The arithmetic error bound is independent of the floor for the geometric scale. -/
theorem transferAt {η : ℝ} (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (ho : OriginBound T a₀) (he : 0 ≤ ε) (hj : 0 < J)
    (adm : w077423 T D J q y e)
    (lift : ∀ v, w093809 q ((p:ℤ)^T.n) (y v) (e v) (y' v))
    (L : LatticeData T s.base k (costs T y J) w ε)
    (fit : L.w784696 T (a.list s a₀) (@ζ) σ X (sites T p y'))
    (pay : 13*w*ε/s.base.N + 6*(w*ε) ≤ η) :
    w903476 T a₀ (fun x x' => w919496.rel (Volume.realize s (@ζ) X σ y' x)
      (Volume.realize s (@ζ) X σ y' x')) (costs T y J) 0 η := by
  have low := w403962.w300987.w732879 T D J q y e p y' h.wf adm lift
  have close := a.distance h.wf L he low fit
  obtain ⟨_,_,_,gp,_,_,weights⟩ := w303583 T h.wf k h.k _ a.mem
  obtain ⟨pos,le⟩ := w403962.w300987.w308184 T D J q y e h.wf hj adm _ a.mem _ a.fmem
  have fp := (weights _ a.fmem).1
  have main := perturb (mul_nonneg pos fp) ((mul_le_of_le_one_left fp le).trans a.price)
    gp a.cost (close false a.target (by simp [list])) (close false a.f.P (by simp [list]))
    (close true a.flag (by simp [list])) (a.relative L h hd ho he)
  intro r hr
  rw [a.single,List.mem_singleton] at hr
  subst r
  simp only [a.factor,List.map_singleton,List.sum_singleton,sub_zero]
  exact main.trans (add_le_add le_rfl pay)

theorem transfer (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (ho : OriginBound T a₀) (he : 0 ≤ ε) (hj : 0 < J)
    (adm : w077423 T D J q y e)
    (lift : ∀ v, w093809 q ((p:ℤ)^T.n) (y v) (e v) (y' v))
    (L : LatticeData T s.base k (costs T y J) w ε)
    (fit : L.w784696 T (a.list s a₀) (@ζ) σ X (sites T p y'))
    (pay : 13*w*ε/s.base.N + 6*(w*ε) ≤ 1/m) :
    w903476 T a₀ (fun x x' => w919496.rel (Volume.realize s (@ζ) X σ y' x)
      (Volume.realize s (@ζ) X σ y' x')) (costs T y J) 0 (1/m) := by
  exact a.transferAt h hd ho he hj adm lift L fit pay

#print axioms transfer
end Test
end ErdosWoods.Three.Charts
