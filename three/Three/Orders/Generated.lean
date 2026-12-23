import Three.Orders.Layer

/-!
# Lifting membership from a regular fiber

The span over K[X] of the low-degree solutions is saturated at the
evaluation point. A two-step equality of specialization spaces makes
this span stable under the differential operator.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p q b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

variable {M : Rows K} {x : K}

structure Stable (M : Rows K) (x : K) (p : ℕ) (f : K[X]) : Prop where
  regular : ∀ {P}, C (X-C x) * P ∈ M → P ∈ M
  op : ∀ {P}, P ∈ M → step p f P ∈ M

/-- The span of the low-degree elements of the original module. -/
inductive Generated (M : Rows K) (p h : ℕ) : K[X][Y] → Prop
  | low {P : K[X][Y]} (mem : P ∈ M) (fit : Bound p h P) : Generated M p h P
  | add {P Q : K[X][Y]} (a : Generated M p h P) (b : Generated M p h Q) : Generated M p h (P+Q)
  | scale (c : K[X]) {P : K[X][Y]} (a : Generated M p h P) : Generated M p h (C c*P)

namespace Generated

theorem sub (a : Generated M p h P) (b : Generated M p h Q) :
    Generated M p h (P-Q) := by
  rw [show P-Q = P+C (-1)*Q by rw [map_neg,map_one]; ring]
  exact a.add (scale (-1) b)

theorem decompose (x : K) (a : Generated M p h P) :
    ∃ A ∈ M, Bound p h A ∧ ∃ B, Generated M p h B ∧ P = A + C (X-C x)*B := by
  induction a with
  | @low P mem fit => exact ⟨P,mem,fit,0,.low M.zero_mem (Bound.zero p h),by simp⟩
  | add _ _ ih jh =>
    obtain ⟨A,ma,ba,B,gb,rfl⟩ := ih
    obtain ⟨D,md,bd,E,ge,rfl⟩ := jh
    exact ⟨_,M.add_mem ma md,ba.add bd,_,gb.add ge,by ring⟩
  | scale c _ ih =>
    obtain ⟨A,ma,ba,B,gb,rfl⟩ := ih
    have dvd : X-C x ∣ c - C (c.eval x) := dvd_iff_isRoot.mpr (by simp [IsRoot])
    obtain ⟨d,hd⟩ := dvd
    refine ⟨_,scale_mem (C (c.eval x)) ma,ba.scalar _,_,
      (scale d (.low ma ba)).add (scale c gb),?_⟩
    have e : C c - CC (c.eval x) = C (X-C x) * C d := by rw [← map_mul,← hd,map_sub]
    linear_combination A * e

theorem specialize (x : K) (a : Generated M p h P) : atX x P ∈ layer M x p h := by
  obtain ⟨A,ma,ba,B,_,rfl⟩ := a.decompose x
  exact ⟨A,ma,ba,by simp⟩

theorem cancel (s : Stable M x p f) (a : Generated M q h (C (X-C x) * P)) :
    Generated M q h P := by
  obtain ⟨A,ma,ba,B,gb,e⟩ := a.decompose x
  have z := congrArg (atX x) e
  simp only [map_mul,atX_C,eval_sub,eval_X,eval_C,sub_self,map_zero,zero_mul,
    map_add,add_zero] at z
  obtain ⟨Q,rfl⟩ := atX_zero x z.symm
  have eq : P = Q+B := mul_left_cancel₀ (C_ne_zero.mpr (X_sub_C_ne_zero x)) (by
    rw [mul_add];exact e)
  rw [eq]
  exact add (.low (s.regular ma) (ba.divide.mono (by omega))) gb

private theorem extend (s : Stable M x p f) (flat : layer M x q (h+2) ≤ layer M x q h)
    (mem : P ∈ M) {n : ℕ} (small : n ≤ 2) (fit : Bound q (h+n) P) :
    Generated M q h P := by
  induction n generalizing P with
  | zero => exact .low mem (by simpa using fit)
  | succ n ih =>
    have w : atX x P ∈ layer M x q h := flat
      (show atX x P ∈ layer M x q (h+2) from ⟨P,mem,fit.mono (by omega),rfl⟩)
    obtain ⟨A,ma,ba,ea⟩ := w
    obtain ⟨B,e⟩ := atX_zero x (show atX x (P-A) = 0 by rw [map_sub,ea,sub_self])
    have m := M.sub_mem mem ma
    have d := fit.sub (ba.mono (Nat.le_add_right ..))
    rw [e] at m d
    have gb := ih (s.regular m) (by omega) (d.divide.mono (by omega))
    rw [sub_eq_iff_eq_add.mp e]
    exact add (scale _ gb) (.low ma ba)

theorem closed (pq : p ≤ q) (s : Stable M x p f) (flat : layer M x q (h+2) ≤ layer M x q h)
    (pp : 0 < p) (hf : f.natDegree ≤ 3) (a : Generated M q h P) :
    Generated M q h (step p f P) := by
  induction a with
  | low mem fit => exact extend s flat (s.op mem) le_rfl (fit.differential pq pp hf)
  | add _ _ ih jh => rw [step_add]; exact add ih jh
  | scale c g ih =>
    rw [step_scale]
    exact add (scale _ ih) (scale _ g)

end Generated
#print axioms Generated.cancel
#print axioms Generated.closed
end ErdosWoods.Three.Orders
