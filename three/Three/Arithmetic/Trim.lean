import P.M24522

/-!
# Keeping the size of the rule separate from the lift precision

The size parameter for the list of subexpressions can be smaller
than the parameter used to construct the lattice. The constants in
the error term are retained when the scope of a lattice is reduced.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}


abbrev Bounded := w541061.v724991
abbrev Allowed := w541061.w588642.v364617
abbrev Atom := w541061.w588642
abbrev LatticeData := w541061.w182208

def width (k : ℕ) : ℕ := 35*k^3

def delta (u : ℕ) : ℝ := 1/(1200*(u:ℝ)^6)

def rate (u : ℕ) := 100*u^3

theorem Allowed.mono (h : k ≤ u) (x : Atom T) (hx : Allowed T k x) :
    Allowed T u x := by
  refine ⟨hx.1,hx.2.1,hx.2.2.1.trans ?_,hx.2.2.2⟩
  gcongr

theorem bounded_mono (h : k ≤ u) (hk : Bounded T s k) : Bounded T s u :=
  ⟨hk.wf,hk.tau,hk.k.trans h,hk.A.trans (Nat.cast_le.mpr h),hk.e,hk.N,
    hk.w098071.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) s.w161285.le)⟩

theorem width_mono (h : k ≤ u) : width k ≤ width u :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- Restrict the allowed height of an atom and the number of leaves,
without paying again for the arithmetic approximation. -/
def restrict (h : k ≤ u) (B : LatticeData T s u dp (width u) ε) :
    LatticeData T s k dp (width k) ε where
  𝔏 := B.𝔏
  rk := B.rk
  val := B.val
  Ψ := B.Ψ
  io := B.io
  w899098 := B.w899098
  w599941 := B.w599941
  w101339 := B.w101339
  w699220 := B.w699220
  w315026 := B.w315026
  w144267 := B.w144267
  top := fun v x hx hw => B.top v x (hx.mono (Allowed.mono h)) (hw.trans (width_mono h))
  w853319 := B.w853319
  w983705 := fun v x hx => B.w983705 v x (Allowed.mono h x hx)
  con := B.con
  w060706 := fun r hr x y hx hy rx ry hw =>
    B.w060706 r hr x y (hx.mono (Allowed.mono h)) (hy.mono (Allowed.mono h))
      rx ry (hw.trans (width_mono h))

theorem delta_nonneg (u : ℕ) : 0 ≤ delta u := by unfold delta;positivity

theorem reduction_cost (hu : 1 ≤ u) :
    (6:ℝ)/(rate u:ℝ)^4 ≤ delta u := by
  have one : (1:ℝ) ≤ u := by exact_mod_cast hu
  have up : 0 < (u:ℝ) := lt_of_lt_of_le zero_lt_one one
  unfold delta rate
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow,← pow_mul]
  have le := pow_le_pow_right₀ one (by decide : 6 ≤ 3*4)
  linarith only [le,zero_le_one.trans (one_le_pow₀ (n:=6) one)]

#print axioms restrict
end ErdosWoods.Three.Arithmetic
