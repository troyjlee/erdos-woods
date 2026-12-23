import Three.Arithmetic.Frames

/-!
# The arithmetic lattice and its realization on the selected queries

Only the atoms actually tested must be related to the evaluations
modulo p. The smaller width is enough for every comparison of lengths.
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

open w357961.w903466
open w403962.w816080 (w444176 w374670 w900112 w193822 w062109 w826137
  w564372 v235887)

variable {A : v746865} {d : v622112 A}

variable {K : w444176 d T.n} {a : v235887 K T.dep T.τ}
variable {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}



def send (a : v235887 K T.dep T.τ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) :
    Atom T → G.v995607 T.dep (T.ι → ℤ) :=
  G.v995607.map (fun v : w541061.w300491 T => w374670 a.q a.w734448 y e v.1)

def FitsFrame (a : v235887 K T.dep T.τ) (V : a.v295377) (s : w816080) (k w : ℕ) (ε : ℝ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop :=
  ∃ B : LatticeData T s k (costs T y K.J) w ε, ∀ x : Query T,
    w919496.val (x.eval B.val) = w919496.val ((x.map (send a y e)).eval V.w130487)

theorem fits_frame (a : v235887 K T.dep T.τ) (V : a.v295377)
    (hK : K.w141924) (hk : Bounded T s k) (hu : k ≤ u) (hr : K.Q = rate u) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22)
    (budget : K.Q^12 ≤ D) (adm : w077423 T D K.J a.q y e)
    (ok : ∀ r ∈ T.rules, a.w655499 r.ω) :
    FitsFrame a V s k (width k) (delta u) y e := by
  obtain ⟨L,h⟩ := V.w291609 T s u D y e hK (w510588 (bounded_mono hu hk)) hr budget narrow adm ok
  exact ⟨restrict hu (w144041 L),h⟩

theorem send_valid {xs : List (Query T)}
    (small : ∀ x ∈ xs, x.v783589 (Allowed T k))
    (adm : ∀ v, a.v732368 (w374670 a.q a.w734448 y e v)) :
    ∀ x ∈ xs.map (·.map (send a y e)), x.v783589 a.w736792 := by
  intro x h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact w689164.v783589.v011456 (q:=fun i => a.w736792 (send a y e i))
    (q':=a.w736792) (g:=fun i => .atom (send a y e i))
    (fun _ h => h) ((small z hz).mono (fun i hi => ⟨adm i.y.1,hi.1,hi.2.1⟩))

theorem send_width {xs : List (Query T)} (le : (xs.map w756867).sum ≤ K.Q) :
    ((xs.map (·.map (send a y e))).map w756867).sum ≤ K.Q := by
  simpa only [List.map_map,Function.comp_def,w935253] using le

theorem framed_eval {P : Nat.Primes} [NeZero ((P:ℕ)^T.n)]
    (Z : G.w536022 T.dep → w080701.w131897 → ZMod ((P:ℕ)^T.n))
    (unit : IsUnit ((a.q:ℕ):ZMod ((P:ℕ)^T.n)))
    (le : ∀ v i, e v i ≤ a.w734448 i) {y' : T.V → T.ι → ℤ}
    (lift : ∀ v, w093809 a.q (((P:ℕ):ℤ)^T.n) (y v) (e v) (y' v)) (x : Query T) :
    (x.map (send a y e)).eval (fun i => a.w696550 i.y i.s i.t (i.β*K.w338779) P Z) =
    (x.map (G.v995607.map (fun v : w541061.w300491 T => sites T P y' v.1))).eval
      (G.w616971 (K.level.w530544 P) (w900112 a.q a.w734448 0 Z) K.w338779) := by
  rw [w689164.v803917,w689164.v803917]
  congr 1
  funext i
  exact congrArg
    (fun U => (K.level.w530544 P U (G.wt T.dep i.s i.t)).step (i.β*K.w338779))
    (operators (T:=T) _ le unit lift Z i.y.1).symm

#print axioms fits_frame
end ErdosWoods.Three.Arithmetic
