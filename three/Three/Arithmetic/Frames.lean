import Three.Arithmetic.Readout

/-!
# Matching integer lifts to the finite-field frames

Only k controls the number of leaves in the rule.
The prime choice and its precision depend on Q.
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


abbrev Query (T : w673368) := w689164 (Atom T)

def Frames (T : w673368) (s : w816080) (k w m D : ℕ) (J ε : ℝ)
    (xs : List (Query T)) : Prop :=
  ∀ M : ℤ, M ≠ 0 → v023688 M ≤ T.k*J →
    ∃ q : ℕ, q.Prime ∧ ¬(q:ℤ) ∣ M ∧ (q:ℝ) ≤ 2*J^10 ∧
      ∀ y e, w077423 T D J q y e →
      ∃ B : LatticeData T s k (costs T y J) w ε,
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p)
          (ζ : w075803.w745122 W T.n) (σ : ℝ)
          (X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)),
          ¬(p:ℤ) ∣ q*M ∧ w560388.v307400 ζ (σ^2) ∧
          w080701.w369767 (fun ω α => X α ω) ∧ (m:ℝ) ≤ σ ∧ σ^3 ≤ p ∧
          ∀ y', (∀ v, w093809 q ((p:ℤ)^T.n) (y v) (e v) (y' v)) →
            B.w784696 T xs ζ σ X (sites T p y')

theorem zmod_extend {r e j q : ℕ} {z z' : ℤ} (he : e ≤ j)
    (h : (q:ℤ)^e*z' ≡ z [ZMOD (r:ℤ)]) :
    (q:ZMod r)^j*(z':ZMod r) = ((z*(q:ℤ)^(j-e):ℤ):ZMod r) := by
  have h₁ := (ZMod.intCast_eq_intCast_iff _ _ r).mpr h
  push_cast at h₁ ⊢
  rw [← Nat.sub_add_cancel he,pow_add,mul_assoc,h₁,mul_comm,Nat.add_sub_cancel]

theorem operators {p q : ℕ} [NeZero (p^T.n)] (b : T.ι → ℕ) {y y' : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}
    (le : ∀ v i, e v i ≤ b i) (unit : IsUnit (q:ZMod (p^T.n)))
    (lift : ∀ v, w093809 q ((p:ℤ)^T.n) (y v) (e v) (y' v))
    (X : G.w536022 T.dep → w080701.w131897 → ZMod (p^T.n)) (v : T.V) :
    G.v099498 T.dep (sites T p y' v) (w900112 q b 0 X) =
      w900112 q b (w374670 q b y e v) X := by
  apply w826137 b _ X unit
  intro i
  exact zmod_extend (le v i) (by rw [Nat.cast_pow];exact lift v i)

theorem not_dvd_mul {P q : Nat.Primes} {M : ℤ} (ne : P ≠ q)
    (avoid : ¬ ((P:ℕ):ℤ) ∣ M) : ¬ ((P:ℕ):ℤ) ∣ (q:ℕ)*M := by
  intro hit
  rcases (Nat.prime_iff_prime_int.mp P.property).dvd_or_dvd hit with h|h
  · exact ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.property q.property).mp
      (Int.natCast_dvd_natCast.mp h)))
  exact avoid h

theorem lower_scale {n : ℕ} {K : w444176 d n} (h : K.w919035)
    (le : 2*m ≤ K.Q^60) : (m:ℝ) ≤ K.w338779 := by
  have h' : 2*(m:ℝ) ≤ K.w014017 := le_trans (by exact_mod_cast le) h.w212723
  linarith only [h',h.w797536.1,Nat.cast_nonneg (α:=ℝ) m]

theorem upper_scale {n : ℕ} {K : w444176 d n} (h : K.w919035)
    {P : Nat.Primes} (hp : P ∈ K.level.w473136) : K.w338779^3 ≤ (P:ℕ) := by
  refine le_trans (pow_le_pow_left₀ h.w604020.le ?_ 3) (h.w599225 P hp).1
  linarith only [h.w355061,h.w797536.2]

end ErdosWoods.Three.Arithmetic
