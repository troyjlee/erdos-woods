import OrdersVectorMix

/-!
# Propagating enhanced digit accuracy through the field tree

The same warm threshold B₀ is imposed at all leaves, so it suffices
to obtain each actual leaf from the taps at *all* local factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

variable {W : World L} {H c d b α β γ : ℝ}
namespace Batch
variable {P : Batch L I n F}

variable {N : ℕ} {v w : Signal W (Fin n → F)}
variable {x : Signal W P.X}

variable {D : Type} [CommRing D] [Finite D] {p : Digit D F N}
variable {q : Signal W D} {M e η B₀ J r U : ℝ}

namespace Walk


def Within (η : ℝ) : ℕ → {I : Sector} → {n : ℕ} → {P : Batch L I n F} → Walk H P → Prop
  | _, _, _, _, .leaf _ _ => True
  | 0, _, _, _, .fork _ _ => False
  | m+1, _, _, _, .fork (a:=a) l r => a.η = η ∧ l.Within η m ∧ r.Within η m

def Attests (p : Digit D F N) (B₀ U : ℝ) :
    {I : Sector} → {n : ℕ} → {P : Batch L I n F} → Walk H P →
      Signal W P.X → Signal W D → Prop
  | _, _, _, .leaf I n, w, x =>
    Warm W I B₀ x ∧
      ∀ j : Fin n, Warm W I U ((fun i z => p.readDigit (x i z) j) - (fun i z => w i z j))
  | _, _, _, .fork (a:=a) l r, w, x =>
    ∃ y z, l.Attests p B₀ U (fun i v => (w i v).1.1) y ∧
      r.Attests p B₀ U (fun i v => (w i v).1.2) z ∧
      Digit.Projects W a U (y*z) x

theorem steep {m : ℕ} (T : Walk H P) (ht : T.Within η m)
    (ha : T.Attests p B₀ (H+c) x q) (hs : W.Sees (T.tune c d b) x)
    (hn : n ≤ N) (hγ : 2*η*M ≤ γ) (h₀ : 0 ≤ γ) (he : e + m*γ ≤ d)
    (hd : d ≤ b*n) (hd' : d + 2*B₀ ≤ M) (hh : M ≤ H+c)
    (bo : 0 ≤ J) (step : J ≤ b) (ok : 2^m*J ≤ B₀) :
    Digit.Gradient p W I e b J q (vector (response P x)) := by
  induction T generalizing m q J e b with
  | leaf I n =>
    rw [Attests] at ha
    have he' : e ≤ d := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h₀]
    have hj := (le_mul_of_one_le_left bo
      (one_le_pow₀ (n:=m) (show (1:ℝ) ≤ 2 by norm_num))).trans ok
    apply Digit.linked (H:=H+c) (n:=n) bo step (by linarith) (ha.1.cool (by linarith))
    · intro i hi
      let j : Fin n := ⟨i,hi⟩
      rw [show i = j.val from rfl,vector_lo]
      have hw := World.assigns_atom.mp hs.assigns
      have hj' := (leaf_sees hs.assigns).mp hs j
      exact ⟨hw.1.map (fun _ y => y j),hw.2.map (fun _ y => y j),
        hj'.cool (by simp; linarith)⟩
    · intro i hi
      let j : Fin n := ⟨i,hi⟩
      rw [show i = j.val from rfl,vector_lo]
      exact ha.2 j
    · exact fun i hi => vector_hi _ hi
  | @fork a n P Q l r il ir =>
    cases m with
    | zero => exact False.elim ht
    | succ m =>
      rw [Within] at ht
      rw [Attests] at ha
      obtain ⟨y,z,hy,hz,hq⟩ := ha
      obtain ⟨sy,sz,_⟩ := (pair_sees l r hs.assigns).mp hs
      have hk : 2^m*(2*J) ≤ B₀ := by rw [pow_succ] at ok; rwa [← mul_assoc]
      have he' : e+γ + m*γ ≤ d := by push_cast at he; linarith
      have hd₁ : d ≤ 2*b*n := by push_cast at hd; linarith
      have sg : 2*a.η*(e+2*J) ≤ γ := by
        have he'' : e ≤ d := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h₀]
        have hj := (le_mul_of_one_le_left (show 0 ≤ 2*J by positivity)
          (one_le_pow₀ (n:=m) (show (1:ℝ) ≤ 2 by norm_num))).trans hk
        have := a.pos
        apply le_trans (mul_le_mul_of_nonneg_left (show e+2*J ≤ M by linarith)
          (show 0 ≤ 2*a.η by positivity))
        rwa [ht.1]
      have up := (le_mul_of_one_le_left bo
        (one_le_pow₀ (n:=m+1) (show (1:ℝ) ≤ 2 by norm_num))).trans ok
      refine Digit.next
        (il ht.2.1 hy sy (by omega) he' hd₁ (by positivity) (by linarith) hk)
        (ir ht.2.2 hz sz (by omega) he' hd₁ (by positivity) (by linarith) hk)
        sg (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h₀])
        hq (fun i _ => projects l r hs (by omega) i) ?_
      exact fun i hi => vector_hi _ (hn.trans hi)

#print axioms steep
end Walk
end Batch
end ErdosWoods.Comparison.Orders.Tree
