import OrdersTreeSteep

/-!
# Ascending gradients on the field side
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


theorem tune_mono (T : Walk H P) (hd : e ≤ d) : T.tune c e b ≤ T.tune c d b := by
  apply Read.le_iff.mpr
  intro W w hw
  induction T generalizing b with
  | leaf =>
    erw [leaf_sees hw.assigns]
    exact fun i => ((leaf_sees hw.assigns).mp hw i).cool (by simp;linarith)
  | fork l r il ir =>
    obtain ⟨hl,hr,h⟩ := (pair_sees l r hw.assigns).mp hw
    exact (pair_sees l r hw.assigns).mpr ⟨il _ hl,ir _ hr,h⟩

theorem rising {m : ℕ} (T : Walk H P) (ht : T.Within η m)
    (hs : W.Sees (T.tune c d b) x)
    (hn : n ≤ N) (hγ : 2*η*M ≤ γ) (h₀ : 0 ≤ γ) (he : e + m*γ ≤ d)
    (bd : d ≤ M) (hd : d + 2^m*(-b)*N ≤ M) (hh : M ≤ H+c) :
    ∀ j < N, Warm W I (e-b*j) (vector (response P x) j) := by
  induction T generalizing m e b with
  | leaf I n =>
    intro j _
    rcases lt_or_ge j n with hj|hj
    · let i : Fin n := ⟨j,hj⟩
      rw [show j = i.val from rfl,vector_lo]
      have hw := World.assigns_atom.mp hs.assigns
      have hi := (leaf_sees hs.assigns).mp hs i
      exact ⟨hw.1.map (fun _ y => y i),hw.2.map (fun _ y => y i),
        hi.cool (by simp; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h₀])⟩
    · rw [vector_hi _ hj]
      exact Warm.const 0
  | @fork a n P Q l r il ir =>
    cases m with
    | zero => exact False.elim ht
    | succ m =>
      rw [Within] at ht
      obtain ⟨hl,hr,_⟩ := (pair_sees l r hs.assigns).mp hs
      have he' : e+γ + m*γ ≤ d := by push_cast at he; linarith
      have hd' : d + 2^m * (-(2*b)) * N ≤ M := by rw [pow_succ] at hd; linarith
      have bound (k : ℕ) (hk : k < N) : e-2*b*k ≤ M := by
        rcases le_total 0 b with hb|hb
        · linarith [mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) k),
            mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h₀]
        have en : 0 ≤ -(2*b) := by linarith
        have em := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left en
          (one_le_pow₀ (n:=m) (show (1:ℝ) ≤ 2 by norm_num))) (Nat.cast_nonneg (α:=ℝ) N)
        linarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ N by exact_mod_cast hk.le) en,
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h₀]
      intro j hj
      have htop : e-b*j ≤ H+c := by
        linarith [bound j hj,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h₀]
      apply (projects l r hs (N:=N) (by omega) j).move htop
      apply Digit.warm_mix hj
        (il ht.2.1 hl (by omega) he' hd')
        (ir ht.2.2 hr (by omega) he' hd')
      intro k hk
      have := a.pos
      exact (mul_le_mul_of_nonneg_left (bound k hk) (by positivity)).trans (by rwa [ht.1])

theorem play_le {m : ℕ} (T : Walk H P) (ht : T.Within η m)
    (hγ : 2*η*M ≤ γ) (h₀ : 0 ≤ γ) (he : e + m*γ ≤ d)
    (bd : d ≤ M) (hd : d + 2^m*(-b)*n ≤ M) (hh : M ≤ H+c) (hd₀ : 0 ≤ d) :
    play T c 0 b e ≤ T.tune c d b := by
  refine sup_le (T.tune_mono hd₀) (Read.le_iff.mpr fun W w hw => ?_)
  rw [chords_iff hw.assigns,zero_add]
  intro j
  have hj := T.rising ht hw le_rfl hγ h₀ he bd hd hh j.val j.isLt
  rw [vector_lo] at hj
  exact hj.high

#print axioms play_le
end Walk
end Batch
end ErdosWoods.Comparison.Orders.Tree
