import SelectedNullPairing

/-!
# Scalar sampling of an arbitrary core test
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Haar Discount Radicals OAI.NumberTheory.Beal Real
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {s : Size} {F : Layout s} {D H N : ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}


theorem Paired.add {u w : Bool → F.Piece → ℕ} {f g : Mode → ℕ → ℝ}
    (h : Paired F u D H N f) (k : Paired F w D H N g) :
    Paired F (u+w) D H N (f+g) := by
  refine ⟨h.outer,fun r n hn => by simp [h.low _ _ hn,k.low _ _ hn],
    fun r => ⟨(h.represents r).pos,(h.represents r).lt,fun z => ?_⟩⟩
  have hg : grid D (D*H*N) ((f+g) r) z = grid D (D*H*N) (f r) z + grid D (D*H*N) (g r) z := by
    simp only [grid,Pi.add_apply];split <;> simp
  rw [hg,← (h.represents r).hits,← (k.represents r).hits,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [stripe,component,Pi.add_apply,Nat.cast_add]
  split <;> ring

variable (F) (w : Bool → F.Piece → ℕ)

def tap (D : ℕ) (k : Mode) (n : ℕ) : ℝ :=
  F.step (stripe F w k) ((n:ℝ)/D)

theorem step_low (k : Mode) {z : ℝ} (hz : z < 1) :
    F.step (stripe F w k) z = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right fun h =>
    hz.not_ge (F.start.ge.trans (F.cells.under _ i.property h).1)

theorem tap_small (k : Mode) {R : ℝ} (hr : 0 ≤ R)
    (hw : ∀ b i, (w b i:ℝ) ≤ R) (n : ℕ) : |tap F w D k n| ≤ R := by
  rw [tap]
  by_cases h : (n:ℝ)/D ∈ F.domain
  · obtain ⟨i,hi,hx⟩ := F.cells.cover _ h
    let j : F.Piece := ⟨i,hi⟩
    rw [F.step_here _ (I:=j) hx]
    have h₀ := hw false j
    have h₁ := hw true j
    have h₂ : (0:ℝ) ≤ w false j := by positivity
    have h₃ : (0:ℝ) ≤ w true j := by positivity
    rw [abs_le,stripe,component]
    cases k <;> norm_num [Mode.sign] <;> constructor <;> linarith
  have h₀ : F.step (stripe F w k) ((n:ℝ)/D) = 0 :=
    sum_eq_zero fun i _ => ite_eq_right fun e => h (F.cells.under _ i.property e)
  rwa [h₀,abs_zero]

variable (o : Outer F D H N)
  (tail : ∀ i : F.Piece, (↑(H*N:ℕ):ℝ) ≤ 2*i.val.lo → ∀ b, w b i = 0)
include o tail

theorem step_high (k : Mode) {z : ℝ} (hz : (↑(H*N:ℕ):ℝ) ≤ z) :
    F.step (stripe F w k) z = 0 := by
  refine sum_eq_zero fun i _ => ?_
  split
  next h =>
    have h₀ := tail i (hz.trans (o.narrow i _ i.val.lo_mem z h).le)
    simp [stripe,component,h₀]
  rfl

theorem tap_end (k : Mode) : tap F w D k (D*H*N) = 0 := by
  have hd : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr o.resolution.ne'
  rw [tap,Nat.mul_assoc,Nat.cast_mul,mul_div_cancel_left₀ _ hd]
  exact step_high F w o tail k le_rfl

theorem tapped : Paired F w D H N (tap F w D) := by
  have hd : (0:ℝ)<D := by exact_mod_cast o.resolution
  refine ⟨o,fun k n hn => step_low F w k
    ((div_lt_one hd).mpr (by exact_mod_cast hn)), fun k => ?_⟩
  have h := o.profile (f:=tap F w D k) (v:=F.step (stripe F w k))
    (fun _ _ h => step_low F w k h) (fun _ h _ => step_high F w o tail k h)
    (fun x hx => o.resolves.step o.resolution _ (by positivity) hx
      (by rw [mul_div_cancel₀ _ hd.ne',Nat.floor_natCast]))
  have e : (fun i : F.Piece => F.step (stripe F w k) i.val.lo) = stripe F w k :=
    funext fun i => F.step_here _ i.val.lo_mem
  rwa [e] at h

#print axioms tapped
end ErdosWoods.Comparison.Orders.Null
