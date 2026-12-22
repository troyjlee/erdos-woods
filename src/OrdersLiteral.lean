import OrdersMeasure

/-!
# Restriction to the arithmetic alphabet

The full tuple on a simple band already has the same capacity after
restriction to the literal residue rings. The contraction of defects under
pullback gives the same conclusion for every subprobe. This permits one
restriction after the tests of all the disjoint subbands have been joined.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical

variable {n : ℕ} {D : Band} {c : ℝ}
variable {F : Jets.Slot p K → Pairing P.R} {N M A B : Pairing P.R}
variable {l h : List (Jets.Slot p K)}

variable {r : Type} [Fintype r] {f : Strip b}
variable {Y Z : BProbe L I (fun i => r → T.X i)}

def literals (r : Type) (i : ι) :=
  diag (fun _ : r => T.lit) i

theorem restrict (hs : g.Simple) (h : Y ≤ ambient T I r g) :
    (Y.pull (literals T r)).cap = Y.cap := by
  refine cap_pull_sub _ h ?_
  rw [ambient,show literals T r = diag (fun _ : r => T.lit) from rfl, bundle_diag, cap_bundle,
    cap_bundle]
  simp only [T.cap_lit_F I hs]

theorem gallery_le (F : Jets.Slot p K → Pairing P.R) (l h : List (Jets.Slot p K))
    (n : ℕ) (g : Strip b) :
    gallery T I F l h n g ≤ ambient T I (Rows n) g := by
  refine Finset.sup_le fun s _ => Finset.sup_le fun a _ => read_le T I s _ _ g

theorem literal {x : ℝ} {y : ℕ → ℝ} (hN : History P F l N x y)
    (hF : ∀ i, P.ev i (F i).det ≠ 0)
    (hs : ∀ s ∈ l++h, s.1 ≤ b.shifts) (hb : 2*(n*l.length+h.length) ≤ b.n)
    (hg : g.High D (expense P F l h x n)) (simple : g.Simple) :
    ((gallery T I F l h n g).pull (literals T (Rows n))).cap =
      volumeWeight l h n * g.area - D.width * expense P F l h x n := by
  rw [restrict T I simple (gallery_le T I F l h n g)]
  exact ((measured T I hN hF hs hb).measure hg).2

theorem ambient_sup (r : Type) [Fintype r] (f g : Strip b) :
    ambient T I r (f ⊔ g) = ambient T I r f ⊔ ambient T I r g := by
  apply le_antisymm
  · refine bundle_le_iff.mpr fun a => ?_
    rw [T.F_sup, pull_sup]
    exact sup_le_sup (member (fun _ => T.F I f) a) (member (fun _ => T.F I g) a)
  exact sup_le (ambient_mono T I r le_sup_left) (ambient_mono T I r le_sup_right)

theorem ambient_cap (r : Type) [Fintype r] (g : Strip b) :
    (ambient T I r g).cap =
      Fintype.card r * (b.n * (Module.finrank ℚ K * g.area)) := by
  rw [ambient, cap_bundle]
  simp [Frame.cap_F]

theorem disjoint_cap (hf : Y ≤ ambient T I r f) (hg : Z ≤ ambient T I r g)
    (h : Disjoint f g) : (Y ⊔ Z).cap = Y.cap + Z.cap := by
  have he := cap_modular (ambient T I r f) (ambient T I r g)
  rw [← ambient_sup T I, ambient_cap, ambient_cap, ambient_cap, Strip.area_sup h] at he
  have hm := cap_mono (inf_le_inf hf hg)
  linarith only [he,hm,cap_nonneg (Y ⊓ Z),cap_modular Y Z]

#print axioms literal
#print axioms disjoint_cap
end ErdosWoods.Comparison.Orders.Jet
