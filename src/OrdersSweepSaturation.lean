import OrdersSweepJoint

/-!
# Saturated lifts on a full simple family

At low energy, every shifted block becomes the same ordinary congruence
tap. The resulting full reading recovers the entire product alphabet.
Interpolation propagates the exact cost to the desired energy, allowing
the lift to depend on the auxiliary residues.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Finset
open scoped Classical

variable {A : Type} [Fintype A]

namespace Bands
variable (B : Bands p A)

variable {V : Type} [Finite V] [AddCommGroup V]


abbrev Tile (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (j : ℕ) (V : Type) :=
  ModO K (p.val^j) × V

def noise (y : Tile p K j V → 𝓞 K) (i : ι) (x : Tile p K j V) : T.X i × V :=
  (T.lit i (modO _ (y x)),x.2)

variable {y : Tile p K j V → 𝓞 K}

theorem low_literal (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n)
    {D : Band} {t : ℝ} (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p b.shifts)) :
    (B.bundle T I j g).pull T.lit =
      (tap t).pull (down (pow_dvd_pow p.val (by omega : j ≤ b.n))) := by
  have eq : T.C.star ((p.val : P.R)^(b.n-j)) (T.F I g) =
      T.C.star (P.xi b.shifts ^ (b.n-j)) (T.F I g) :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl) (sub_dvd_pow_sub_pow ..))
  rw [bundle_low T I B hl hs,eq]
  exact T.lit_xi_pow I hd hf hl _ _ (by omega)

theorem tiny (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hy : ∀ x, modO _ (y x) = x.1) {D : Band} {t : ℝ}
    (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p b.shifts)) :
    ((B.joint T I V j g).read (noise T y)).cost =
      scale u I (B.joint T I V j g).cap := by
  let R := tap t (L:=L) (I:=I) (A:=ModO K (p.val^j))
  let S := tap t (L:=L) (I:=I) (A:=V)
  have hread : (B.joint T I V j g).read (noise T y) = (paired R S).read (fun _ => id) := by
    rw [joint,read_paired,read_paired,avg_flat hd hf]
    have h := congrArg (fun z => BProbe.read z (fun _ x => modO _ (y x)))
      (B.low_literal T I hs hj hd hf hl)
    rw [read_pull,read_pull] at h
    simp only [down_modO,hy] at h
    simp only [noise,id_eq,R,S,h]
  rw [hread,cost_read_id,cap_paired,joint,cap_paired,cap_bundle T I B hs hj,
    avg_flat hd hf,cap_tap_prime K p j hf.1,hf.area,hd.len,←mul_assoc]

theorem saturation (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hy : ∀ x, modO _ (y x) = x.1) (hg : g.Simple)
    {Q : BProbe L I (fun i => T.X i × V)} (hQ : Q ≤ B.joint T I V j g) :
    (Q.read (noise T y)).cost = scale u I Q.cap :=
  cost_read_eq_of_le _ hQ (Curved.cost_sat (B.curved T I V j) _
    (B.cap_joint T I V hs hj) _ (threshold_pos p b.shifts)
    (fun _ _ _ hd hf hl => B.tiny T I hs hj hy hd hf hl) hg)

#print axioms saturation
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
