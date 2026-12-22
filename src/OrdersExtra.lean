import OrdersLinks

/-!
# Extending the arithmetic prefix in an arbitrary environment

Each tuple carries two groups of coordinates. An extension is the
ordinary window-price test that taps them at the larger modulus. Its
cost over a previously supplied probe uses only the *ratio* of the
moduli and includes the gain above the original prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
open ProbeCalculus.BProbe Transport
variable {α γ J : Type} {R : Panels (v := v) P α}
variable {n : ℕ}
open SpectralBound
open FlagOverlap (Gets gets_bot gets_sup gets_pull gets_all)
variable {c : Cut} {d H : ℝ}
variable {r : Type} [Fintype r] [Fintype γ]
variable {q m M N : ℕ} [NeZero q] [NeZero m] [NeZero M] [NeZero N]

def extra {f : X → Inputs K γ r} (hf : A.Typed c.I f) (m : ℕ) (t : ℝ) : Test K A :=
  (∑ i, Test.tap ⟨c,fun a => (f a).1 i,hf.post (fun b => b.1 i),m⟩ t) +
  (∑ j, Test.tap ⟨c,fun a => (f a).2 j,hf.post (fun b => b.2 j),m⟩ t)

variable {f : X → Inputs K γ r}

omit [NumberField K] [Finite X] [Nonempty X] in
theorem extra_pure (hf : A.Typed c.I f) (m : ℕ) (t : ℝ) : (extra hf m t).Pure :=
  (show (extra hf m t).Taps by simp [extra,Test.Taps]).pure

omit [NeZero m] in
theorem seen_extra (hf : A.Typed c.I f) {x : W.Val (fun _ => X)}
    (ha : W.Assigns (fun _ => A) x) {t : ℝ} :
    W.Sees ((extra hf m t).read Z) x ↔
    accepts W c t m (fun i ω => f (x i ω)) := by
  simp only [extra,Test.read_add,World.sees_sup,Test.read_sum,World.sees_finset_sup,
    Finset.mem_univ,forall_true_left,Test.read_tap,Tap.sees_read,ha,true_and]
  rfl

theorem extra_le (hf : A.Typed c.I f) (h : m ∣ N) (hd : 0 ≤ d) (hh : 0 ≤ H) :
    (extra hf m (d+H)).read Z ≤
      assess A c d (samples N ∘ f) (hear c.J K γ r h H) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨ha, hp⟩ := (sees_assess (hf.post (samples N))).mp hx
  let y : W.Val (fun _ => Inputs K γ r) := fun i ω => f (x i ω)
  have hy : Gets W c d (hear c.J K γ r h H) (fun i ω => samples N (y i ω)) := hp
  have ht := ha.typed (.of_forall fun _ => hf)
  have hz := ha.zero.map (fun _ => f)
  rw [seen_extra hf ha,accepts_mask ht hz]
  have hb := hy.mono bot_le
  rw [hear,gets_pull hd hb,Gets,raw_tap hh,Probe.shift_tap,add_comm,← up_add] at hy
  simp_rw [shrink_samples] at hy
  exact hy

theorem extra_price (hf : A.Typed c.I f) (hq : q ∣ m) (h : m ∣ N)
    (hd : 0 ≤ d) (hh : 0 ≤ H)
    {Q : BProbe Z.series c.J (fun _ => Operands K γ r N)}
    (hQ : Q ≤ hear c.J K γ r h H)
    {x : ℝ} (hx : x ≤ Q.cap - H * Real.log (Nat.card (Operands K γ r q))) :
    Afford ((extra hf m (d+H)).read Z) (assess A c d (samples N ∘ f) Q)
      (c.J.mass * H * Real.log (Nat.card (Operands K γ r (m/q))) - c.J.mass * x) := by
  rw [mul_assoc,←mul_sub]
  exact (prefix_improvement hq (hf.post (samples N)) d hh hQ hx).mono
    (extra_le hf h hd hh) le_rfl

#print axioms extra_price
end ErdosWoods.Comparison.Orders.Jet
