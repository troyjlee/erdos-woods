import OrdersPrefixSignal

/-!
# Literal and prefix requests as paired taps
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}

open Real
variable {m M : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {C : Circuit K b A q}

namespace Circuit
variable {H N ε : ℝ}

theorem literal_read (L : ScaledModel v κ) (C : Circuit K b A q) (u : ℝ) :
    (C.literal u).read L = Read.tap (up u) (fun _ => C.bundle) := by
  refine Read.ext fun W w hw => ?_
  rw [literal,Test.read_sum,World.sees_finset_sup,World.sees_tap]
  simp only [Test.read_tap,Tap.sees_read,hw,Finset.mem_univ,forall_true_left,true_and]
  rw [World.at_pi]
  exact forall_congr' fun i => World.hasTapMod_iff_at (c:=.full I)
    (hw.typed (f:=fun _ => C.out i) (.of_forall fun _ => C.typed i)) (hw.zero.map (fun _ => C.out i))

omit [Finite X] [Nonempty X] in
private theorem exact_low [NeZero M] {x : Signal W (𝓞 K)}
    (h : W.Typed I x) (z : W.At 0 x) :
    W.HasTapMod (.full I) t M x ↔ W.At (up t) (fun i p => modO M (x i p)) := by
  refine ⟨fun hw => hw.at_mod h,fun ht => (World.hasTapMod_iff_mod (c:=.full I) h z).mpr ?_⟩
  have h' := h.map (fun _ => modO M)
  have hz := z.map (fun _ => modO M)
  have H := World.has_sup.mpr ⟨World.has_tap.mpr ⟨h',hz⟩,World.has_tap.mpr ⟨h',ht⟩⟩
  have hm : (Probe.mask (I:=I) I 0 (up t) : Probe L.series I (fun _ => ModO K M)) ≤
      Probe.tap 0 ⊔ Probe.tap (up t) := by
    rw [Probe.mask,Probe.focus_le_iff (le_refl I) le_sup_left,
      Probe.res_sup _ _ (le_refl I), Probe.res_tap (up t) (le_refl I)]
    exact le_sup_right
  exact H.mono hm

theorem prefix_read (L : ScaledModel v κ) (C : Circuit K b A q) (t : ℝ) (M : ℕ)
    [NeZero M] :
    (C.frontTap M t).read L = Read.tap (up t) (fun _ => low K b M ∘ C.bundle) := by
  refine Read.ext fun W w hw => ?_
  rw [frontTap,Test.read_sum,World.sees_finset_sup,World.sees_tap]
  simp only [Test.read_tap,Tap.sees_read,hw,Finset.mem_univ,forall_true_left,true_and]
  rw [World.at_pi]
  refine forall_congr' fun i => ?_
  have h := hw.typed (f:=fun _ => C.out i) (.of_forall fun _ => C.typed i)
  exact exact_low (M:=M) (t:=t) h (hw.zero.map (fun _ => C.out i))

theorem both_read (L : ScaledModel v κ) (C : Circuit K b A q) (t u : ℝ)
    (M : ℕ) [NeZero M] :
    (C.bothTaps M t u).read L = Read.tap (up u) (fun _ => C.bundle) ⊔
      Read.tap (up t) (fun _ => low K b M ∘ C.bundle) := by
  rw [bothTaps,Test.read_add,prefix_read,literal_read,sup_comm]

#print axioms both_read
end Circuit
end ErdosWoods.Comparison.Orders.Tree
