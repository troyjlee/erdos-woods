import OrdersChannels

/-! # The one-dimensional packet and the cost after scalar multiplication -/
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
open Finset Filter OAI.NumberTheory.Transcendence.Arith

namespace Scalar
variable (L₀ : List (Jets.Slot p K))


def joint (g : Strip b) : BProbe L I T.X :=
  L₀.toFinset.sup fun s => T.jet I s (L₀.count s) g

theorem joint_le (g : Strip b) :
    joint T I L₀ g ≤ T.F I g :=
  Finset.sup_le fun _ _ => T.jet_le I _ _ _

theorem gallery_eq (g : Strip b) :
    gallery T I (fun _ => 1) [] L₀ 0 g =
      (joint T I L₀ g).pull (coordinate T.X (0 : Rows 0)) := by
  rw [joint,pull_finset_sup,gallery,List.nil_append]
  apply Finset.sup_congr rfl
  intro a _
  have he : (univ : Finset (Rows 0)) = {0} := by ext k; simp; exact Fin.ext (by change k.val = 0; have hh : k.val < 1 := k.isLt; omega)
  rw [rows,he,Finset.sup_singleton,read,rho_one]
  simp only [order,List.count_nil,mul_zero,zero_add]
  refine pull_congr _ ?_
  filter_upwards [T.C.one] with i hi x
  rw [row_apply,he,Finset.sum_singleton,Matrix.one_apply_eq,hi,one_mul]
  rfl

variable {D : Band} {L₀}

theorem expense_zero (P : Prism p K) :
    expense P (fun _ => 1) [] L₀ 0 0 = interaction P L₀ := by
  simp [expense,meanContact,clearance,rank,J]

omit [NumberField K] in
theorem weight_zero : volumeWeight [] L₀ 0 = (L₀.length:ℝ) := by
  simp [volumeWeight,rank]

def fee (p : Nat.Primes) (L₀ : List (Jets.Slot p K)) (w : ℝ) :=
  (L₀.map (fun i => w / (p.val:ℝ)^i.1)).sum

@[simp] theorem fee_zero : fee p L₀ 0 = 0 := by
  simp [fee]

theorem card_loss (w : ℝ) (c : P.R) (hc : ∀ i, P.w i c = w / (p.val:ℝ)^i.1) :
    prefixLoss P [] L₀ 0 c = fee p L₀ w := by
  simp [prefixLoss,hc,rank,fee]

theorem capacity (hs : ∀ i ∈ L₀, i.1 ≤ b.shifts) (hb : 2*L₀.length ≤ b.n)
    (h : g.High D (interaction P L₀)) :
    (joint T I L₀ g).cap = L₀.length * g.area - D.width * interaction P L₀ := by
  have hd : ∀ i, P.ev i (1 : Pairing P.R).det ≠ 0 := fun _ => by simp
  have hp := measured (T:=T) (I:=I) (n:=0) (F:=fun _ => 1) (l:=[]) (h:=L₀)
    History.start hd (by simpa using hs) (by simpa using hb)
  rw [expense_zero] at hp
  simpa only [gallery_eq,cap_coordinate,weight_zero] using (hp.measure h).2

theorem paid (hs : ∀ i ∈ L₀, i.1 ≤ b.shifts) (hb : 2*L₀.length ≤ b.n)
    (w : ℝ) (c : P.R) (hc : ∀ i, P.w i c = w / (p.val:ℝ)^i.1) (hn : ∀ i, P.ev i c ≠ 0)
    (h : g.High D (interaction P L₀ + fee p L₀ w)) :
    (T.C.star c (joint T I L₀ g)).cap =
      L₀.length * g.area - D.width * (interaction P L₀ + fee p L₀ w) := by
  have hd : ∀ i, P.ev i (1 : Pairing P.R).det ≠ 0 := fun _ => by simp
  have hp := measured_prefix (T:=T) (I:=I) (n:=0) (F:=fun _ => 1) (l:=[]) (h:=L₀)
    hn History.start hd (by simpa using hs) (by simpa using hb)
  rw [expense_zero,card_loss w c hc] at hp
  have hu := (hp.measure h).2
  rw [incurred,gallery_eq,multiplied,Matrix.smul_one_eq_diagonal,
    act_diag T.C,pull_diag,cap_coordinate,weight_zero] at hu
  exact hu

#print axioms paid
end Scalar
end ErdosWoods.Comparison.Orders.Jet
