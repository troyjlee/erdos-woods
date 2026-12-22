import OrdersTrackCount

/-! # Uniform calibration of literal and prefix taps -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {v : FinPlace K} {τ : Gal(K/ℚ)} {D : ℕ}
variable {α μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  {E : Env Y} {F : Env Z}
open Schedule

variable {P : Operation K D s χ} {L R : Steps K D s χ}
variable {r : Type} [Fintype r] {β : Module.Basis r ℤ (𝓞 K)}

namespace Implementation
open Shadow
variable (x : Source K b q) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε) {d H : ℝ} (n : ℕ) (Z : System K)


local instance {ι : Type} : IsEmpty (Book.empty Unit ι).Index :=
  inferInstanceAs (IsEmpty Empty)

theorem initial (C : Implementation x.signal) (H t d u : ℝ) :
    individual S w he n C (Book.empty Unit χ) Z t H d u =
      C.C.mixed Z.C n H d u := by
  have ha : (source C).solo ((Book.empty Unit χ).family S w he) t = 0 := by
    rw [Raw.solo,marks]
    exact Finset.sum_of_isEmpty _
  have hb : (Book.empty Unit χ).length S = 0 :=
    Finset.sum_of_isEmpty _
  rw [individual,net,Raw.test,ha,zero_add,Book.capacity,hb,mul_zero,mul_zero,
    sub_zero,Circuit.mixed,add_comm]

theorem ending [NeZero n] (L : Steps K D s χ) (C : Implementation (Source.run L x).signal)
    (hu : 0 ≤ u) (hh : u ≤ H) (hd : u ≤ d) (ht : u ≤ t) :
    let B := Book.run L (Book.empty Unit χ)
    individual S w he n C B Z t H d u ≤
      u * x.rate + (d-u)*Circuit.headRate I K b n +
        I.mass * Fintype.card b *
          (u * S.excess L + (t-u) * (Fintype.card B.Index * (2*ε))) := by
  let B := Book.run L (Book.empty Unit χ)
  have h := C.uses.ceiling Z (B.family S w he) n hu hh hd ht
  change net Z (C.C.background H)
      (Raw.test C.C (source C) (B.family S w he) n H t d u)
      (budget q b (B.family S w he) t) ≤
    u * ((source C).leafPrice - budget q b (B.family S w he) 1) +
      (d-u)*Circuit.headRate I K b n at h
  rw [net,B.budget_eq,B.budget_eq,Book.padded] at h
  have h₀ : (Book.empty Unit χ).length S = 0 := Finset.sum_of_isEmpty _
  have hc : 0 + (∑ j, Schedule.length L j) = B.length S + S.excess L := by
    rw [← h₀]
    exact S.account _ _
  have ha := mul_le_mul_of_nonneg_left (((Source.run L x).price_le C).trans
    (x.run_rate L)) hu
  rw [zero_add] at hc
  rw [hc] at ha
  dsimp only [individual,net,Book.capacity]
  dsimp only [B] at h ha
  linarith only [h,ha]

theorem singleton (A₀ : Method β b s) (B : Book Unit χ) (H t d u : ℝ) :
    A₀.fleet (fun _ : Unit => x) S w he (sample Unit b K n d (fun _ => u)) Z
        (fun _ => B) t H =
      individual S w he n (A₀.plan x) B Z t H d u := by
  rw [Method.fleet,Method.amount,sample_cost,Fintype.sum_unique]

#print axioms ending
end Implementation
end ErdosWoods.Comparison.Orders.Tree
