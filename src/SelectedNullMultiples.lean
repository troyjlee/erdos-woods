import SelectedNullCancels
import SelectedNullBook

/-!
# Simultaneous choices of mesh and period for a finite alphabet
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def Multiples (P : ℕ → Prop) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → d ∣ n → P n

namespace Multiples
variable {P Q : ℕ → Prop}

theorem choose (h : Multiples P) : ∃ n, 0 < n ∧ P n := by
  obtain ⟨n,hn,h⟩ := h;exact ⟨n,hn,h n hn dvd_rfl⟩

theorem on (d : ℕ) (hd : 0 < d) : Multiples (fun n => d ∣ n) :=
  ⟨d,hd,fun _ _ h => h⟩

theorem every (h : ∀ n, 0 < n → P n) : Multiples P := ⟨1,by decide,fun n hn _ => h n hn⟩

theorem imp (h : Multiples P) (i : ∀ n, 0 < n → P n → Q n) : Multiples Q := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,fun n hn e => i n hn (h n hn e)⟩

theorem and (h : Multiples P) (g : Multiples Q) : Multiples (fun n => P n ∧ Q n) := by
  obtain ⟨d,hd,h⟩ := h;obtain ⟨e,he,g⟩ := g
  exact ⟨d*e,by positivity,fun n hn hh =>
    ⟨h n hn ((dvd_mul_right d e).trans hh),g n hn ((dvd_mul_left e d).trans hh)⟩⟩

theorem finite {F : Type} [Fintype F] {A : F → ℕ → Prop} (h : ∀ i, Multiples (A i)) :
    Multiples (fun n => ∀ i, A i n) := by
  suffices ∀ S : Finset F, Multiples (fun n => ∀ i ∈ S, A i n) by
    simpa using this univ
  intro S
  induction S using Finset.induction with
  | empty => exact every fun n _ i hi => (notMem_empty _ hi).elim
  | @insert i S hi ih =>
    simpa only [forall_mem_insert] using! (h i).and ih

end Multiples

def Quiet (k : Mode) (f : ℕ → ℝ) :=
  Multiples (Cancels k f)

namespace Quiet
variable {k : Mode} {f g : ℕ → ℝ} {T : ℕ}

theorem of_cancels (h : Cancels k f T) (ht : 0 < T) : Quiet k f :=
  ⟨T,ht,fun _ hn hd => h.dvd hn hd⟩

theorem zero (k : Mode) : Quiet k 0 := Multiples.every fun _ _ => Cancels.zero _ _

theorem add (h : Quiet k f) (g' : Quiet k g) : Quiet k (f+g) :=
  Multiples.imp (Multiples.and h g') fun _ _ he => he.1.add he.2

theorem sub (h : Quiet k f) (g' : Quiet k g) : Quiet k (f-g) :=
  Multiples.imp (Multiples.and h g') fun _ _ he => he.1.sub he.2

theorem smul (h : Quiet k f) (c : ℝ) : Quiet k (c • f) :=
  Multiples.imp h fun _ _ he => he.smul c

end Quiet

def Rate (r : ℝ) (D : ℕ) := ∃ H : ℕ, r = (D:ℝ)/H

theorem RatVal.rate {r : ℝ} (hr : RatVal r) (hp : 0 ≤ r) : Multiples (Rate r) := by
  by_cases hz : r = 0
  · exact Multiples.every fun D _ => ⟨0,by simp [hz]⟩
  obtain ⟨a,b,hb,e⟩ := hr.frac hp
  have ha : 0 < a := Nat.pos_of_ne_zero fun h => hz (by simp [e,h])
  refine ⟨a,ha,fun D hD hd => ?_⟩
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hD
  refine ⟨b*k,?_⟩
  rw [e];push_cast;field_simp

theorem RatVal.node {r : ℝ} (hr : RatVal r) (hp : 0 ≤ r) :
    Multiples (fun D => ∃ n : ℕ, (D:ℝ)*r = n) := by
  obtain ⟨a,b,hb,e⟩ := hr.frac hp
  refine ⟨b,hb,fun D hD hd => ?_⟩
  obtain ⟨k,rfl⟩ := hd
  refine ⟨a*k,?_⟩
  rw [e];push_cast;field_simp

theorem budget (r : ℝ) : Multiples (fun D => r < (D:ℝ)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt r
  exact ⟨N+1,by omega, fun d hd e => hN.trans_le (Nat.cast_le.mpr
    ((Nat.le_succ _).trans (Nat.le_of_dvd hd e)))⟩

def dust (H n : ℕ) := (n:ℝ)/H - ↑(n/H:ℕ)

theorem dust_quiet (H : ℕ) : Quiet .principal (dust H) := by
  by_cases hh : H = 0
  · rw [show dust H = 0 by ext;simp [dust,hh]]
    exact .zero _
  have ep := Nat.pos_of_ne_zero hh
  have eq : dust H = (1/(H:ℝ)) • carry H := by
    ext n
    rw [dust,Pi.smul_apply,smul_eq_mul,carry_sub]
    field_simp
  rw [eq]
  exact (Quiet.of_cancels (.scalar H ep) ep).smul _

theorem wave_quiet (H : ℕ) : Quiet .twisted (Twist.wave H) := by
  by_cases hh : H = 0
  · rw [show Twist.wave H = 0 by ext;simp [Twist.wave,hh,pulse]]
    exact .zero _
  have ep := Nat.pos_of_ne_zero hh
  exact Quiet.of_cancels (.signed H ep) (by positivity)

end ErdosWoods.Comparison.Orders.Null
