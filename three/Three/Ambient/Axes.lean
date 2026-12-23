import Three.Ambient.Filtration
import Mathlib.Tactic.DeriveFintype

/-!
# The polynomial ring of the 16 components of the graph

The index is a coordinate and an integer strictly below its Witt
length. This agrees with the depth convention of project 11.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Ambient
open MvPolynomial Simultaneous ErdosWoods.Three.Witt
open Grouped (Slot)

inductive Axis
  | s | y | x (i : Slot) | z (j : Slot) | T | V | W
  deriving DecidableEq, Fintype

def depth : Axis → ℕ
  | .s | .y | .x _ => 2
  | .z _ | .T | .V | .W => 1

theorem depth_pos (i : Axis) : 0 < depth i := by cases i <;> simp [depth]

theorem depth_le (i : Axis) : depth i ≤ 2 := by cases i <;> simp [depth]

abbrev Index := {i : Axis × ℕ // i.2 < depth i.1}
abbrev RingAt (K : Type) [Field K] := MvPolynomial Index K
abbrev Point (p : ℕ) (K : Type) := Axis → WittVector p K

def fst (i : Axis) : Index := ⟨(i,0),depth_pos i⟩
def snd (i : Axis) (h : depth i = 2) : Index := ⟨(i,1),by change 1 < depth i;omega⟩

def standard (p : ℕ) (j : Index) : ℕ :=
  if j.val.2 = 0 ∧ depth j.val.1 = 2 then 1 else p

def scaled : Axis → ℕ
  | .s => 100001
  | .y => 55*100001
  | _ => 38500000

def tau (p : ℕ) (j : Index) := standard p j * scaled j.val.1

def onSet (p : ℕ) (T : Finset Axis) (j : Index) : ℕ :=
  if j.val.1 ∈ T then standard p j else 0

variable (p : ℕ) (K : Type) [Field K]

theorem dom : Threshold.Dominated (cost K (standard p)) (cost K (tau p)) := by
  apply compare
  intro i
  exact Nat.mul_le_mul_left (standard p i)
    (show scaled i.val.1 ≤ 38500000 by cases i.val.1 <;> simp [scaled])

def point : Point p (RingAt K) := fun a =>
  WittVector.mk p fun j => if h : j < depth a then X (⟨(a,j),h⟩ : Index) else 0

variable [Fact p.Prime]

theorem lo_point (a : Axis) : lo (point p K a) = X (fst a) := by
  rw [lo_eq,point,WittVector.coeff_mk,dite_eq_left (depth_pos a)]
  rfl

omit [Fact p.Prime] in
theorem hi_point (a : Axis) (h : depth a = 2) : hi (point p K a) = X (snd a h) := by
  rw [hi,point,WittVector.coeff_mk,dite_eq_left (show 1 < depth a by omega)]
  rfl

def chart : Chart p (RingAt K) where
  s := point p K .s
  y := point p K .y
  X i := point p K (.x i)
  Z j := lo (point p K (.z j))
  r := 0
  T := lo (point p K .T)
  V := lo (point p K .V)
  W := lo (point p K .W)
  v := 0

theorem long (a : Axis) (h : depth a = 2) :
    PairCost (cost K (standard p)) 1 (point p K a) := by
  constructor
  · rw [lo_point]
    simpa only [standard,fst,h,ite_true,and_self] using cost_X K (standard p) (fst a)
  rw [hi_point p K a h,mul_one]
  exact cost_X K (standard p) (snd a h)

theorem short (a : Axis) (h : depth a = 1) :
    (cost K (standard p)).le p (lo (point p K a)) := by
  rw [lo_point]
  simpa [standard,fst,h] using cost_X K (standard p) (fst a)

theorem plain : (chart p K).Costs (cost K (standard p)) :=
  ⟨long p K .s rfl,long p K .y rfl,fun i => long p K (.x i) rfl,
    fun j => short p K (.z j) rfl,
    ⟨by simp only [chart,map_zero];exact Size.zero_at _ _,
      by simp only [chart,hi_zero];exact Size.zero_at _ _⟩,
    short p K .T rfl,short p K .V rfl,short p K .W rfl,Size.zero_at _ _⟩

theorem scaled_long (a : Axis) (h : depth a = 2) :
    PairCost (cost K (tau p)) (scaled a) (point p K a) := by
  constructor
  · rw [lo_point]
    simpa [tau,standard,fst,h] using cost_X K (tau p) (fst a)
  rw [hi_point p K a h]
  exact cost_X K (tau p) (snd a h)

theorem weights : (chart p K).Weighted (cost K (tau p)) :=
  ⟨scaled_long p K .s rfl,scaled_long p K .y rfl⟩

#print axioms plain
#print axioms weights
end ErdosWoods.Three.Ambient
