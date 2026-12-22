import OrdersLeafPower

/-!
# A width-independent preconditioner and a common alphabet family
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig

structure Family (v : FinPlace K) (D b d : ℕ) (s : Tree.Shape) (m : ℕ) where
  hb : 0 < b
  hd : 0 < d
  length : b = 2*2^m*d
  matrix : ∀ j : s.Leaf, Shaper v D b (rate m j*d)

namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)

def widths (ha : 0 < a) : Widths := ⟨b,d,a,F.hb,F.hd,ha⟩

theorem balanced (ha : 0 < a) : (F.widths a ha).Balanced m := F.length

def Good (B C ε : ℝ) : Prop :=
  ∀ j, (F.matrix j).Bounds B C (start v * rate m j / ((2^m:ℕ):ℝ)) ε

theorem exists_family (L : Low K D) (s : Tree.Shape) (m : ℕ)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (v : FinPlace K) (_ : Rig L v) (C : ℝ), 0 ≤ C ∧ ∃ k : ℕ, 0 < k ∧
      ∀ a : ℕ, 0 < a → ∃ F : Family v D (a*(2^m*(2*k))) (a*k) s m, F.Good B C ε := by
  have h (j : s.Leaf) : 0 < rate m j ∧ rate m j ≤ 2^m :=
    ⟨rate_pos _ _, Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)⟩
  obtain ⟨v,hv,C,hC,k,hk,hf⟩ := shapers (K:=K) (rate (s:=s) m) (by positivity) h
    (zero_lt_one.trans L.gt) hB hε
  obtain ⟨R⟩ := rig L hv
  refine ⟨v,R,C,hC,k,hk,fun a ha => ?_⟩
  have he (j : s.Leaf) : ∃ S : Shaper v D (a*(2^m*(2*k))) (rate m j * (a*k)),
      S.Bounds B C (start v * rate m j / ((2^m:ℕ):ℝ)) ε := by
    rw [mul_left_comm (rate m j) a]
    exact hf a ha j
  choose S hS using he
  exact ⟨⟨by positivity,by positivity,by ring,S⟩,hS⟩

abbrev Letters (ha : 0 < a) (j : s.Leaf) := R.Word (F.widths a ha) m j

def signal (ha : 0 < a) (j : s.Leaf) (x : F.Letters R a ha j) :=
  R.decoded β (F.widths a ha) m j (F.matrix j)
    (part_le _ _ j (F.balanced a ha)) x

def image (ha : 0 < a) (j : s.Leaf) (x : F.Letters R a ha j) :=
  (F.matrix j).M *ᵥ F.signal β R a ha j x

theorem source (ha : 0 < a) (j : s.Leaf) (x : F.Letters R a ha j) :
    R.read (F.widths a ha) m j (F.image β R a ha j x) = x :=
  (R.equiv β (F.widths a ha) m j (F.matrix j)
    (part_le _ _ _ (F.balanced a ha))).apply_symm_apply x

def width (a : ℕ) := start v + ((2^m*a:ℕ):ℝ) * log D

theorem energy (ha : 0 < a) (j : s.Leaf) [Fintype (F.Letters R a ha j)]
    (hm : s.height ≤ m) (hB : 0 ≤ B) (hf : F.Good (ModO.repConstant β + B) C ε) :
    (𝔼 z, Width.power B (F.signal β R a ha j z)) ≤
      exp (s.share j * width (v:=v) (m:=m) (D:=D) a + sphereTerm K + ε)^2 :=
  R.power_le β (F.widths a ha) m j (F.matrix j)
    (part_le _ _ _ (F.balanced a ha)) hm hB (hf j)

#print axioms exists_family
#print axioms energy
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
