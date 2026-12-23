import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ten decompositions of a prime exponent into six allowed parts

The rows are from Lemma 3 of justin, Hexagon 2612.05329v1,
https://hexagonmath.org/2612.05329v1 (CC BY 4.0).
We tabulate witnesses only for the first three periods of a row.
A uniform affine bound then handles every exponent above 133.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace ErdosWoods.Three.Blocks
open Finset

abbrev Row := Fin 10
abbrev Slot := Fin 6

/-- Each row contains 1 and has sum at most 35. -/
def weight : Row → Slot → ℕ := ![
    ![1,2,3,4,5,9],
    ![1,2,3,4,5,10],
    ![1,2,3,4,7,8],
    ![1,2,3,4,7,8],
    ![1,2,3,5,6,13],
    ![1,2,3,5,6,14],
    ![1,2,3,6,8,9],
    ![1,2,4,5,6,13],
    ![1,2,4,5,7,13],
    ![1,3,4,6,7,14]]

theorem valid : ∀ k, weight k 0 = 1 ∧ StrictMono (weight k) ∧ (∑ j, weight k j) ≤ 35 := by
  have h : ∀ k, weight k 0 = 1 ∧ (∀ i j, i < j → weight k i < weight k j) ∧
      (∑ j, weight k j) ≤ 35 := by decide +kernel
  intro k
  exact ⟨(h k).1,fun _ _ => (h k).2.1 _ _,(h k).2.2⟩

theorem positive (k : Row) (j : Slot) : 0 < weight k j := by
  have v := valid k
  exact v.1.symm.le.trans (v.2.1.monotone (Fin.zero_le j))

def period (k : Row) := weight k 5

/-- For each possible remainder, six four-bit counts, least significant first. -/
private def code : Row → ℕ := ![
    0x210100210010210001210000201000200100200010200001200000110100110010110001110000101000100100100010100001100000010100010010010001010000001000000100000010000001000000,
    0x211000210100210010210001210000201000200100200010200001200000111000110100110010110001110000101000100100100010100001100000011000010100010010010001010000001000000100000010000001000000,
    0x210000120000030000201000200100200010200001200000110000020000101001101000100100100010100001100000010000001010001001001000000100000010000001000000,
    0x210000120000030000201000200100200010200001200000110000020000101001101000100100100010100001100000010000001010001001001000000100000010000001000000,
    0x220000211000202000210100210010210001210000201000200101200100200010200001200000120000111000102000110100110010110001110000101000100101100100100010100001100000020000011000002000010100010010010001010000001000000101000100000010000001000000,
    0x220001220000211000202000210100210010210001210000201000200101200100200010200001200000120001120000111000102000110100110010110001110000101000100101100100100010100001100000020001020000011000002000010100010010010001010000001000000101000100000010000001000000,
    0x210000120000201000111000021000200100200010200001200000110000020000101000011000100101100100100010100001100000010000001001001000000110000101000100000010000001000000,
    0x220000211000210100201100210010210001210000201000200100200011200010200001200000120000111000110100101100110010110001110000101000100100100011100010100001100000020000011000010100001100010010010001010000001000000100000011000010000001000000,
    0x211000210100202000210010210001210000201001201000200100200011200010200001200000111000110100102000110010110001110000101001101000100100100011100010100001100000011000010100002000010010010001010000001001001000000100000011000010000001000000,
    0x211000202000210100210010201010210001210000201000200101200100200010200002200001200000111000102000110100110010101010110001110000101000100101100100100010100002100001100000011000002000010100010010001010010001010000001000000101000100000010000002000001000000]

private def record (k : Row) (r : ℕ) (i : Slot) :=
  (code k >>> (24*r+4*i.val)) % 16

private def slope (k : Row) := 32760 / period k
private def extra : Row → ℕ := ![43680,45864,45045,45045,55440,67860,50960,57960,57960,60840]

private theorem periods :
    ∀ k, 0 < period k ∧ period k ≤ 14 ∧ slope k * period k = 32760 := by decide +kernel

private theorem table : ∀ k : Row, ∀ v : Fin 42, v.val < 3*period k →
    (∑ i, weight k i * record k v.val i) = v.val ∧
    32760 * (∑ i, record k v.val i) ≤ slope k * v.val + extra k := by decide +kernel

private def cycles (k : Row) (e : ℕ) := e / period k - 2
private def rem (k : Row) (e : ℕ) := e - period k * cycles k e

def count (k : Row) (e : ℕ) (i : Slot) :=
  record k (rem k e) i + if i = 5 then cycles k e else 0

private theorem first : ∀ e : Fin 134, (∑ k, ∑ i, count k e.val i) ≤ e.val + 9 := by
  decide +kernel

private theorem split (k : Row) (e : ℕ) :
    rem k e + period k * cycles k e = e ∧ rem k e < 3 * period k := by
  have a := Nat.div_add_mod e (period k)
  have b := Nat.mod_lt e (periods k).1
  unfold rem cycles
  rw [Nat.mul_sub]
  omega

private theorem correct (k : Row) (e : ℕ) :
    (∑ i, weight k i * count k e i) = e ∧
    32760 * (∑ i, count k e i) ≤ slope k * e + extra k := by
  obtain ⟨eq,lt⟩ := split k e
  have cap := (periods k).2.1
  obtain ⟨val,cost⟩ := table k ⟨rem k e,by omega⟩ lt
  simp only [count,Nat.mul_add,sum_add_distrib,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true,val]
  constructor
  · exact eq
  change 32760 * (∑ i, record k (rem k e) i) ≤ slope k * rem k e + extra k at cost
  have d := congrArg (slope k * ·) eq
  rw [Nat.mul_add,← Nat.mul_assoc,(periods k).2.2] at d
  omega

theorem represent (k : Row) (e : ℕ) : (∑ i, weight k i * count k e i) = e :=
  (correct k e).1

theorem total (e : ℕ) : (∑ k, ∑ i, count k e i) ≤ e+9 := by
  rcases lt_or_ge e 134 with h|h
  · exact first ⟨e,h⟩
  have a := sum_le_sum (s:=univ) (fun k _ => (correct k e).2)
  rw [← mul_sum,sum_add_distrib,← sum_mul,
    show (∑ k, slope k) = 30986 by decide +kernel,
    show (∑ k, extra k) = 530654 by decide +kernel] at a
  omega

#print axioms total
#print axioms represent
end ErdosWoods.Three.Blocks
