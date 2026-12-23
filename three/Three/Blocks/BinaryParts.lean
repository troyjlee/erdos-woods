import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Seven denominations on three factors

Use the seven nonempty subset sums of three exponents. Each occurrence
of a denomination puts the same prime into each factor in that subset.
The weighted mean number of occurrences is at most
1 + (113319/1000000) * (e-1). We certify all counts by integer arithmetic.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace ErdosWoods.Three.Grouped
open Finset

abbrev Row := Fin 7
abbrev Slot := Fin 3
abbrev Coin := Fin 7

def weight : Row → Slot → ℕ := ![
    ![1,2,4],
    ![1,2,7],
    ![1,2,8],
    ![1,2,14],
    ![1,2,15],
    ![1,4,15],
    ![1,4,18]]

def mask : Coin → Slot → ℕ := ![
    ![1,0,0],
    ![0,1,0],
    ![1,1,0],
    ![0,0,1],
    ![1,0,1],
    ![0,1,1],
    ![1,1,1]]

def coins : Row → Coin → ℕ := ![
    ![1,2,3,4,5,6,7],
    ![1,2,3,7,8,9,10],
    ![1,2,3,8,9,10,11],
    ![1,2,3,14,15,16,17],
    ![1,2,3,15,16,17,18],
    ![1,4,5,15,16,19,20],
    ![1,4,5,18,19,22,23]]

def copies : Row → ℕ := ![546726,113319,160043,35548,31046,83514,29804]

theorem sum_copies : (∑ k, copies k) = 1000000 := by decide +kernel

theorem covered : ∀ k i, (∑ j, weight k j * mask i j) = coins k i := by decide +kernel

theorem omitted : ∀ k i j,
    (∑ l, (weight k l - if j = l then 1 else 0) * mask i l) =
      coins k i - 1 + (1 - mask i j) := by decide +kernel

theorem ranges : ∀ k, weight k 0 = 1 ∧ weight k 1 ∈ Set.Icc 2 4 ∧ weight k 2 ∈ Set.Icc 4 18 := by
  change ∀ k, weight k 0 = 1 ∧ (2 ≤ weight k 1 ∧ weight k 1 ≤ 4) ∧
    (4 ≤ weight k 2 ∧ weight k 2 ≤ 18)
  decide +kernel

theorem valid : ∀ k, weight k 0 = 1 ∧ StrictMono (weight k) ∧ (∑ j, weight k j) ≤ 30 := by
  have h : ∀ k, weight k 0 = 1 ∧ (∀ i j, i < j → weight k i < weight k j) ∧
      (∑ j, weight k j) ≤ 30 := by decide +kernel
  intro k
  exact ⟨(h k).1,fun _ _ => (h k).2.1 _ _,(h k).2.2⟩

theorem positive (k : Row) (j : Slot) : 0 < weight k j := by
  have v := valid k
  exact v.1.symm.le.trans (v.2.1.monotone (Fin.zero_le j))

theorem coins_valid : ∀ k, coins k 0 = 1 ∧ StrictMono (coins k) ∧ (∑ j, coins k j) ≤ 92 := by
  have h : ∀ k, coins k 0 = 1 ∧ (∀ i j, i < j → coins k i < coins k j) ∧
      (∑ j, coins k j) ≤ 92 := by decide +kernel
  intro k
  exact ⟨(h k).1,fun _ _ => (h k).2.1 _ _,(h k).2.2⟩

def period (k : Row) := coins k 6

/-- For each possible remainder, seven four-bit counts, least significant first. -/
private def code : Row → ℕ := ![
    0x210000020100002001000200010020000102000001200000011000001010000100100010001001000010100000110000000100000001000000010000000100000001000000010000000,
    0x210000020100002001000110100010110001002000200010020000102000001200000011000001010000100100001010000011000000200010001001000010100000110000000100000001000000010000000200000011000001010000100000001000000010000000,
    0x210000020100002001000110100010110001002000010200020001002000010200000120000001100000101000010010000101000001100000020001000101100010010000101000001100000001000000010000000100000002010000200000011000001010000100000001000000010000000,
    0x210000020100002001000110100010110001002000010200000120000003000200020120002002000110200010120001002000010200000120000001100000101000010010000101000001100000020001000301100030010002101000201100020010001101000101100010010000101000001100000001000000010000000100000004010000400000031000003010000300000021000002010000200000011000001010000100000001000000010000000,
    0x210000020100002001000110100010110001002000010200000120000003000200021020002012000200200011020001012000100200001020000012000000110000010100001001000010100000110000002000100031010003011000300100021010002011000200100011010001011000100100001010000011000000010000000100000001000000041000004010000400000031000003010000300000021000002010000200000011000001010000100000001000000010000000,
    0x210000012000000300000201000020010001101000020100010200001011000100200001020000030000002100000120002000100200001011000100200010200000120000001100000020000010100011010000100100001010000020001002000000110000002000100011010000200100020100010110001001000010010001010000021000001100000001000000010002001000100100000001000000021000001200000030000020100002000000110000002000001020000101000010000000100000003000000200000010000000,
    0x210000012000000300000201000020010001101000020100010200001011000100200001020000030000002100000120000003000110002020001012000100200001011000100200010200000120000001100000020000010100011010000100100001010000020001002000000110000002000100003010002011000200100011010000200100020100010110001001000010010001010000021000001100000001000000010002001000100100000001000000013000003010000300000021000001200000030000020100002000000110000002000001020000101000010000000100000003000000200000010000000]

private def record (k : Row) (r : ℕ) (i : Coin) :=
  (code k >>> (28*r+4*i.val)) % 16

private def slope (k : Row) := 5419260 / period k
private def extra : Row → ℕ := ![4645080,4877334,4926600,14026320,14150290,5148297,9424800]

private theorem periods :
    ∀ k, 0 < period k ∧ period k ≤ 23 ∧ slope k * period k = 5419260 := by decide +kernel

private theorem table : ∀ k : Row, ∀ v : Fin 69, v.val < 3*period k →
    (∑ i, coins k i * record k v.val i) = v.val ∧
    (2 * period k ≤ v.val → 5419260 * (∑ i, record k v.val i) ≤ slope k * v.val + extra k) := by decide +kernel

private def cycles (k : Row) (e : ℕ) := e / period k - 2
private def rem (k : Row) (e : ℕ) := e - period k * cycles k e

def count (k : Row) (e : ℕ) (i : Coin) :=
  record k (rem k e) i + if i = 6 then cycles k e else 0

private theorem first : ∀ e : Fin 2900,
    (∑ k, copies k * ∑ i, count k e.val i) ≤ 113319 * e.val + 886681 := by
  decide +kernel

private theorem split (k : Row) (e : ℕ) :
    rem k e + period k * cycles k e = e ∧ rem k e < 3 * period k := by
  have a := Nat.div_add_mod e (period k)
  have b := Nat.mod_lt e (periods k).1
  unfold rem cycles
  rw [Nat.mul_sub]
  omega

private theorem correct (k : Row) (e : ℕ) :
    (∑ i, coins k i * count k e i) = e ∧
    (2900 ≤ e → 5419260 * (∑ i, count k e i) ≤ slope k * e + extra k) := by
  obtain ⟨eq,lt⟩ := split k e
  have cap := (periods k).2.1
  obtain ⟨val,cost⟩ := table k ⟨rem k e,by omega⟩ lt
  simp only [count,Nat.mul_add,sum_add_distrib,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true,val]
  constructor
  · exact eq
  intro large
  -- Only the final period is needed once two copies of the period fit.
  have lower : 2 * period k ≤ rem k e := by
    have a := Nat.div_add_mod e (period k)
    unfold rem cycles
    rw [Nat.mul_sub]
    omega
  specialize cost lower
  change 5419260 * (∑ i, record k (rem k e) i) ≤ slope k * rem k e + extra k at cost
  have d := congrArg (slope k * ·) eq
  rw [Nat.mul_add,← Nat.mul_assoc,(periods k).2.2] at d
  omega

theorem represent (k : Row) (e : ℕ) : (∑ i, coins k i * count k e i) = e :=
  (correct k e).1

theorem total (e : ℕ) :
    (∑ k, copies k * ∑ i, count k e i) ≤ 113319 * e + 886681 := by
  rcases lt_or_ge e 2900 with h|h
  · exact first ⟨e,h⟩
  have a := sum_le_sum (s:=univ) (fun k _ => Nat.mul_le_mul_left (copies k) ((correct k e).2 h))
  simp only [Nat.mul_left_comm (copies _) 5419260, Nat.mul_add,
    ← Nat.mul_assoc (copies _) (slope _) e] at a
  rw [← mul_sum,sum_add_distrib,← sum_mul,
    show (∑ k, copies k * slope k) = 613852264576 by decide +kernel,
    show (∑ k, copies k * extra k) = 5529517604984 by decide +kernel] at a
  omega

#print axioms total
#print axioms represent
end ErdosWoods.Three.Grouped
