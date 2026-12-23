module

public import Large.Rows
public import Large.Final
public import Grid.Comparison.Windows
import all Grid.Comparison.Screen

/-!
# Soundness of the three-position screen

Two coprime consecutive entries have disjoint prime supports. The only
possible repetition in a triple is the prime 2 in its two outer entries.
-/

@[expose] public section
namespace ErdosWoods.Comparison.ThreeRange

open Four.Screen (Wheel)

def product (y : ℕ) : ℕ := rad y * rad (y+1) * rad (y+2)

theorem product_le {y : ℕ} (hy : 0 < y) : product y ≤ 2 * tripleRad y := by
  have sub : (y*(y+1)).primeFactors ∩ (y+2).primeFactors ⊆ {2} := by
    intro p h
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h
    obtain ⟨hp,da,_⟩ := Nat.mem_primeFactors.mp ha
    have db := Nat.dvd_of_mem_primeFactors hb
    have := hp.two_le
    rw [Finset.mem_singleton]
    rcases hp.dvd_mul.mp da with d|d
    · have := Nat.le_of_dvd (by omega : 0 < y+2-y) (Nat.dvd_sub db d)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < y+2-(y+1)) (Nat.dvd_sub db d)
      omega
  have bound := Nat.le_of_dvd (by decide : 0 < ({2} : Finset ℕ).prod id)
    (Finset.prod_dvd_prod_of_subset _ _ id sub)
  rw [product, Four.Screen.consecutive hy, tripleRad, Nat.mul_comm 2]
  unfold rad
  rw [Nat.primeFactors_mul (by positivity : y*(y+1) ≠ 0)
    (by positivity : y+2 ≠ 0), ← Finset.prod_union_inter]
  exact Nat.mul_le_mul_left _ (bound.trans (by decide))

private def Valid (s : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n < 2^57 → s ≤ rad n → f n ≤ rad n

private theorem side_le {s m a b : ℕ} {f : ℕ → ℕ} (test : side f s m a b = true)
    (ha : f a ≤ rad a) (hb : f b ≤ rad b) (hs : s ≤ rad b) :
    2*m ≤ s*rad a*rad b := by
  have first := Nat.mul_le_mul_left s ha
  simp only [side, Bool.or_eq_true, Nat.ble_eq] at test
  rcases test with hit|hit
  · exact hit.trans (Nat.mul_le_mul first hs)
  exact hit.trans (Nat.mul_le_mul first hb)

private theorem trio_le {m y : ℕ} {f : ℕ → ℕ}
    (valid : Valid (rad m) f) (test : trio f (rad m) m = true)
    (hy : 7 ≤ y) (hi : y+2 ≤ cap) (le : y ≤ m) (hi' : m ≤ y+2)
    (least : ∀ i < 3, rad m ≤ rad (y+i)) :
    2*m ≤ product y := by
  have bd (i : ℕ) (h : i < 3) : f (y+i) ≤ rad (y+i) :=
    valid _ (by omega) (by have := (by decide : cap < 2^57); omega) (least i h)
  simp only [trio, Bool.and_eq_true, Nat.ble_eq] at test
  obtain ⟨⟨l,r⟩,mid⟩ := test
  rcases (by omega : m = y ∨ m = y+1 ∨ m = y+2) with rfl|rfl|rfl
  · exact side_le r (bd 1 (by decide)) (bd 2 (by decide)) (least 2 (by decide))
  · rw [show y+1-1 = y by omega] at mid
    refine mid.trans ?_
    rw [product, Nat.mul_comm (rad y)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (bd 0 (by decide))) (bd 2 (by decide))
  · rw [show y+2-1 = y+1 by omega, show y+2-2 = y by omega] at l
    refine (side_le l (bd 1 (by decide)) (bd 0 (by decide)) (least 0 (by decide))).trans_eq ?_
    unfold product
    ac_rfl

private theorem by_test {m y : ℕ} (wheel : Wheel 524288 bigWheel)
    (test : screen (rad m) m = true)
    (hy : 7 ≤ y) (hi : y+2 ≤ cap) (le : y ≤ m) (hi' : m ≤ y+2)
    (least : ∀ i < 3, rad m ≤ rad (y+i)) :
    2*m ≤ product y := by
  simp only [screen, Bool.or_eq_true, Nat.ble_eq] at test
  rcases test with ((tiny|base)|fast)|slow
  · omega
  · exact base.trans (Nat.mul_le_mul (Nat.mul_le_mul
      (least 0 (by decide)) (least 1 (by decide))) (least 2 (by decide)))
  · exact trio_le (fun _ hn h hs => Four.Screen.near_le hn (by omega) hs)
      fast hy hi le hi' least
  exact trio_le (fun _ hn h hs => largeNear_le wheel hn h hs)
    slow hy hi le hi' least

theorem Checked.bound (checks : Checked 2 524289) (tiny : Wheel 724 tinyWheel)
    (big : Wheel 524288 bigWheel) {y : ℕ} (hy : 0 < y) (hi : y ≤ 2^56) :
    y ≤ tripleRad y := by
  by_cases small : y ≤ 6
  · exact (by decide +kernel : ∀ y ≤ 6, y ≤ tripleRad y) y small
  have top : y+2 ≤ cap := Nat.add_le_add_right hi 2
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image (Finset.range 3)
    (fun i => rad (y+i)) ⟨0, by decide⟩
  have hmin : ∀ i < 3, rad (y+j) ≤ rad (y+i) :=
    fun i h => least i (Finset.mem_range.mpr h)
  rw [Finset.mem_range] at hj
  have claim : 2*(y+j) ≤ product y := by
    by_cases high : 524289 ≤ rad (y+j)
    · have lo (i : ℕ) (h : i < 3) := high.trans (hmin i h)
      have three : 524289*524289*524289 ≤ product y :=
        Nat.mul_le_mul (Nat.mul_le_mul (lo 0 (by decide)) (lo 1 (by decide))) (lo 2 (by decide))
      exact (Nat.mul_le_mul_left _ (by omega : y+j ≤ cap)).trans (le_trans (by decide) three)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : y+j ≠ 1)
    have h : p ∈ (rad (y+j)).primeFactors := by
      rw [primeFactors_rad]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
    have low := hp.two_le.trans (Nat.le_of_dvd (pos_rad _) (Nat.dvd_of_mem_primeFactors h))
    exact by_test big (checks.screened tiny (by omega) (by omega) low (by omega))
      (by omega) top (by omega) (by omega) hmin
  have := product_le hy
  omega

theorem equal_of_bound {x y : ℕ} (bound : y ≤ tripleRad y) (le : x ≤ y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) : x = y := by
  rcases le.eq_or_lt with eq|lt
  · exact eq
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · exact (eq_zero_of_match_zero (by decide) same).symm
  have dvd := (supported_iff_rad_dvd (by omega : 0 < y)).mp (support_of_match lt same)
  have d : tripleRad y ∣ y-x := by
    simpa only [tripleRad, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.add_zero, one_mul] using dvd
  have := Nat.le_of_dvd (by omega : 0 < y-x) d
  omega

end ErdosWoods.Comparison.ThreeRange
