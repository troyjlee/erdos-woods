module

public import Grid.Comparison.ScreenNear

/-!
# From the Boolean screen to the four-term power bound

The three other entries need not all be examined. The least radical
can replace any of them when the resulting product is already large
enough. Each side of the least-radical entry is tested against the two
possible pairs completing the block on that side.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Screen

private def Good (s n : ℕ) : Prop := 0 < n ∧ n < 2^59 ∧ s ≤ rad n

private theorem Good.bound {s n : ℕ} (h : Good s n) : near s n ≤ rad n :=
  near_le h.1 h.2.1 h.2.2

private theorem side_le {s m a b c d e u v : ℕ}
    (test : side s m a b c d e = true) (choice : b = u ∧ c = v ∨ d = u ∧ e = v)
    (ha : Good s a) (hu : Good s u) (hv : Good s v) :
    19*m ≤ 2*s*rad a*rad u*rad v := by
  simp only [side, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at test
  have first := Nat.mul_le_mul_left (2*s) ha.bound
  rcases test with hit | ⟨l,r⟩
  · exact hit.trans (Nat.mul_le_mul (Nat.mul_le_mul first hu.2.2) hv.2.2)
  have pairTest : pair s m (2*s*near s a) u v = true := by
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact l
    · exact r
  simp only [pair, Bool.or_eq_true, Nat.ble_eq] at pairTest
  have second := Nat.mul_le_mul first hu.bound
  rcases pairTest with hit|hit
  · exact hit.trans (Nat.mul_le_mul second hv.2.2)
  · exact hit.trans (Nat.mul_le_mul second hv.bound)

theorem required_of_test {m : ℕ} (hm : 7 ≤ m) (test : screen (rad m) m = true) :
    Required (rad m) m := by
  intro y hy hi left right least
  have good (i : ℕ) (h : i < 4) : Good (rad m) (y+i) :=
    ⟨by omega, by have := (by decide : cap < 2^59); omega, least i h⟩
  simp only [screen, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at test
  rcases test with (tiny|base)|⟨lt,rt⟩
  · omega
  · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (least 0 (by decide)) (least 1 (by decide))) (least 2 (by decide))) (least 3 (by decide))
    have p : rad m ^ 4 ≤ product y := by
      rw [pow_succ, pow_succ, pow_two]
      exact h
    exact base.trans (Nat.mul_le_mul_left _ p)
  rcases (by omega : m = y ∨ m = y+1 ∨ m = y+2 ∨ m = y+3) with rfl|rfl|rfl|rfl
  · refine (side_le rt (Or.inl ⟨rfl,rfl⟩)
      (good 1 (by decide)) (good 2 (by decide)) (good 3 (by decide))).trans_eq ?_
    unfold product
    ac_rfl
  · rw [show y+1-1 = y by omega] at lt
    refine (side_le lt (Or.inr ⟨rfl,rfl⟩)
      (good 0 (by decide)) (good 2 (by decide)) (good 3 (by decide))).trans_eq ?_
    unfold product
    ac_rfl
  · rw [show y+2-1 = y+1 by omega, show y+2-2 = y by omega] at rt
    refine (side_le rt (Or.inr ⟨rfl,rfl⟩)
      (good 3 (by decide)) (good 1 (by decide)) (good 0 (by decide))).trans_eq ?_
    unfold product
    ac_rfl
  · rw [show y+3-1 = y+2 by omega, show y+3-2 = y+1 by omega, show y+3-3 = y by omega] at lt
    refine (side_le lt (Or.inl ⟨rfl,rfl⟩)
      (good 2 (by decide)) (good 1 (by decide)) (good 0 (by decide))).trans_eq ?_
    unfold product
    ac_rfl

theorem Checked.ratio (checks : Checked 2 45200) {y : ℕ} (hy : 0 < y) (hi : y+3 ≤ cap) :
    19*y ≤ 12*blockRad y :=
  ratio_of_screen (fun _ m m' lo hs => required_of_test m
    (checks.screened (by omega) m' lo hs)) hy hi

theorem Checked.passes (checks : Checked 2 45200) {e y : ℕ}
    (he : 100 ≤ e) (hy : 0 < y) (hi : y+3 ≤ cap) : PassesAt e y :=
  passes_of_ratio he hy (by omega) (checks.ratio hy hi)

end ErdosWoods.Comparison.Four.Screen
