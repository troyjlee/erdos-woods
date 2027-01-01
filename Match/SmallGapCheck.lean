import Match.SmallGapRows01
import Match.SmallGapRows02
import Match.SmallGapRows03
import Match.SmallGapRows04
import Match.SmallGapRows05
import Match.SmallGapRows06
import Match.SmallGapRows07
import Match.SmallGapRows08
import Match.SmallGapRows09
import Match.SmallGapRows10
import Match.SmallGapRows11
import Match.SmallGapRows12
import Match.SmallGapRows13
import Match.SmallGapRows14
import Match.SmallGapRows15
import Match.SmallGapRows16
import Match.SmallGapRows17
import Match.SmallGapRows18

/-! # Kernel checks for the small multiplier search -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 55000000
namespace ErdosWoods.Three.SmallGap

private theorem clear_2 : clear 2 = true :=
  completed base_2_0 (by decide)

private theorem clear_3 : clear 3 = true :=
  completed (join (join (join base_3_0 base_3_131072) (join base_3_262144 base_3_393216)) (join (join base_3_524288 base_3_655360) (join base_3_786432 base_3_917504))) (by decide)

private theorem clear_5 : clear 5 = true :=
  completed (join (join base_5_0 base_5_131072) (join base_5_262144 base_5_393216)) (by decide)

private theorem clear_7 : clear 7 = true :=
  completed (join base_7_0 base_7_131072) (by decide)

private theorem clear_11 : clear 11 = true :=
  completed base_11_0 (by decide)

private theorem clear_13 : clear 13 = true :=
  completed base_13_0 (by decide)

private theorem clear_17 : clear 17 = true :=
  completed base_17_0 (by decide)

private theorem clear_19 : clear 19 = true :=
  completed base_19_0 (by decide)

private theorem clear_23 : clear 23 = true :=
  completed base_23_0 (by decide)

private theorem clear_29 : clear 29 = true :=
  completed base_29_0 (by decide)

private theorem clear_31 : clear 31 = true :=
  completed base_31_0 (by decide)

private theorem clear_37 : clear 37 = true :=
  completed base_37_0 (by decide)

private theorem clear_41 : clear 41 = true :=
  completed base_41_0 (by decide)

private theorem clear_43 : clear 43 = true :=
  completed base_43_0 (by decide)

private theorem clear_47 : clear 47 = true :=
  completed base_47_0 (by decide)

private theorem first_primes {p : ℕ} (hp : p.Prime) (lo : p≤47) :
    clear p = true := by
  have table : (List.range 48).all (fun i => !decide i.Prime ||
      decide (i ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47])) = true := by decide +kernel
  have good := List.all_eq_true.mp table p (List.mem_range.mpr (by omega))
  simp [hp] at good
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear_2
  · exact clear_3
  · exact clear_5
  · exact clear_7
  · exact clear_11
  · exact clear_13
  · exact clear_17
  · exact clear_19
  · exact clear_23
  · exact clear_29
  · exact clear_31
  · exact clear_37
  · exact clear_41
  · exact clear_43
  · exact clear_47

-- Testing every base here avoids evaluating primality inside the kernel.
private def runs (p : ℕ) := segment p 0 (size p)

private theorem block_48 :
    (List.range 8).all (fun i => runs (i+48)) = true := by
  decide +kernel

private theorem block_56 :
    (List.range 8).all (fun i => runs (i+56)) = true := by
  decide +kernel

private theorem block_64 :
    (List.range 12).all (fun i => runs (i+64)) = true := by
  decide +kernel

private theorem block_76 :
    (List.range 12).all (fun i => runs (i+76)) = true := by
  decide +kernel

private theorem block_88 :
    (List.range 16).all (fun i => runs (i+88)) = true := by
  decide +kernel

private theorem block_104 :
    (List.range 20).all (fun i => runs (i+104)) = true := by
  decide +kernel

private theorem block_124 :
    (List.range 21).all (fun i => runs (i+124)) = true := by
  decide +kernel

private theorem block_145 :
    (List.range 31).all (fun i => runs (i+145)) = true := by
  decide +kernel

private theorem block_176 :
    (List.range 48).all (fun i => runs (i+176)) = true := by
  decide +kernel

private theorem block_224 :
    (List.range 88).all (fun i => runs (i+224)) = true := by
  decide +kernel

private theorem block_312 :
    (List.range 108).all (fun i => runs (i+312)) = true := by
  decide +kernel

private theorem block_420 :
    (List.range 200).all (fun i => runs (i+420)) = true := by
  decide +kernel

private theorem block_620 :
    (List.range 320).all (fun i => runs (i+620)) = true := by
  decide +kernel

private theorem block_940 :
    (List.range 460).all (fun i => runs (i+940)) = true := by
  decide +kernel

private theorem block_1400 :
    (List.range 700).all (fun i => runs (i+1400)) = true := by
  decide +kernel

private theorem block_2100 :
    (List.range 800).all (fun i => runs (i+2100)) = true := by
  decide +kernel

theorem checked {p : ℕ} (pr : p.Prime) (hi : p<2900) : clear p=true := by
  rcases le_or_gt p 47 with h|h
  · exact first_primes pr h
  rw [clear,ite_eq_left pr]
  change runs p = true
  rcases lt_or_ge p 56 with h48|h48
  · simpa only [Nat.sub_add_cancel (show 48≤p by omega)] using
      List.all_eq_true.mp block_48 (p-48) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 64 with h56|h56
  · simpa only [Nat.sub_add_cancel (show 56≤p by omega)] using
      List.all_eq_true.mp block_56 (p-56) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 76 with h64|h64
  · simpa only [Nat.sub_add_cancel (show 64≤p by omega)] using
      List.all_eq_true.mp block_64 (p-64) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 88 with h76|h76
  · simpa only [Nat.sub_add_cancel (show 76≤p by omega)] using
      List.all_eq_true.mp block_76 (p-76) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 104 with h88|h88
  · simpa only [Nat.sub_add_cancel (show 88≤p by omega)] using
      List.all_eq_true.mp block_88 (p-88) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 124 with h104|h104
  · simpa only [Nat.sub_add_cancel (show 104≤p by omega)] using
      List.all_eq_true.mp block_104 (p-104) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 145 with h124|h124
  · simpa only [Nat.sub_add_cancel (show 124≤p by omega)] using
      List.all_eq_true.mp block_124 (p-124) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 176 with h145|h145
  · simpa only [Nat.sub_add_cancel (show 145≤p by omega)] using
      List.all_eq_true.mp block_145 (p-145) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 224 with h176|h176
  · simpa only [Nat.sub_add_cancel (show 176≤p by omega)] using
      List.all_eq_true.mp block_176 (p-176) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 312 with h224|h224
  · simpa only [Nat.sub_add_cancel (show 224≤p by omega)] using
      List.all_eq_true.mp block_224 (p-224) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 420 with h312|h312
  · simpa only [Nat.sub_add_cancel (show 312≤p by omega)] using
      List.all_eq_true.mp block_312 (p-312) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 620 with h420|h420
  · simpa only [Nat.sub_add_cancel (show 420≤p by omega)] using
      List.all_eq_true.mp block_420 (p-420) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 940 with h620|h620
  · simpa only [Nat.sub_add_cancel (show 620≤p by omega)] using
      List.all_eq_true.mp block_620 (p-620) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 1400 with h940|h940
  · simpa only [Nat.sub_add_cancel (show 940≤p by omega)] using
      List.all_eq_true.mp block_940 (p-940) (List.mem_range.mpr (by omega))
  rcases lt_or_ge p 2100 with h1400|h1400
  · simpa only [Nat.sub_add_cancel (show 1400≤p by omega)] using
      List.all_eq_true.mp block_1400 (p-1400) (List.mem_range.mpr (by omega))
  · simpa only [Nat.sub_add_cancel (show 2100≤p by omega)] using
      List.all_eq_true.mp block_2100 (p-2100) (List.mem_range.mpr (by omega))

#print axioms checked
end ErdosWoods.Three.SmallGap
