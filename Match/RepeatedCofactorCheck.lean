import Match.RepeatedCofactorScan

/-! # Kernel checks in blocks of the multiplier search -/
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 24000000
namespace ErdosWoods.Three.RepeatedCofactor

private theorem join {p t n : ℕ} (a : cells p t n = true)
    (b : cells p (t+2^n) n = true) : cells p t (n+1) = true := by
  rw [cells,a,b]; rfl

private theorem check_2_0 : cells 2 0 11 = true := by decide +kernel
private theorem check_2_2048 : cells 2 2048 11 = true := by decide +kernel
private theorem check_2_4096 : cells 2 4096 11 = true := by decide +kernel
private theorem check_2_6144 : cells 2 6144 11 = true := by decide +kernel
private theorem check_2_8192 : cells 2 8192 11 = true := by decide +kernel
private theorem check_2_10240 : cells 2 10240 11 = true := by decide +kernel
private theorem check_2_12288 : cells 2 12288 11 = true := by decide +kernel
private theorem check_2_14336 : cells 2 14336 11 = true := by decide +kernel
private theorem check_2_16384 : cells 2 16384 11 = true := by decide +kernel
private theorem check_2_18432 : cells 2 18432 11 = true := by decide +kernel
private theorem check_2_20480 : cells 2 20480 11 = true := by decide +kernel
private theorem check_2_22528 : cells 2 22528 11 = true := by decide +kernel
private theorem check_2_24576 : cells 2 24576 11 = true := by decide +kernel
private theorem check_2_26624 : cells 2 26624 11 = true := by decide +kernel
private theorem check_2_28672 : cells 2 28672 11 = true := by decide +kernel
private theorem check_2_30720 : cells 2 30720 11 = true := by decide +kernel
private theorem check_2 : clear 2 = true := by
  change cells 2 0 15 = true
  exact (join (join (join (join check_2_0 check_2_2048) (join check_2_4096 check_2_6144)) (join (join check_2_8192 check_2_10240) (join check_2_12288 check_2_14336))) (join (join (join check_2_16384 check_2_18432) (join check_2_20480 check_2_22528)) (join (join check_2_24576 check_2_26624) (join check_2_28672 check_2_30720))))

private theorem check_3_0 : cells 3 0 11 = true := by decide +kernel
private theorem check_3_2048 : cells 3 2048 11 = true := by decide +kernel
private theorem check_3_4096 : cells 3 4096 11 = true := by decide +kernel
private theorem check_3_6144 : cells 3 6144 11 = true := by decide +kernel
private theorem check_3_8192 : cells 3 8192 11 = true := by decide +kernel
private theorem check_3_10240 : cells 3 10240 11 = true := by decide +kernel
private theorem check_3_12288 : cells 3 12288 11 = true := by decide +kernel
private theorem check_3_14336 : cells 3 14336 11 = true := by decide +kernel
private theorem check_3_16384 : cells 3 16384 11 = true := by decide +kernel
private theorem check_3_18432 : cells 3 18432 11 = true := by decide +kernel
private theorem check_3_20480 : cells 3 20480 11 = true := by decide +kernel
private theorem check_3_22528 : cells 3 22528 11 = true := by decide +kernel
private theorem check_3_24576 : cells 3 24576 11 = true := by decide +kernel
private theorem check_3_26624 : cells 3 26624 11 = true := by decide +kernel
private theorem check_3_28672 : cells 3 28672 11 = true := by decide +kernel
private theorem check_3_30720 : cells 3 30720 11 = true := by decide +kernel
private theorem check_3 : clear 3 = true := by
  change cells 3 0 15 = true
  exact (join (join (join (join check_3_0 check_3_2048) (join check_3_4096 check_3_6144)) (join (join check_3_8192 check_3_10240) (join check_3_12288 check_3_14336))) (join (join (join check_3_16384 check_3_18432) (join check_3_20480 check_3_22528)) (join (join check_3_24576 check_3_26624) (join check_3_28672 check_3_30720))))

private theorem check_5_0 : cells 5 0 11 = true := by decide +kernel
private theorem check_5_2048 : cells 5 2048 11 = true := by decide +kernel
private theorem check_5_4096 : cells 5 4096 11 = true := by decide +kernel
private theorem check_5_6144 : cells 5 6144 11 = true := by decide +kernel
private theorem check_5_8192 : cells 5 8192 11 = true := by decide +kernel
private theorem check_5_10240 : cells 5 10240 11 = true := by decide +kernel
private theorem check_5_12288 : cells 5 12288 11 = true := by decide +kernel
private theorem check_5_14336 : cells 5 14336 11 = true := by decide +kernel
private theorem check_5 : clear 5 = true := by
  change cells 5 0 14 = true
  exact (join (join (join check_5_0 check_5_2048) (join check_5_4096 check_5_6144)) (join (join check_5_8192 check_5_10240) (join check_5_12288 check_5_14336)))

private theorem check_7_0 : cells 7 0 11 = true := by decide +kernel
private theorem check_7_2048 : cells 7 2048 11 = true := by decide +kernel
private theorem check_7_4096 : cells 7 4096 11 = true := by decide +kernel
private theorem check_7_6144 : cells 7 6144 11 = true := by decide +kernel
private theorem check_7 : clear 7 = true := by
  change cells 7 0 13 = true
  exact (join (join check_7_0 check_7_2048) (join check_7_4096 check_7_6144))

private theorem rest :
    (List.range 512).all (fun p => if p≤7 then true else clear p) = true := by
  decide +kernel

theorem checked {p : ℕ} (pr : p.Prime) (hi : p<512) : clear p=true := by
  by_cases lo : p≤7
  · have h := pr.two_le
    have e : p≠4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pr
    have f : p≠6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) pr
    rcases (show p=2 ∨ p=3 ∨ p=5 ∨ p=7 by omega) with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_7
  simpa [lo] using List.all_eq_true.mp rest p (List.mem_range.mpr hi)

#print axioms checked
end ErdosWoods.Three.RepeatedCofactor
