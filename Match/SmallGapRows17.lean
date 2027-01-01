import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at bases 13 to 19 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_13_0 : Passed 13 0 13 := ⟨by decide +kernel⟩
private theorem row_13_8192 : Passed 13 8192 13 := ⟨by decide +kernel⟩
private theorem row_13_16384 : Passed 13 16384 13 := ⟨by decide +kernel⟩
private theorem row_13_24576 : Passed 13 24576 13 := ⟨by decide +kernel⟩
private theorem row_13_32768 : Passed 13 32768 13 := ⟨by decide +kernel⟩
private theorem row_13_40960 : Passed 13 40960 13 := ⟨by decide +kernel⟩
private theorem row_13_49152 : Passed 13 49152 13 := ⟨by decide +kernel⟩
private theorem row_13_57344 : Passed 13 57344 13 := ⟨by decide +kernel⟩

theorem base_13_0 : Passed 13 0 16 :=
  (join (join (join row_13_0 row_13_8192) (join row_13_16384 row_13_24576))
      (join (join row_13_32768 row_13_40960) (join row_13_49152 row_13_57344)))

private theorem row_17_0 : Passed 17 0 13 := ⟨by decide +kernel⟩
private theorem row_17_8192 : Passed 17 8192 13 := ⟨by decide +kernel⟩
private theorem row_17_16384 : Passed 17 16384 13 := ⟨by decide +kernel⟩
private theorem row_17_24576 : Passed 17 24576 13 := ⟨by decide +kernel⟩

theorem base_17_0 : Passed 17 0 15 :=
  (join (join row_17_0 row_17_8192) (join row_17_16384 row_17_24576))

private theorem row_19_0 : Passed 19 0 13 := ⟨by decide +kernel⟩
private theorem row_19_8192 : Passed 19 8192 13 := ⟨by decide +kernel⟩
private theorem row_19_16384 : Passed 19 16384 13 := ⟨by decide +kernel⟩
private theorem row_19_24576 : Passed 19 24576 13 := ⟨by decide +kernel⟩

theorem base_19_0 : Passed 19 0 15 :=
  (join (join row_19_0 row_19_8192) (join row_19_16384 row_19_24576))

end ErdosWoods.Three.SmallGap
