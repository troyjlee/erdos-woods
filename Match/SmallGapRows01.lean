import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 2 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_2_0 : Passed 2 0 13 := ⟨by decide +kernel⟩
private theorem row_2_8192 : Passed 2 8192 13 := ⟨by decide +kernel⟩
private theorem row_2_16384 : Passed 2 16384 13 := ⟨by decide +kernel⟩
private theorem row_2_24576 : Passed 2 24576 13 := ⟨by decide +kernel⟩
private theorem row_2_32768 : Passed 2 32768 13 := ⟨by decide +kernel⟩
private theorem row_2_40960 : Passed 2 40960 13 := ⟨by decide +kernel⟩
private theorem row_2_49152 : Passed 2 49152 13 := ⟨by decide +kernel⟩
private theorem row_2_57344 : Passed 2 57344 13 := ⟨by decide +kernel⟩

theorem base_2_0 : Passed 2 0 16 :=
  (join (join (join row_2_0 row_2_8192) (join row_2_16384 row_2_24576))
      (join (join row_2_32768 row_2_40960) (join row_2_49152 row_2_57344)))

end ErdosWoods.Three.SmallGap
