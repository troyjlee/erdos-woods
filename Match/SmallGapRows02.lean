import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 3 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_3_0 : Passed 3 0 13 := ⟨by decide +kernel⟩
private theorem row_3_8192 : Passed 3 8192 13 := ⟨by decide +kernel⟩
private theorem row_3_16384 : Passed 3 16384 13 := ⟨by decide +kernel⟩
private theorem row_3_24576 : Passed 3 24576 13 := ⟨by decide +kernel⟩
private theorem row_3_32768 : Passed 3 32768 13 := ⟨by decide +kernel⟩
private theorem row_3_40960 : Passed 3 40960 13 := ⟨by decide +kernel⟩
private theorem row_3_49152 : Passed 3 49152 13 := ⟨by decide +kernel⟩
private theorem row_3_57344 : Passed 3 57344 13 := ⟨by decide +kernel⟩
private theorem row_3_65536 : Passed 3 65536 13 := ⟨by decide +kernel⟩
private theorem row_3_73728 : Passed 3 73728 13 := ⟨by decide +kernel⟩
private theorem row_3_81920 : Passed 3 81920 13 := ⟨by decide +kernel⟩
private theorem row_3_90112 : Passed 3 90112 13 := ⟨by decide +kernel⟩
private theorem row_3_98304 : Passed 3 98304 13 := ⟨by decide +kernel⟩
private theorem row_3_106496 : Passed 3 106496 13 := ⟨by decide +kernel⟩
private theorem row_3_114688 : Passed 3 114688 13 := ⟨by decide +kernel⟩
private theorem row_3_122880 : Passed 3 122880 13 := ⟨by decide +kernel⟩

theorem base_3_0 : Passed 3 0 17 :=
  (join (join (join (join row_3_0 row_3_8192) (join row_3_16384 row_3_24576))
      (join (join row_3_32768 row_3_40960) (join row_3_49152 row_3_57344)))
      (join (join (join row_3_65536 row_3_73728) (join row_3_81920 row_3_90112))
      (join (join row_3_98304 row_3_106496) (join row_3_114688 row_3_122880))))

end ErdosWoods.Three.SmallGap
