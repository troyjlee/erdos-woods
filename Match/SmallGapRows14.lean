import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 7 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_7_0 : Passed 7 0 13 := ⟨by decide +kernel⟩
private theorem row_7_8192 : Passed 7 8192 13 := ⟨by decide +kernel⟩
private theorem row_7_16384 : Passed 7 16384 13 := ⟨by decide +kernel⟩
private theorem row_7_24576 : Passed 7 24576 13 := ⟨by decide +kernel⟩
private theorem row_7_32768 : Passed 7 32768 13 := ⟨by decide +kernel⟩
private theorem row_7_40960 : Passed 7 40960 13 := ⟨by decide +kernel⟩
private theorem row_7_49152 : Passed 7 49152 13 := ⟨by decide +kernel⟩
private theorem row_7_57344 : Passed 7 57344 13 := ⟨by decide +kernel⟩
private theorem row_7_65536 : Passed 7 65536 13 := ⟨by decide +kernel⟩
private theorem row_7_73728 : Passed 7 73728 13 := ⟨by decide +kernel⟩
private theorem row_7_81920 : Passed 7 81920 13 := ⟨by decide +kernel⟩
private theorem row_7_90112 : Passed 7 90112 13 := ⟨by decide +kernel⟩
private theorem row_7_98304 : Passed 7 98304 13 := ⟨by decide +kernel⟩
private theorem row_7_106496 : Passed 7 106496 13 := ⟨by decide +kernel⟩
private theorem row_7_114688 : Passed 7 114688 13 := ⟨by decide +kernel⟩
private theorem row_7_122880 : Passed 7 122880 13 := ⟨by decide +kernel⟩

theorem base_7_0 : Passed 7 0 17 :=
  (join (join (join (join row_7_0 row_7_8192) (join row_7_16384 row_7_24576))
      (join (join row_7_32768 row_7_40960) (join row_7_49152 row_7_57344)))
      (join (join (join row_7_65536 row_7_73728) (join row_7_81920 row_7_90112))
      (join (join row_7_98304 row_7_106496) (join row_7_114688 row_7_122880))))

end ErdosWoods.Three.SmallGap
