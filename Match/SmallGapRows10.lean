import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 5 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_5_0 : Passed 5 0 13 := ⟨by decide +kernel⟩
private theorem row_5_8192 : Passed 5 8192 13 := ⟨by decide +kernel⟩
private theorem row_5_16384 : Passed 5 16384 13 := ⟨by decide +kernel⟩
private theorem row_5_24576 : Passed 5 24576 13 := ⟨by decide +kernel⟩
private theorem row_5_32768 : Passed 5 32768 13 := ⟨by decide +kernel⟩
private theorem row_5_40960 : Passed 5 40960 13 := ⟨by decide +kernel⟩
private theorem row_5_49152 : Passed 5 49152 13 := ⟨by decide +kernel⟩
private theorem row_5_57344 : Passed 5 57344 13 := ⟨by decide +kernel⟩
private theorem row_5_65536 : Passed 5 65536 13 := ⟨by decide +kernel⟩
private theorem row_5_73728 : Passed 5 73728 13 := ⟨by decide +kernel⟩
private theorem row_5_81920 : Passed 5 81920 13 := ⟨by decide +kernel⟩
private theorem row_5_90112 : Passed 5 90112 13 := ⟨by decide +kernel⟩
private theorem row_5_98304 : Passed 5 98304 13 := ⟨by decide +kernel⟩
private theorem row_5_106496 : Passed 5 106496 13 := ⟨by decide +kernel⟩
private theorem row_5_114688 : Passed 5 114688 13 := ⟨by decide +kernel⟩
private theorem row_5_122880 : Passed 5 122880 13 := ⟨by decide +kernel⟩

theorem base_5_0 : Passed 5 0 17 :=
  (join (join (join (join row_5_0 row_5_8192) (join row_5_16384 row_5_24576))
      (join (join row_5_32768 row_5_40960) (join row_5_49152 row_5_57344)))
      (join (join (join row_5_65536 row_5_73728) (join row_5_81920 row_5_90112))
      (join (join row_5_98304 row_5_106496) (join row_5_114688 row_5_122880))))

end ErdosWoods.Three.SmallGap
