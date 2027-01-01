import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 11 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_11_0 : Passed 11 0 13 := ⟨by decide +kernel⟩
private theorem row_11_8192 : Passed 11 8192 13 := ⟨by decide +kernel⟩
private theorem row_11_16384 : Passed 11 16384 13 := ⟨by decide +kernel⟩
private theorem row_11_24576 : Passed 11 24576 13 := ⟨by decide +kernel⟩
private theorem row_11_32768 : Passed 11 32768 13 := ⟨by decide +kernel⟩
private theorem row_11_40960 : Passed 11 40960 13 := ⟨by decide +kernel⟩
private theorem row_11_49152 : Passed 11 49152 13 := ⟨by decide +kernel⟩
private theorem row_11_57344 : Passed 11 57344 13 := ⟨by decide +kernel⟩
private theorem row_11_65536 : Passed 11 65536 13 := ⟨by decide +kernel⟩
private theorem row_11_73728 : Passed 11 73728 13 := ⟨by decide +kernel⟩
private theorem row_11_81920 : Passed 11 81920 13 := ⟨by decide +kernel⟩
private theorem row_11_90112 : Passed 11 90112 13 := ⟨by decide +kernel⟩
private theorem row_11_98304 : Passed 11 98304 13 := ⟨by decide +kernel⟩
private theorem row_11_106496 : Passed 11 106496 13 := ⟨by decide +kernel⟩
private theorem row_11_114688 : Passed 11 114688 13 := ⟨by decide +kernel⟩
private theorem row_11_122880 : Passed 11 122880 13 := ⟨by decide +kernel⟩

theorem base_11_0 : Passed 11 0 17 :=
  (join (join (join (join row_11_0 row_11_8192) (join row_11_16384 row_11_24576))
      (join (join row_11_32768 row_11_40960) (join row_11_49152 row_11_57344)))
      (join (join (join row_11_65536 row_11_73728) (join row_11_81920 row_11_90112))
      (join (join row_11_98304 row_11_106496) (join row_11_114688 row_11_122880))))

end ErdosWoods.Three.SmallGap
