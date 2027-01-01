import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 3 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_3_917504 : Passed 3 917504 13 := ⟨by decide +kernel⟩
private theorem row_3_925696 : Passed 3 925696 13 := ⟨by decide +kernel⟩
private theorem row_3_933888 : Passed 3 933888 13 := ⟨by decide +kernel⟩
private theorem row_3_942080 : Passed 3 942080 13 := ⟨by decide +kernel⟩
private theorem row_3_950272 : Passed 3 950272 13 := ⟨by decide +kernel⟩
private theorem row_3_958464 : Passed 3 958464 13 := ⟨by decide +kernel⟩
private theorem row_3_966656 : Passed 3 966656 13 := ⟨by decide +kernel⟩
private theorem row_3_974848 : Passed 3 974848 13 := ⟨by decide +kernel⟩
private theorem row_3_983040 : Passed 3 983040 13 := ⟨by decide +kernel⟩
private theorem row_3_991232 : Passed 3 991232 13 := ⟨by decide +kernel⟩
private theorem row_3_999424 : Passed 3 999424 13 := ⟨by decide +kernel⟩
private theorem row_3_1007616 : Passed 3 1007616 13 := ⟨by decide +kernel⟩
private theorem row_3_1015808 : Passed 3 1015808 13 := ⟨by decide +kernel⟩
private theorem row_3_1024000 : Passed 3 1024000 13 := ⟨by decide +kernel⟩
private theorem row_3_1032192 : Passed 3 1032192 13 := ⟨by decide +kernel⟩
private theorem row_3_1040384 : Passed 3 1040384 13 := ⟨by decide +kernel⟩

theorem base_3_917504 : Passed 3 917504 17 :=
  (join (join (join (join row_3_917504 row_3_925696) (join row_3_933888 row_3_942080))
      (join (join row_3_950272 row_3_958464) (join row_3_966656 row_3_974848)))
      (join (join (join row_3_983040 row_3_991232) (join row_3_999424 row_3_1007616))
      (join (join row_3_1015808 row_3_1024000) (join row_3_1032192 row_3_1040384))))

end ErdosWoods.Three.SmallGap
