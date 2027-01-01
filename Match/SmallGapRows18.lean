import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at bases 23 to 47 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_23_0 : Passed 23 0 13 := ⟨by decide +kernel⟩
private theorem row_23_8192 : Passed 23 8192 13 := ⟨by decide +kernel⟩

theorem base_23_0 : Passed 23 0 14 :=
  (join row_23_0 row_23_8192)

private theorem row_29_0 : Passed 29 0 13 := ⟨by decide +kernel⟩
private theorem row_29_8192 : Passed 29 8192 13 := ⟨by decide +kernel⟩

theorem base_29_0 : Passed 29 0 14 :=
  (join row_29_0 row_29_8192)

private theorem row_31_0 : Passed 31 0 13 := ⟨by decide +kernel⟩
private theorem row_31_8192 : Passed 31 8192 13 := ⟨by decide +kernel⟩

theorem base_31_0 : Passed 31 0 14 :=
  (join row_31_0 row_31_8192)

private theorem row_37_0 : Passed 37 0 13 := ⟨by decide +kernel⟩

theorem base_37_0 : Passed 37 0 13 :=
  row_37_0

private theorem row_41_0 : Passed 41 0 13 := ⟨by decide +kernel⟩

theorem base_41_0 : Passed 41 0 13 :=
  row_41_0

private theorem row_43_0 : Passed 43 0 13 := ⟨by decide +kernel⟩

theorem base_43_0 : Passed 43 0 13 :=
  row_43_0

private theorem row_47_0 : Passed 47 0 12 := ⟨by decide +kernel⟩

theorem base_47_0 : Passed 47 0 12 :=
  row_47_0

end ErdosWoods.Three.SmallGap
