import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 3 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_3_655360 : Passed 3 655360 13 := ⟨by decide +kernel⟩
private theorem row_3_663552 : Passed 3 663552 13 := ⟨by decide +kernel⟩
private theorem row_3_671744 : Passed 3 671744 13 := ⟨by decide +kernel⟩
private theorem row_3_679936 : Passed 3 679936 13 := ⟨by decide +kernel⟩
private theorem row_3_688128 : Passed 3 688128 13 := ⟨by decide +kernel⟩
private theorem row_3_696320 : Passed 3 696320 13 := ⟨by decide +kernel⟩
private theorem row_3_704512 : Passed 3 704512 13 := ⟨by decide +kernel⟩
private theorem row_3_712704 : Passed 3 712704 13 := ⟨by decide +kernel⟩
private theorem row_3_720896 : Passed 3 720896 13 := ⟨by decide +kernel⟩
private theorem row_3_729088 : Passed 3 729088 13 := ⟨by decide +kernel⟩
private theorem row_3_737280 : Passed 3 737280 13 := ⟨by decide +kernel⟩
private theorem row_3_745472 : Passed 3 745472 13 := ⟨by decide +kernel⟩
private theorem row_3_753664 : Passed 3 753664 13 := ⟨by decide +kernel⟩
private theorem row_3_761856 : Passed 3 761856 13 := ⟨by decide +kernel⟩
private theorem row_3_770048 : Passed 3 770048 13 := ⟨by decide +kernel⟩
private theorem row_3_778240 : Passed 3 778240 13 := ⟨by decide +kernel⟩

theorem base_3_655360 : Passed 3 655360 17 :=
  (join (join (join (join row_3_655360 row_3_663552) (join row_3_671744 row_3_679936))
      (join (join row_3_688128 row_3_696320) (join row_3_704512 row_3_712704)))
      (join (join (join row_3_720896 row_3_729088) (join row_3_737280 row_3_745472))
      (join (join row_3_753664 row_3_761856) (join row_3_770048 row_3_778240))))

end ErdosWoods.Three.SmallGap
