import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 3 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_3_786432 : Passed 3 786432 13 := ⟨by decide +kernel⟩
private theorem row_3_794624 : Passed 3 794624 13 := ⟨by decide +kernel⟩
private theorem row_3_802816 : Passed 3 802816 13 := ⟨by decide +kernel⟩
private theorem row_3_811008 : Passed 3 811008 13 := ⟨by decide +kernel⟩
private theorem row_3_819200 : Passed 3 819200 13 := ⟨by decide +kernel⟩
private theorem row_3_827392 : Passed 3 827392 13 := ⟨by decide +kernel⟩
private theorem row_3_835584 : Passed 3 835584 13 := ⟨by decide +kernel⟩
private theorem row_3_843776 : Passed 3 843776 13 := ⟨by decide +kernel⟩
private theorem row_3_851968 : Passed 3 851968 13 := ⟨by decide +kernel⟩
private theorem row_3_860160 : Passed 3 860160 13 := ⟨by decide +kernel⟩
private theorem row_3_868352 : Passed 3 868352 13 := ⟨by decide +kernel⟩
private theorem row_3_876544 : Passed 3 876544 13 := ⟨by decide +kernel⟩
private theorem row_3_884736 : Passed 3 884736 13 := ⟨by decide +kernel⟩
private theorem row_3_892928 : Passed 3 892928 13 := ⟨by decide +kernel⟩
private theorem row_3_901120 : Passed 3 901120 13 := ⟨by decide +kernel⟩
private theorem row_3_909312 : Passed 3 909312 13 := ⟨by decide +kernel⟩

theorem base_3_786432 : Passed 3 786432 17 :=
  (join (join (join (join row_3_786432 row_3_794624) (join row_3_802816 row_3_811008))
      (join (join row_3_819200 row_3_827392) (join row_3_835584 row_3_843776)))
      (join (join (join row_3_851968 row_3_860160) (join row_3_868352 row_3_876544))
      (join (join row_3_884736 row_3_892928) (join row_3_901120 row_3_909312))))

end ErdosWoods.Three.SmallGap
