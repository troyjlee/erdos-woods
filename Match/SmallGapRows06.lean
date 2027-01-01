import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 3 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_3_524288 : Passed 3 524288 13 := ⟨by decide +kernel⟩
private theorem row_3_532480 : Passed 3 532480 13 := ⟨by decide +kernel⟩
private theorem row_3_540672 : Passed 3 540672 13 := ⟨by decide +kernel⟩
private theorem row_3_548864 : Passed 3 548864 13 := ⟨by decide +kernel⟩
private theorem row_3_557056 : Passed 3 557056 13 := ⟨by decide +kernel⟩
private theorem row_3_565248 : Passed 3 565248 13 := ⟨by decide +kernel⟩
private theorem row_3_573440 : Passed 3 573440 13 := ⟨by decide +kernel⟩
private theorem row_3_581632 : Passed 3 581632 13 := ⟨by decide +kernel⟩
private theorem row_3_589824 : Passed 3 589824 13 := ⟨by decide +kernel⟩
private theorem row_3_598016 : Passed 3 598016 13 := ⟨by decide +kernel⟩
private theorem row_3_606208 : Passed 3 606208 13 := ⟨by decide +kernel⟩
private theorem row_3_614400 : Passed 3 614400 13 := ⟨by decide +kernel⟩
private theorem row_3_622592 : Passed 3 622592 13 := ⟨by decide +kernel⟩
private theorem row_3_630784 : Passed 3 630784 13 := ⟨by decide +kernel⟩
private theorem row_3_638976 : Passed 3 638976 13 := ⟨by decide +kernel⟩
private theorem row_3_647168 : Passed 3 647168 13 := ⟨by decide +kernel⟩

theorem base_3_524288 : Passed 3 524288 17 :=
  (join (join (join (join row_3_524288 row_3_532480) (join row_3_540672 row_3_548864))
      (join (join row_3_557056 row_3_565248) (join row_3_573440 row_3_581632)))
      (join (join (join row_3_589824 row_3_598016) (join row_3_606208 row_3_614400))
      (join (join row_3_622592 row_3_630784) (join row_3_638976 row_3_647168))))

end ErdosWoods.Three.SmallGap
