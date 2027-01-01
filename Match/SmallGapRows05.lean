import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 3 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_3_393216 : Passed 3 393216 13 := ⟨by decide +kernel⟩
private theorem row_3_401408 : Passed 3 401408 13 := ⟨by decide +kernel⟩
private theorem row_3_409600 : Passed 3 409600 13 := ⟨by decide +kernel⟩
private theorem row_3_417792 : Passed 3 417792 13 := ⟨by decide +kernel⟩
private theorem row_3_425984 : Passed 3 425984 13 := ⟨by decide +kernel⟩
private theorem row_3_434176 : Passed 3 434176 13 := ⟨by decide +kernel⟩
private theorem row_3_442368 : Passed 3 442368 13 := ⟨by decide +kernel⟩
private theorem row_3_450560 : Passed 3 450560 13 := ⟨by decide +kernel⟩
private theorem row_3_458752 : Passed 3 458752 13 := ⟨by decide +kernel⟩
private theorem row_3_466944 : Passed 3 466944 13 := ⟨by decide +kernel⟩
private theorem row_3_475136 : Passed 3 475136 13 := ⟨by decide +kernel⟩
private theorem row_3_483328 : Passed 3 483328 13 := ⟨by decide +kernel⟩
private theorem row_3_491520 : Passed 3 491520 13 := ⟨by decide +kernel⟩
private theorem row_3_499712 : Passed 3 499712 13 := ⟨by decide +kernel⟩
private theorem row_3_507904 : Passed 3 507904 13 := ⟨by decide +kernel⟩
private theorem row_3_516096 : Passed 3 516096 13 := ⟨by decide +kernel⟩

theorem base_3_393216 : Passed 3 393216 17 :=
  (join (join (join (join row_3_393216 row_3_401408) (join row_3_409600 row_3_417792))
      (join (join row_3_425984 row_3_434176) (join row_3_442368 row_3_450560)))
      (join (join (join row_3_458752 row_3_466944) (join row_3_475136 row_3_483328))
      (join (join row_3_491520 row_3_499712) (join row_3_507904 row_3_516096))))

end ErdosWoods.Three.SmallGap
