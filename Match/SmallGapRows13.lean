import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 5 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_5_393216 : Passed 5 393216 13 := ⟨by decide +kernel⟩
private theorem row_5_401408 : Passed 5 401408 13 := ⟨by decide +kernel⟩
private theorem row_5_409600 : Passed 5 409600 13 := ⟨by decide +kernel⟩
private theorem row_5_417792 : Passed 5 417792 13 := ⟨by decide +kernel⟩
private theorem row_5_425984 : Passed 5 425984 13 := ⟨by decide +kernel⟩
private theorem row_5_434176 : Passed 5 434176 13 := ⟨by decide +kernel⟩
private theorem row_5_442368 : Passed 5 442368 13 := ⟨by decide +kernel⟩
private theorem row_5_450560 : Passed 5 450560 13 := ⟨by decide +kernel⟩
private theorem row_5_458752 : Passed 5 458752 13 := ⟨by decide +kernel⟩
private theorem row_5_466944 : Passed 5 466944 13 := ⟨by decide +kernel⟩
private theorem row_5_475136 : Passed 5 475136 13 := ⟨by decide +kernel⟩
private theorem row_5_483328 : Passed 5 483328 13 := ⟨by decide +kernel⟩
private theorem row_5_491520 : Passed 5 491520 13 := ⟨by decide +kernel⟩
private theorem row_5_499712 : Passed 5 499712 13 := ⟨by decide +kernel⟩
private theorem row_5_507904 : Passed 5 507904 13 := ⟨by decide +kernel⟩
private theorem row_5_516096 : Passed 5 516096 13 := ⟨by decide +kernel⟩

theorem base_5_393216 : Passed 5 393216 17 :=
  (join (join (join (join row_5_393216 row_5_401408) (join row_5_409600 row_5_417792))
      (join (join row_5_425984 row_5_434176) (join row_5_442368 row_5_450560)))
      (join (join (join row_5_458752 row_5_466944) (join row_5_475136 row_5_483328))
      (join (join row_5_491520 row_5_499712) (join row_5_507904 row_5_516096))))

end ErdosWoods.Three.SmallGap
