import Match.SmallGapBlock

/-! # Kernel checks for multiplier intervals at base 5 -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 45000000
namespace ErdosWoods.Three.SmallGap

private theorem row_5_262144 : Passed 5 262144 13 := ⟨by decide +kernel⟩
private theorem row_5_270336 : Passed 5 270336 13 := ⟨by decide +kernel⟩
private theorem row_5_278528 : Passed 5 278528 13 := ⟨by decide +kernel⟩
private theorem row_5_286720 : Passed 5 286720 13 := ⟨by decide +kernel⟩
private theorem row_5_294912 : Passed 5 294912 13 := ⟨by decide +kernel⟩
private theorem row_5_303104 : Passed 5 303104 13 := ⟨by decide +kernel⟩
private theorem row_5_311296 : Passed 5 311296 13 := ⟨by decide +kernel⟩
private theorem row_5_319488 : Passed 5 319488 13 := ⟨by decide +kernel⟩
private theorem row_5_327680 : Passed 5 327680 13 := ⟨by decide +kernel⟩
private theorem row_5_335872 : Passed 5 335872 13 := ⟨by decide +kernel⟩
private theorem row_5_344064 : Passed 5 344064 13 := ⟨by decide +kernel⟩
private theorem row_5_352256 : Passed 5 352256 13 := ⟨by decide +kernel⟩
private theorem row_5_360448 : Passed 5 360448 13 := ⟨by decide +kernel⟩
private theorem row_5_368640 : Passed 5 368640 13 := ⟨by decide +kernel⟩
private theorem row_5_376832 : Passed 5 376832 13 := ⟨by decide +kernel⟩
private theorem row_5_385024 : Passed 5 385024 13 := ⟨by decide +kernel⟩

theorem base_5_262144 : Passed 5 262144 17 :=
  (join (join (join (join row_5_262144 row_5_270336) (join row_5_278528 row_5_286720))
      (join (join row_5_294912 row_5_303104) (join row_5_311296 row_5_319488)))
      (join (join (join row_5_327680 row_5_335872) (join row_5_344064 row_5_352256))
      (join (join row_5_360448 row_5_368640) (join row_5_376832 row_5_385024))))

end ErdosWoods.Three.SmallGap
