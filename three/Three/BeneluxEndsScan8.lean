import Three.BeneluxEndsScan

/-! # Checked endpoint choices for 28700 ≤ X < 32000 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem rows28700 : batch 28700 412042072834926787645288115494 100=true := by decide +kernel
private theorem rows28800 : batch 28800 175911336250950826638227748454 100=true := by decide +kernel
private theorem rows28900 : batch 28900 566171965802944229271106155363 100=true := by decide +kernel
private theorem rows29000 : batch 29000 606401076563693833574767864626 100=true := by decide +kernel
private theorem rows29100 : batch 29100 509163832407947892398458353299 100=true := by decide +kernel
private theorem rows29200 : batch 29200 96045799696395248836944294499 100=true := by decide +kernel
private theorem rows29300 : batch 29300 545447022793851937115547577959 100=true := by decide +kernel
private theorem rows29400 : batch 29400 585050070624901418772905305490 100=true := by decide +kernel
private theorem rows29500 : batch 29500 571448624477862579454798426731 100=true := by decide +kernel
private theorem rows29600 : batch 29600 540495275770935428766950894950 100=true := by decide +kernel
private theorem rows29700 : batch 29700 248016053063766853485763703399 100=true := by decide +kernel
private theorem rows29800 : batch 29800 249331741216495552518527857511 100=true := by decide +kernel
private theorem rows29900 : batch 29900 491248459336765025417430265139 100=true := by decide +kernel
private theorem rows30000 : batch 30000 250497223022890370811557258851 100=true := by decide +kernel
private theorem rows30100 : batch 30100 94977378543662851305043759911 100=true := by decide +kernel
private theorem rows30200 : batch 30200 285788185203258393482805797991 100=true := by decide +kernel
private theorem rows30300 : batch 30300 506131695323088044820191981682 100=true := by decide +kernel
private theorem rows30400 : batch 30400 725246929994909758597074489958 100=true := by decide +kernel
private theorem rows30500 : batch 30500 492838211938500874952118569330 100=true := by decide +kernel
private theorem rows30600 : batch 30600 250496959364464820331489732146 100=true := by decide +kernel
private theorem rows30700 : batch 30700 348600084051961897572912739949 100=true := by decide +kernel
private theorem rows30800 : batch 30800 284227161730925967391401908519 100=true := by decide +kernel
private theorem rows30900 : batch 30900 492436827778520268292235666887 100=true := by decide +kernel
private theorem rows31000 : batch 31000 566379870353146366646011961186 100=true := by decide +kernel
private theorem rows31100 : batch 31100 253588140870080811577141045878 100=true := by decide +kernel
private theorem rows31200 : batch 31200 507694680145479577326758143586 100=true := by decide +kernel
private theorem rows31300 : batch 31300 249592947099896528591051485798 100=true := by decide +kernel
private theorem rows31400 : batch 31400 261023055907615401013222256422 100=true := by decide +kernel
private theorem rows31500 : batch 31500 256377294196629643919437669542 100=true := by decide +kernel
private theorem rows31600 : batch 31600 571458267555972258948742279787 100=true := by decide +kernel
private theorem rows31700 : batch 31700 524701867037258168649135844642 100=true := by decide +kernel
private theorem rows31800 : batch 31800 169723301809235405098561250822 100=true := by decide +kernel
private theorem rows31900 : batch 31900 566729170815433774393538593359 100=true := by decide +kernel

theorem through32000 : Checked 28700 32000 :=
  (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows28700) (chunk rows28800))
    (Checked.join (chunk rows28900) (chunk rows29000)))
    (Checked.join
    (Checked.join (chunk rows29100) (chunk rows29200))
    (Checked.join (chunk rows29300) (chunk rows29400))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows29500) (chunk rows29600))
    (Checked.join (chunk rows29700) (chunk rows29800)))
    (Checked.join
    (Checked.join (chunk rows29900) (chunk rows30000))
    (Checked.join (chunk rows30100) (chunk rows30200)))))
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows30300) (chunk rows30400))
    (Checked.join (chunk rows30500) (chunk rows30600)))
    (Checked.join
    (Checked.join (chunk rows30700) (chunk rows30800))
    (Checked.join (chunk rows30900) (chunk rows31000))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows31100) (chunk rows31200))
    (Checked.join (chunk rows31300) (chunk rows31400)))
    (Checked.join
    (Checked.join (chunk rows31500) (chunk rows31600))
    (Checked.join (chunk rows31700)
    (Checked.join (chunk rows31800) (chunk rows31900)))))))

#print axioms through32000
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
