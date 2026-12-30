import Three.BeneluxEndsScan

/-! # Checked endpoint choices for 10500 ≤ X < 14500 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem rows10500 : batch 10500 270300188267625118326264641314 100=true := by decide +kernel
private theorem rows10600 : batch 10600 566622560735766477972655288939 100=true := by decide +kernel
private theorem rows10700 : batch 10700 610037827901222174433310026038 100=true := by decide +kernel
private theorem rows10800 : batch 10800 171268606589570944511566362162 100=true := by decide +kernel
private theorem rows10900 : batch 10900 96078714673844960195498189671 100=true := by decide +kernel
private theorem rows11000 : batch 11000 571434312995602808379768453478 100=true := by decide +kernel
private theorem rows11100 : batch 11100 270397049298498046481884460206 100=true := by decide +kernel
private theorem rows11200 : batch 11200 408179842021053253394507209318 100=true := by decide +kernel
private theorem rows11300 : batch 11300 574228207273198209440526052450 100=true := by decide +kernel
private theorem rows11400 : batch 11400 247943972397470253683474507570 100=true := by decide +kernel
private theorem rows11500 : batch 11500 252678054070809413494466122606 100=true := by decide +kernel
private theorem rows11600 : batch 11600 511089344893523082311795698790 100=true := by decide +kernel
private theorem rows11700 : batch 11700 252972653738591987290029498930 100=true := by decide +kernel
private theorem rows11800 : batch 11800 252795320766251317184364417651 100=true := by decide +kernel
private theorem rows11900 : batch 11900 513246314414207606314223422247 100=true := by decide +kernel
private theorem rows12000 : batch 12000 251673055094028577753303033415 100=true := by decide +kernel
private theorem rows12100 : batch 12100 130664812891152467650870131315 100=true := by decide +kernel
private theorem rows12200 : batch 12200 273395188509418551473674349862 100=true := by decide +kernel
private theorem rows12300 : batch 12300 489124375730933278174754584131 100=true := by decide +kernel
private theorem rows12400 : batch 12400 249583311406218456876729971563 100=true := by decide +kernel
private theorem rows12500 : batch 12500 486325725210239856630975128932 100=true := by decide +kernel
private theorem rows12600 : batch 12600 256067650986714845014487671971 100=true := by decide +kernel
private theorem rows12700 : batch 12700 566400122229950309398217896815 100=true := by decide +kernel
private theorem rows12800 : batch 12800 491282323137344430780943120754 100=true := by decide +kernel
private theorem rows12900 : batch 12900 249800735966149441606761260626 100=true := by decide +kernel
private theorem rows13000 : batch 13000 413804666025049255075745350251 100=true := by decide +kernel
private theorem rows13100 : batch 13100 606096406228003845410643208486 100=true := by decide +kernel
private theorem rows13200 : batch 13200 262199629204170391332468237899 100=true := by decide +kernel
private theorem rows13300 : batch 13300 723483323267746968277958955875 100=true := by decide +kernel
private theorem rows13400 : batch 13400 504593787257939351704937131110 100=true := by decide +kernel
private theorem rows13500 : batch 13500 271541749293051246059654952546 100=true := by decide +kernel
private theorem rows13600 : batch 13600 249563870607403713113650246246 100=true := by decide +kernel
private theorem rows13700 : batch 13700 518526662641660258309354433331 100=true := by decide +kernel
private theorem rows13800 : batch 13800 249490948120823362820229767906 100=true := by decide +kernel
private theorem rows13900 : batch 13900 253688825570585235831106254435 100=true := by decide +kernel
private theorem rows14000 : batch 14000 391927946163054628269388612402 100=true := by decide +kernel
private theorem rows14100 : batch 14100 270013672428734688312617676898 100=true := by decide +kernel
private theorem rows14200 : batch 14200 571680738236305018802784367206 100=true := by decide +kernel
private theorem rows14300 : batch 14300 273087212365155259546942517030 100=true := by decide +kernel
private theorem rows14400 : batch 14400 493075442801187941226551649507 100=true := by decide +kernel

theorem through14500 : Checked 10500 14500 :=
  (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows10500) (chunk rows10600))
    (Checked.join (chunk rows10700)
    (Checked.join (chunk rows10800) (chunk rows10900))))
    (Checked.join
    (Checked.join (chunk rows11000) (chunk rows11100))
    (Checked.join (chunk rows11200)
    (Checked.join (chunk rows11300) (chunk rows11400)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows11500) (chunk rows11600))
    (Checked.join (chunk rows11700)
    (Checked.join (chunk rows11800) (chunk rows11900))))
    (Checked.join
    (Checked.join (chunk rows12000) (chunk rows12100))
    (Checked.join (chunk rows12200)
    (Checked.join (chunk rows12300) (chunk rows12400))))))
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows12500) (chunk rows12600))
    (Checked.join (chunk rows12700)
    (Checked.join (chunk rows12800) (chunk rows12900))))
    (Checked.join
    (Checked.join (chunk rows13000) (chunk rows13100))
    (Checked.join (chunk rows13200)
    (Checked.join (chunk rows13300) (chunk rows13400)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows13500) (chunk rows13600))
    (Checked.join (chunk rows13700)
    (Checked.join (chunk rows13800) (chunk rows13900))))
    (Checked.join
    (Checked.join (chunk rows14000) (chunk rows14100))
    (Checked.join (chunk rows14200)
    (Checked.join (chunk rows14300) (chunk rows14400)))))))

#print axioms through14500
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
