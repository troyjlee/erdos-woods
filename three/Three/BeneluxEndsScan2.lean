import Three.BeneluxEndsScan

/-! # Checked endpoint choices for 6200 ≤ X < 10500 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem rows6200 : batch 6200 585056281408143437569771908198 100=true := by decide +kernel
private theorem rows6300 : batch 6300 252992450655442520396919842594 100=true := by decide +kernel
private theorem rows6400 : batch 6400 565897237414182057471229978223 100=true := by decide +kernel
private theorem rows6500 : batch 6500 500866687330464950281212947766 100=true := by decide +kernel
private theorem rows6600 : batch 6600 248640166718159819467557118582 100=true := by decide +kernel
private theorem rows6700 : batch 6700 90623965813272845030483503971 100=true := by decide +kernel
private theorem rows6800 : batch 6800 478906852563565779083258704487 100=true := by decide +kernel
private theorem rows6900 : batch 6900 269066021934172536741221836410 100=true := by decide +kernel
private theorem rows7000 : batch 7000 408020181480421461433390699299 100=true := by decide +kernel
private theorem rows7100 : batch 7100 253289538277298557808117166566 100=true := by decide +kernel
private theorem rows7200 : batch 7200 271541905795155633826611799651 100=true := by decide +kernel
private theorem rows7300 : batch 7300 254515243528187778572010064486 100=true := by decide +kernel
private theorem rows7400 : batch 7400 513255741068928431102848363827 100=true := by decide +kernel
private theorem rows7500 : batch 7500 250496926325454185716896608994 100=true := by decide +kernel
private theorem rows7600 : batch 7600 566593852579775074860803519087 100=true := by decide +kernel
private theorem rows7700 : batch 7700 533361616885601927751089213286 100=true := by decide +kernel
private theorem rows7800 : batch 7800 509845364450840361736855565410 100=true := by decide +kernel
private theorem rows7900 : batch 7900 94609554575824264083435582051 100=true := by decide +kernel
private theorem rows8000 : batch 8000 253278981717529511317396990774 100=true := by decide +kernel
private theorem rows8100 : batch 8100 251445020866414003962638329491 100=true := by decide +kernel
private theorem rows8200 : batch 8200 249583241765453997874337944423 100=true := by decide +kernel
private theorem rows8300 : batch 8300 426604775553602375456419704611 100=true := by decide +kernel
private theorem rows8400 : batch 8400 506692787420464449785159820135 100=true := by decide +kernel
private theorem rows8500 : batch 8500 254516906691295748410303821419 100=true := by decide +kernel
private theorem rows8600 : batch 8600 600211375409767119058533247286 100=true := by decide +kernel
private theorem rows8700 : batch 8700 189529134693728102437393740406 100=true := by decide +kernel
private theorem rows8800 : batch 8800 490981536104076728037282353767 100=true := by decide +kernel
private theorem rows8900 : batch 8900 572899304401725073419171674214 100=true := by decide +kernel
private theorem rows9000 : batch 9000 251889758583501983427896747202 100=true := by decide +kernel
private theorem rows9100 : batch 9100 570191533177618922914098635631 100=true := by decide +kernel
private theorem rows9200 : batch 9200 570508047728543014835721543974 100=true := by decide +kernel
private theorem rows9300 : batch 9300 261735115026771989906672002194 100=true := by decide +kernel
private theorem rows9400 : batch 9400 249370432734420860479379813222 100=true := by decide +kernel
private theorem rows9500 : batch 9500 609809023337554078325256971507 100=true := by decide +kernel
private theorem rows9600 : batch 9600 250496926179033405337658307443 100=true := by decide +kernel
private theorem rows9700 : batch 9700 565974575314910017543289123437 100=true := by decide +kernel
private theorem rows9800 : batch 9800 305277205734589371477183901030 100=true := by decide +kernel
private theorem rows9900 : batch 9900 175930380389068593913031373507 100=true := by decide +kernel
private theorem rows10000 : batch 10000 407909033190353771992683276391 100=true := by decide +kernel
private theorem rows10100 : batch 10100 491272638448064620022473371494 100=true := by decide +kernel
private theorem rows10200 : batch 10200 567405037948572375766931940931 100=true := by decide +kernel
private theorem rows10300 : batch 10300 566714790033527909620955517539 100=true := by decide +kernel
private theorem rows10400 : batch 10400 619675065535068918371627196530 100=true := by decide +kernel

theorem through10500 : Checked 6200 10500 :=
  (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows6200) (chunk rows6300))
    (Checked.join (chunk rows6400)
    (Checked.join (chunk rows6500) (chunk rows6600))))
    (Checked.join
    (Checked.join (chunk rows6700) (chunk rows6800))
    (Checked.join (chunk rows6900)
    (Checked.join (chunk rows7000) (chunk rows7100)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows7200) (chunk rows7300))
    (Checked.join (chunk rows7400)
    (Checked.join (chunk rows7500) (chunk rows7600))))
    (Checked.join
    (Checked.join (chunk rows7700)
    (Checked.join (chunk rows7800) (chunk rows7900)))
    (Checked.join (chunk rows8000)
    (Checked.join (chunk rows8100) (chunk rows8200))))))
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows8300) (chunk rows8400))
    (Checked.join (chunk rows8500)
    (Checked.join (chunk rows8600) (chunk rows8700))))
    (Checked.join
    (Checked.join (chunk rows8800)
    (Checked.join (chunk rows8900) (chunk rows9000)))
    (Checked.join (chunk rows9100)
    (Checked.join (chunk rows9200) (chunk rows9300)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows9400) (chunk rows9500))
    (Checked.join (chunk rows9600)
    (Checked.join (chunk rows9700) (chunk rows9800))))
    (Checked.join
    (Checked.join (chunk rows9900)
    (Checked.join (chunk rows10000) (chunk rows10100)))
    (Checked.join (chunk rows10200)
    (Checked.join (chunk rows10300) (chunk rows10400)))))))

#print axioms through10500
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
