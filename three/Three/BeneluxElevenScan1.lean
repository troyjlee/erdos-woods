import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 1001 ≤ X < 6401, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows1001 : batch 1001 758607041799781944122880006579 100=true := by decide +kernel
private theorem rows1101 : batch 1101 881163794123135403417192740019 100=true := by decide +kernel
private theorem rows1201 : batch 1201 758106622512827407564264217361 100=true := by decide +kernel
private theorem rows1301 : batch 1301 285269855300999982967646567221 100=true := by decide +kernel
private theorem rows1401 : batch 1401 280143895723092316886379607193 100=true := by decide +kernel
private theorem rows1501 : batch 1501 759035226296790577561277076401 100=true := by decide +kernel
private theorem rows1601 : batch 1601 126765189770311414687179413813 100=true := by decide +kernel
private theorem rows1701 : batch 1701 785230082909572938071533001907 100=true := by decide +kernel
private theorem rows1801 : batch 1801 721935559340948135366010573681 100=true := by decide +kernel
private theorem rows1901 : batch 1901 48032103634007191907624241457 100=true := by decide +kernel
private theorem rows2001 : batch 2001 254147155518300555940973352466 100=true := by decide +kernel
private theorem rows2101 : batch 2101 135613941443163666988416602883 100=true := by decide +kernel
private theorem rows2201 : batch 2201 127239109946271203246170822963 100=true := by decide +kernel
private theorem rows2301 : batch 2301 265443367229413616006087259323 100=true := by decide +kernel
private theorem rows2401 : batch 2401 727968629923175483367343821617 100=true := by decide +kernel
private theorem rows2501 : batch 2501 283093215801249602559060588979 100=true := by decide +kernel
private theorem rows2601 : batch 2601 285098083501587517535935902875 100=true := by decide +kernel
private theorem rows2701 : batch 2701 768986952526279806765721916265 100=true := by decide +kernel
private theorem rows2801 : batch 2801 681941992098243859064686866865 100=true := by decide +kernel
private theorem rows2901 : batch 2901 253533019984307408082791143571 100=true := by decide +kernel
private theorem rows3001 : batch 3001 241576216658523452071138791945 100=true := by decide +kernel
private theorem rows3101 : batch 3101 283006632832329072653943151029 100=true := by decide +kernel
private theorem rows3201 : batch 3201 249813911708421926397597561011 100=true := by decide +kernel
private theorem rows3301 : batch 3301 769296437710924558276899281273 100=true := by decide +kernel
private theorem rows3401 : batch 3401 283470973681442257078081756465 100=true := by decide +kernel
private theorem rows3501 : batch 3501 879307025880469607179041216155 100=true := by decide +kernel
private theorem rows3601 : batch 3601 759537988421208294744311569203 100=true := by decide +kernel
private theorem rows3701 : batch 3701 127228860048066440085369927089 100=true := by decide +kernel
private theorem rows3801 : batch 3801 302581560588393243035990332691 100=true := by decide +kernel
private theorem rows3901 : batch 3901 759043388907710975751840961123 100=true := by decide +kernel
private theorem rows4001 : batch 4001 223800224111571458573976443185 100=true := by decide +kernel
private theorem rows4101 : batch 4101 790160692502441286312767207321 100=true := by decide +kernel
private theorem rows4201 : batch 4201 135152661145818314525658682161 100=true := by decide +kernel
private theorem rows4301 : batch 4301 124811436960743700978138724787 100=true := by decide +kernel
private theorem rows4401 : batch 4401 775474775499713406164151114905 100=true := by decide +kernel
private theorem rows4501 : batch 4501 758454941311360106805928696625 100=true := by decide +kernel
private theorem rows4601 : batch 4601 797940874661169722291581065639 100=true := by decide +kernel
private theorem rows4701 : batch 4701 240532237042271615127505181587 100=true := by decide +kernel
private theorem rows4801 : batch 4801 759352418211482840333792418497 100=true := by decide +kernel
private theorem rows4901 : batch 4901 522789324471757602613770799543 100=true := by decide +kernel
private theorem rows5001 : batch 5001 293147101841173076113285025971 100=true := by decide +kernel
private theorem rows5101 : batch 5101 133875506439645523901508983417 100=true := by decide +kernel
private theorem rows5201 : batch 5201 126638822930380291835553892789 100=true := by decide +kernel
private theorem rows5301 : batch 5301 281075976525099971934009504915 100=true := by decide +kernel
private theorem rows5401 : batch 5401 761510898709403823679892396915 100=true := by decide +kernel
private theorem rows5501 : batch 5501 847758860801203255393943501109 100=true := by decide +kernel
private theorem rows5601 : batch 5601 854704638729417858244613971601 100=true := by decide +kernel
private theorem rows5701 : batch 5701 878535128045851355806996992881 100=true := by decide +kernel
private theorem rows5801 : batch 5801 124453135666264589164837817649 100=true := by decide +kernel
private theorem rows5901 : batch 5901 144589621982273930246615176595 100=true := by decide +kernel
private theorem rows6001 : batch 6001 877923411619762033151337075561 100=true := by decide +kernel
private theorem rows6101 : batch 6101 126765225187591488056724135217 100=true := by decide +kernel
private theorem rows6201 : batch 6201 292528140704071718784885954099 100=true := by decide +kernel
private theorem rows6301 : batch 6301 760321525441835960946811523985 100=true := by decide +kernel

theorem through6401 : Checked 1001 6401 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows1001)
    (Checked.join (chunk rows1101)
    (chunk rows1201)))
    (Checked.join (chunk rows1301)
    (Checked.join (chunk rows1401)
    (chunk rows1501))))
    (Checked.join (Checked.join (chunk rows1601)
    (Checked.join (chunk rows1701)
    (chunk rows1801)))
    (Checked.join (Checked.join (chunk rows1901)
    (chunk rows2001))
    (Checked.join (chunk rows2101)
    (chunk rows2201)))))
    (Checked.join (Checked.join (Checked.join (chunk rows2301)
    (Checked.join (chunk rows2401)
    (chunk rows2501)))
    (Checked.join (Checked.join (chunk rows2601)
    (chunk rows2701))
    (Checked.join (chunk rows2801)
    (chunk rows2901))))
    (Checked.join (Checked.join (chunk rows3001)
    (Checked.join (chunk rows3101)
    (chunk rows3201)))
    (Checked.join (Checked.join (chunk rows3301)
    (chunk rows3401))
    (Checked.join (chunk rows3501)
    (chunk rows3601))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows3701)
    (Checked.join (chunk rows3801)
    (chunk rows3901)))
    (Checked.join (chunk rows4001)
    (Checked.join (chunk rows4101)
    (chunk rows4201))))
    (Checked.join (Checked.join (chunk rows4301)
    (Checked.join (chunk rows4401)
    (chunk rows4501)))
    (Checked.join (Checked.join (chunk rows4601)
    (chunk rows4701))
    (Checked.join (chunk rows4801)
    (chunk rows4901)))))
    (Checked.join (Checked.join (Checked.join (chunk rows5001)
    (Checked.join (chunk rows5101)
    (chunk rows5201)))
    (Checked.join (Checked.join (chunk rows5301)
    (chunk rows5401))
    (Checked.join (chunk rows5501)
    (chunk rows5601))))
    (Checked.join (Checked.join (chunk rows5701)
    (Checked.join (chunk rows5801)
    (chunk rows5901)))
    (Checked.join (Checked.join (chunk rows6001)
    (chunk rows6101))
    (Checked.join (chunk rows6201)
    (chunk rows6301)))))))

#print axioms through6401
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
