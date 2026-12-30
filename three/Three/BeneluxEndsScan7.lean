import Three.BeneluxEndsScan

/-! # Checked endpoint choices for 25200 ≤ X < 28700 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem rows25200 : batch 25200 177768244848787048565685298998 100=true := by decide +kernel
private theorem rows25300 : batch 25300 407948937189489478020759958115 100=true := by decide +kernel
private theorem rows25400 : batch 25400 377309633008709275063042648371 100=true := by decide +kernel
private theorem rows25500 : batch 25500 188600376233859461204851242631 100=true := by decide +kernel
private theorem rows25600 : batch 25600 253548550033155683495313613667 100=true := by decide +kernel
private theorem rows25700 : batch 25700 611042140645513190655278648614 100=true := by decide +kernel
private theorem rows25800 : batch 25800 498100799933155838755206538458 100=true := by decide +kernel
private theorem rows25900 : batch 25900 268385657945993694298587476583 100=true := by decide +kernel
private theorem rows26000 : batch 26000 570514400491910631932527077478 100=true := by decide +kernel
private theorem rows26100 : batch 26100 255371310342676429166178739826 100=true := by decide +kernel
private theorem rows26200 : batch 26200 254481820684527596773645419375 100=true := by decide +kernel
private theorem rows26300 : batch 26300 522534265919227064376343355703 100=true := by decide +kernel
private theorem rows26400 : batch 26400 253533936551614583163481305330 100=true := by decide +kernel
private theorem rows26500 : batch 26500 91383246776617970136356437611 100=true := by decide +kernel
private theorem rows26600 : batch 26600 562763972576705743541727557923 100=true := by decide +kernel
private theorem rows26700 : batch 26700 588145066100730599675599627890 100=true := by decide +kernel
private theorem rows26800 : batch 26800 289429455361283086126163533419 100=true := by decide +kernel
private theorem rows26900 : batch 26900 253278661708023824648596831334 100=true := by decide +kernel
private theorem rows27000 : batch 27000 508936250955937423019203585255 100=true := by decide +kernel
private theorem rows27100 : batch 27100 249467214660607294512202855015 100=true := by decide +kernel
private theorem rows27200 : batch 27200 570191311525130881207268175411 100=true := by decide +kernel
private theorem rows27300 : batch 27300 275194073445045590128792511370 100=true := by decide +kernel
private theorem rows27400 : batch 27400 254486716902129298315497857638 100=true := by decide +kernel
private theorem rows27500 : batch 27500 305581870588278466125769374006 100=true := by decide +kernel
private theorem rows27600 : batch 27600 267824458848248533227447461683 100=true := by decide +kernel
private theorem rows27700 : batch 27700 407498006681640294479188676203 100=true := by decide +kernel
private theorem rows27800 : batch 27800 570514413714042468840892496678 100=true := by decide +kernel
private theorem rows27900 : batch 27900 270305174451142708967925429811 100=true := by decide +kernel
private theorem rows28000 : batch 28000 91282830320385984585787672139 100=true := by decide +kernel
private theorem rows28100 : batch 28100 497469592199247748188087656934 100=true := by decide +kernel
private theorem rows28200 : batch 28200 255371159065594008792100973875 100=true := by decide +kernel
private theorem rows28300 : batch 28300 570312206169522271768277387874 100=true := by decide +kernel
private theorem rows28400 : batch 28400 494377160174610920788952771431 100=true := by decide +kernel
private theorem rows28500 : batch 28500 251986620591886294639623353906 100=true := by decide +kernel
private theorem rows28600 : batch 28600 254539875401042097659252798062 100=true := by decide +kernel

theorem through28700 : Checked 25200 28700 :=
  (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows25200) (chunk rows25300))
    (Checked.join (chunk rows25400) (chunk rows25500)))
    (Checked.join
    (Checked.join (chunk rows25600) (chunk rows25700))
    (Checked.join (chunk rows25800) (chunk rows25900))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows26000) (chunk rows26100))
    (Checked.join (chunk rows26200) (chunk rows26300)))
    (Checked.join
    (Checked.join (chunk rows26400) (chunk rows26500))
    (Checked.join (chunk rows26600)
    (Checked.join (chunk rows26700) (chunk rows26800))))))
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows26900) (chunk rows27000))
    (Checked.join (chunk rows27100) (chunk rows27200)))
    (Checked.join
    (Checked.join (chunk rows27300) (chunk rows27400))
    (Checked.join (chunk rows27500)
    (Checked.join (chunk rows27600) (chunk rows27700)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows27800) (chunk rows27900))
    (Checked.join (chunk rows28000) (chunk rows28100)))
    (Checked.join
    (Checked.join (chunk rows28200) (chunk rows28300))
    (Checked.join (chunk rows28400)
    (Checked.join (chunk rows28500) (chunk rows28600)))))))

#print axioms through28700
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
