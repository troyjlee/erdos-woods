import Three.BeneluxEndsScan

/-! # Checked endpoint choices for 1000 ≤ X < 6200 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem rows1000 : batch 1000 249563483371334486749077779302 100=true := by decide +kernel
private theorem rows1100 : batch 1100 494676988018041405337682274663 100=true := by decide +kernel
private theorem rows1200 : batch 1200 248562644797425413631825229347 100=true := by decide +kernel
private theorem rows1300 : batch 1300 570539710601999965935293134443 100=true := by decide +kernel
private theorem rows1400 : batch 1400 560287791446184633772759214386 100=true := by decide +kernel
private theorem rows1500 : batch 1500 250419852365351753625850947426 100=true := by decide +kernel
private theorem rows1600 : batch 1600 253530379540622829374358827627 100=true := by decide +kernel
private theorem rows1700 : batch 1700 302809565590916474646362798438 100=true := by decide +kernel
private theorem rows1800 : batch 1800 176220518453666869235317941987 100=true := by decide +kernel
private theorem rows1900 : batch 1900 96064207268014383815248482915 100=true := by decide +kernel
private theorem rows2000 : batch 2000 508294311036601252619435060262 100=true := by decide +kernel
private theorem rows2100 : batch 2100 271227882886327333976833205766 100=true := by decide +kernel
private theorem rows2200 : batch 2200 254478219892542406492341645926 100=true := by decide +kernel
private theorem rows2300 : batch 2300 530886734458827232012174518646 100=true := by decide +kernel
private theorem rows2400 : batch 2400 188286659618121565237984437858 100=true := by decide +kernel
private theorem rows2500 : batch 2500 566186431602499205118121177959 100=true := by decide +kernel
private theorem rows2600 : batch 2600 570196167003175035071871805750 100=true := by decide +kernel
private theorem rows2700 : batch 2700 270323304824330212034740627154 100=true := by decide +kernel
private theorem rows2800 : batch 2800 96233383968258316632670528355 100=true := by decide +kernel
private theorem rows2900 : batch 2900 507066039968614816165582287143 100=true := by decide +kernel
private theorem rows3000 : batch 3000 483152433317046904142277583890 100=true := by decide +kernel
private theorem rows3100 : batch 3100 566013265664658145307886302058 100=true := by decide +kernel
private theorem rows3200 : batch 3200 499627823416843852795195122022 100=true := by decide +kernel
private theorem rows3300 : batch 3300 270942275193619715057095357170 100=true := by decide +kernel
private theorem rows3400 : batch 3400 566941947362884514156163512931 100=true := by decide +kernel
private theorem rows3500 : batch 3500 490963451532709812861379226934 100=true := by decide +kernel
private theorem rows3600 : batch 3600 251425376614187187991919933031 100=true := by decide +kernel
private theorem rows3700 : batch 3700 254457720096132880170739854179 100=true := by decide +kernel
private theorem rows3800 : batch 3800 605163121176786486071980665638 100=true := by decide +kernel
private theorem rows3900 : batch 3900 250436177587192550006978716870 100=true := by decide +kernel
private theorem rows4000 : batch 4000 566442691994539423538268811875 100=true := by decide +kernel
private theorem rows4100 : batch 4100 312670784776653171128831209266 100=true := by decide +kernel
private theorem rows4200 : batch 4200 270305322291636629051317364323 100=true := by decide +kernel
private theorem rows4300 : batch 4300 249622873921487401956277449574 100=true := by decide +kernel
private theorem rows4400 : batch 4400 283298950771197410831599024434 100=true := by decide +kernel
private theorem rows4500 : batch 4500 249259282394490812115154187875 100=true := by decide +kernel
private theorem rows4600 : batch 4600 328231149094110043086458925903 100=true := by decide +kernel
private theorem rows4700 : batch 4700 481064474084543230255010363175 100=true := by decide +kernel
private theorem rows4800 : batch 4800 251054236194736279170881631618 100=true := by decide +kernel
private theorem rows4900 : batch 4900 1045578648943515205227541599087 100=true := by decide +kernel
private theorem rows5000 : batch 5000 586294203682346152226570051942 100=true := by decide +kernel
private theorem rows5100 : batch 5100 267751012879291047803017966834 100=true := by decide +kernel
private theorem rows5200 : batch 5200 253277645860760583671107785578 100=true := by decide +kernel
private theorem rows5300 : batch 5300 562151953050199943868019009830 100=true := by decide +kernel
private theorem rows5400 : batch 5400 255371197190578245863081588454 100=true := by decide +kernel
private theorem rows5500 : batch 5500 427867121374177109291183796843 100=true := by decide +kernel
private theorem rows5600 : batch 5600 441758677230606314992524737827 100=true := by decide +kernel
private theorem rows5700 : batch 5700 489419655863473310117290780387 100=true := by decide +kernel
private theorem rows5800 : batch 5800 248906271332529178329675635299 100=true := by decide +kernel
private theorem rows5900 : batch 5900 289179243964547860493230353190 100=true := by decide +kernel
private theorem rows6000 : batch 6000 488196223011294664805970945746 100=true := by decide +kernel
private theorem rows6100 : batch 6100 253530450375182976113448270435 100=true := by decide +kernel

theorem through6200 : Checked 1000 6200 :=
  (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows1000)
    (Checked.join (chunk rows1100) (chunk rows1200)))
    (Checked.join (chunk rows1300)
    (Checked.join (chunk rows1400) (chunk rows1500))))
    (Checked.join
    (Checked.join (chunk rows1600)
    (Checked.join (chunk rows1700) (chunk rows1800)))
    (Checked.join
    (Checked.join (chunk rows1900) (chunk rows2000))
    (Checked.join (chunk rows2100) (chunk rows2200)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows2300)
    (Checked.join (chunk rows2400) (chunk rows2500)))
    (Checked.join (chunk rows2600)
    (Checked.join (chunk rows2700) (chunk rows2800))))
    (Checked.join
    (Checked.join (chunk rows2900)
    (Checked.join (chunk rows3000) (chunk rows3100)))
    (Checked.join
    (Checked.join (chunk rows3200) (chunk rows3300))
    (Checked.join (chunk rows3400) (chunk rows3500))))))
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows3600)
    (Checked.join (chunk rows3700) (chunk rows3800)))
    (Checked.join (chunk rows3900)
    (Checked.join (chunk rows4000) (chunk rows4100))))
    (Checked.join
    (Checked.join (chunk rows4200)
    (Checked.join (chunk rows4300) (chunk rows4400)))
    (Checked.join
    (Checked.join (chunk rows4500) (chunk rows4600))
    (Checked.join (chunk rows4700) (chunk rows4800)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows4900)
    (Checked.join (chunk rows5000) (chunk rows5100)))
    (Checked.join (chunk rows5200)
    (Checked.join (chunk rows5300) (chunk rows5400))))
    (Checked.join
    (Checked.join (chunk rows5500)
    (Checked.join (chunk rows5600) (chunk rows5700)))
    (Checked.join
    (Checked.join (chunk rows5800) (chunk rows5900))
    (Checked.join (chunk rows6000) (chunk rows6100)))))))

#print axioms through6200
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
