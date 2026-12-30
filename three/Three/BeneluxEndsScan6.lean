import Three.BeneluxEndsScan

/-! # Checked endpoint choices for 21800 ≤ X < 25200 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem rows21800 : batch 21800 571438942672236498732843231078 100=true := by decide +kernel
private theorem rows21900 : batch 21900 252290816331038811728727319794 100=true := by decide +kernel
private theorem rows22000 : batch 22000 91068736878259586333116144494 100=true := by decide +kernel
private theorem rows22100 : batch 22100 491276580443185123980823652727 100=true := by decide +kernel
private theorem rows22200 : batch 22200 569188996908464664840224453171 100=true := by decide +kernel
private theorem rows22300 : batch 22300 249680933052750031307516836454 100=true := by decide +kernel
private theorem rows22400 : batch 22400 246160732045173939487831648566 100=true := by decide +kernel
private theorem rows22500 : batch 22500 185834199392164180260810073827 100=true := by decide +kernel
private theorem rows22600 : batch 22600 91576542686116033018693303655 100=true := by decide +kernel
private theorem rows22700 : batch 22700 490966779638935966193210827622 100=true := by decide +kernel
private theorem rows22800 : batch 22800 251734861541010789460924901075 100=true := by decide +kernel
private theorem rows22900 : batch 22900 570751301185214722524629424739 100=true := by decide +kernel
private theorem rows23000 : batch 23000 570191309976037903215568841830 100=true := by decide +kernel
private theorem rows23100 : batch 23100 268385702032764946747320677170 100=true := by decide +kernel
private theorem rows23200 : batch 23200 249815381481919626750515540843 100=true := by decide +kernel
private theorem rows23300 : batch 23300 550620322241441913601113877606 100=true := by decide +kernel
private theorem rows23400 : batch 23400 250187931353390284645605783106 100=true := by decide +kernel
private theorem rows23500 : batch 23500 412353959473342526823390933863 100=true := by decide +kernel
private theorem rows23600 : batch 23600 617236675364337415051270318886 100=true := by decide +kernel
private theorem rows23700 : batch 23700 507985129877974877695252051654 100=true := by decide +kernel
private theorem rows23800 : batch 23800 570195159955065381073717761891 100=true := by decide +kernel
private theorem rows23900 : batch 23900 521921321639222510362245161842 100=true := by decide +kernel
private theorem rows24000 : batch 24000 251657490225106552845876225139 100=true := by decide +kernel
private theorem rows24100 : batch 24100 254012660952018050034840056422 100=true := by decide +kernel
private theorem rows24200 : batch 24200 493758503081499454176266238534 100=true := by decide +kernel
private theorem rows24300 : batch 24300 252296105638625048828525493287 100=true := by decide +kernel
private theorem rows24400 : batch 24400 570926340490516186209634956907 100=true := by decide +kernel
private theorem rows24500 : batch 24500 490963149245915112151202339170 100=true := by decide +kernel
private theorem rows24600 : batch 24600 251658699034494606047990719554 100=true := by decide +kernel
private theorem rows24700 : batch 24700 609554241395667199010380606318 100=true := by decide +kernel
private theorem rows24800 : batch 24800 585362125412514005694935346022 100=true := by decide +kernel
private theorem rows24900 : batch 24900 191245048649665855146833426018 100=true := by decide +kernel
private theorem rows25000 : batch 25000 89832226529756510931407745639 100=true := by decide +kernel
private theorem rows25100 : batch 25100 535843308482918470782112984182 100=true := by decide +kernel

theorem through25200 : Checked 21800 25200 :=
  (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows21800) (chunk rows21900))
    (Checked.join (chunk rows22000) (chunk rows22100)))
    (Checked.join
    (Checked.join (chunk rows22200) (chunk rows22300))
    (Checked.join (chunk rows22400) (chunk rows22500))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows22600) (chunk rows22700))
    (Checked.join (chunk rows22800) (chunk rows22900)))
    (Checked.join
    (Checked.join (chunk rows23000) (chunk rows23100))
    (Checked.join (chunk rows23200)
    (Checked.join (chunk rows23300) (chunk rows23400))))))
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows23500) (chunk rows23600))
    (Checked.join (chunk rows23700) (chunk rows23800)))
    (Checked.join
    (Checked.join (chunk rows23900) (chunk rows24000))
    (Checked.join (chunk rows24100) (chunk rows24200))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows24300) (chunk rows24400))
    (Checked.join (chunk rows24500) (chunk rows24600)))
    (Checked.join
    (Checked.join (chunk rows24700) (chunk rows24800))
    (Checked.join (chunk rows24900)
    (Checked.join (chunk rows25000) (chunk rows25100)))))))

#print axioms through25200
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
