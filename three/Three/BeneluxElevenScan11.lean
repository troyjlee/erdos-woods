import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 55001 ≤ X < 60401, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows55001 : batch 55001 879935021241164286649081475509 100=true := by decide +kernel
private theorem rows55101 : batch 55101 679539146075473772702395374739 100=true := by decide +kernel
private theorem rows55201 : batch 55201 254659662891630980149577620273 100=true := by decide +kernel
private theorem rows55301 : batch 55301 285173161888280148997918280497 100=true := by decide +kernel
private theorem rows55401 : batch 55401 756750357207743389659853042323 100=true := by decide +kernel
private theorem rows55501 : batch 55501 90554782600144566447405930217 100=true := by decide +kernel
private theorem rows55601 : batch 55601 758607869246936368334266158519 100=true := by decide +kernel
private theorem rows55701 : batch 55701 245490792565312377761293776435 100=true := by decide +kernel
private theorem rows55801 : batch 55801 759044746415266194335586376569 100=true := by decide +kernel
private theorem rows55901 : batch 55901 57065027346479029337162724149 100=true := by decide +kernel
private theorem rows56001 : batch 56001 245481576838874937671541790867 100=true := by decide +kernel
private theorem rows56101 : batch 56101 762323504507587573253999336225 100=true := by decide +kernel
private theorem rows56201 : batch 56201 285589005816724708991675103292 100=true := by decide +kernel
private theorem rows56301 : batch 56301 899734706743075662788459468699 100=true := by decide +kernel
private theorem rows56401 : batch 56401 729363202237717108367770098145 100=true := by decide +kernel
private theorem rows56501 : batch 56501 124755213791807827181193894321 100=true := by decide +kernel
private theorem rows56601 : batch 56601 753041797243936650791571002939 100=true := by decide +kernel
private theorem rows56701 : batch 56701 879154097216819259820710466145 100=true := by decide +kernel
private theorem rows56801 : batch 56801 124767915634117910511144868915 100=true := by decide +kernel
private theorem rows56901 : batch 56901 260494014928081941242939385017 100=true := by decide +kernel
private theorem rows57001 : batch 57001 127801941056685303873819546403 100=true := by decide +kernel
private theorem rows57101 : batch 57101 125836146953786053829422445363 100=true := by decide +kernel
private theorem rows57201 : batch 57201 925113224558623088751527277619 100=true := by decide +kernel
private theorem rows57301 : batch 57301 767700657803998843631175834161 100=true := by decide +kernel
private theorem rows57401 : batch 57401 67286036493792862105381231409 100=true := by decide +kernel
private theorem rows57501 : batch 57501 879924786976528278452681912499 100=true := by decide +kernel
private theorem rows57601 : batch 57601 756559355669748734407562861369 100=true := by decide +kernel
private theorem rows57701 : batch 57701 699186599936587037834361412997 100=true := by decide +kernel
private theorem rows57801 : batch 57801 253528194500741180898319471795 100=true := by decide +kernel
private theorem rows57901 : batch 57901 283366308598808006672744747825 100=true := by decide +kernel
private theorem rows58001 : batch 58001 203962378156245167116328864179 100=true := by decide +kernel
private theorem rows58101 : batch 58101 301343613583732374979279565979 100=true := by decide +kernel
private theorem rows58201 : batch 58201 292842602847794969835715269419 100=true := by decide +kernel
private theorem rows58301 : batch 58301 283364006166116672968905694647 100=true := by decide +kernel
private theorem rows58401 : batch 58401 889369982888890163522352289331 100=true := by decide +kernel
private theorem rows58501 : batch 58501 722525668963226607558795629395 100=true := by decide +kernel
private theorem rows58601 : batch 58601 285716605448095595700797250353 100=true := by decide +kernel
private theorem rows58701 : batch 58701 267747579843330549150461269651 100=true := by decide +kernel
private theorem rows58801 : batch 58801 771421879947703817619415077329 100=true := by decide +kernel
private theorem rows58901 : batch 58901 124552272312866740573572766001 100=true := by decide +kernel
private theorem rows59001 : batch 59001 781052042059115469890890863771 100=true := by decide +kernel
private theorem rows59101 : batch 59101 768204175188217755309427563321 100=true := by decide +kernel
private theorem rows59201 : batch 59201 285008614140098469147073313076 100=true := by decide +kernel
private theorem rows59301 : batch 59301 280145708816529762975217170611 100=true := by decide +kernel
private theorem rows59401 : batch 59401 759818987774913334370391659315 100=true := by decide +kernel
private theorem rows59501 : batch 59501 995982838709397092691495569847 100=true := by decide +kernel
private theorem rows59601 : batch 59601 246881510161823494317706687153 100=true := by decide +kernel
private theorem rows59701 : batch 59701 768317377599177983959733148473 100=true := by decide +kernel
private theorem rows59801 : batch 59801 681238372923939940625326256561 100=true := by decide +kernel
private theorem rows59901 : batch 59901 299332116149409152559524558235 100=true := by decide +kernel
private theorem rows60001 : batch 60001 758145534425646829133043440441 100=true := by decide +kernel
private theorem rows60101 : batch 60101 126745263742622623365926198068 100=true := by decide +kernel
private theorem rows60201 : batch 60201 220882474709369592289191628185 100=true := by decide +kernel
private theorem rows60301 : batch 60301 125094248982378488500711955043 100=true := by decide +kernel

theorem through60401 : Checked 55001 60401 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows55001)
    (Checked.join (chunk rows55101)
    (chunk rows55201)))
    (Checked.join (chunk rows55301)
    (Checked.join (chunk rows55401)
    (chunk rows55501))))
    (Checked.join (Checked.join (chunk rows55601)
    (Checked.join (chunk rows55701)
    (chunk rows55801)))
    (Checked.join (Checked.join (chunk rows55901)
    (chunk rows56001))
    (Checked.join (chunk rows56101)
    (chunk rows56201)))))
    (Checked.join (Checked.join (Checked.join (chunk rows56301)
    (Checked.join (chunk rows56401)
    (chunk rows56501)))
    (Checked.join (Checked.join (chunk rows56601)
    (chunk rows56701))
    (Checked.join (chunk rows56801)
    (chunk rows56901))))
    (Checked.join (Checked.join (chunk rows57001)
    (Checked.join (chunk rows57101)
    (chunk rows57201)))
    (Checked.join (Checked.join (chunk rows57301)
    (chunk rows57401))
    (Checked.join (chunk rows57501)
    (chunk rows57601))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows57701)
    (Checked.join (chunk rows57801)
    (chunk rows57901)))
    (Checked.join (chunk rows58001)
    (Checked.join (chunk rows58101)
    (chunk rows58201))))
    (Checked.join (Checked.join (chunk rows58301)
    (Checked.join (chunk rows58401)
    (chunk rows58501)))
    (Checked.join (Checked.join (chunk rows58601)
    (chunk rows58701))
    (Checked.join (chunk rows58801)
    (chunk rows58901)))))
    (Checked.join (Checked.join (Checked.join (chunk rows59001)
    (Checked.join (chunk rows59101)
    (chunk rows59201)))
    (Checked.join (Checked.join (chunk rows59301)
    (chunk rows59401))
    (Checked.join (chunk rows59501)
    (chunk rows59601))))
    (Checked.join (Checked.join (chunk rows59701)
    (Checked.join (chunk rows59801)
    (chunk rows59901)))
    (Checked.join (Checked.join (chunk rows60001)
    (chunk rows60101))
    (Checked.join (chunk rows60201)
    (chunk rows60301)))))))

#print axioms through60401
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
