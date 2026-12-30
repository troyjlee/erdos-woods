import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 44201 ≤ X < 49601, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows44201 : batch 44201 760831631625337574290920026929 100=true := by decide +kernel
private theorem rows44301 : batch 44301 936406868533042637526875577753 100=true := by decide +kernel
private theorem rows44401 : batch 44401 758764955781350652352161422137 100=true := by decide +kernel
private theorem rows44501 : batch 44501 918620675792657275576374204769 100=true := by decide +kernel
private theorem rows44601 : batch 44601 289435097176208007356334322489 100=true := by decide +kernel
private theorem rows44701 : batch 44701 767816712185282723609081647769 100=true := by decide +kernel
private theorem rows44801 : batch 44801 285095163758392699641486633399 100=true := by decide +kernel
private theorem rows44901 : batch 44901 889217648931488513107160567987 100=true := by decide +kernel
private theorem rows45001 : batch 45001 127685655318877969611962652969 100=true := by decide +kernel
private theorem rows45101 : batch 45101 45539298739806820675081194801 100=true := by decide +kernel
private theorem rows45201 : batch 45201 879422933859430016174544598683 100=true := by decide +kernel
private theorem rows45301 : batch 45301 761549640884161477475405173555 100=true := by decide +kernel
private theorem rows45401 : batch 45401 124840615282622888459799465782 100=true := by decide +kernel
private theorem rows45501 : batch 45501 304902214237557421913964491923 100=true := by decide +kernel
private theorem rows45601 : batch 45601 120730102794312104473693199217 100=true := by decide +kernel
private theorem rows45701 : batch 45701 44828456110806617775819918643 100=true := by decide +kernel
private theorem rows45801 : batch 45801 760471279571730592842420690235 100=true := by decide +kernel
private theorem rows45901 : batch 45901 716983950573516325155925332761 100=true := by decide +kernel
private theorem rows46001 : batch 46001 283241183328500723711550831920 100=true := by decide +kernel
private theorem rows46101 : batch 46101 257242003854849833735415895699 100=true := by decide +kernel
private theorem rows46201 : batch 46201 760589904880661419215297942467 100=true := by decide +kernel
private theorem rows46301 : batch 46301 523437946378124124494275139889 100=true := by decide +kernel
private theorem rows46401 : batch 46401 297634028839865005179667691161 100=true := by decide +kernel
private theorem rows46501 : batch 46501 728433084985412194044550026019 100=true := by decide +kernel
private theorem rows46601 : batch 46601 759622767790957018271448201649 100=true := by decide +kernel
private theorem rows46701 : batch 46701 933892896324564719857986778739 100=true := by decide +kernel
private theorem rows46801 : batch 46801 769064852462438309844082594403 100=true := by decide +kernel
private theorem rows46901 : batch 46901 681819286129859140675899164977 100=true := by decide +kernel
private theorem rows47001 : batch 47001 245488233457080187976695781809 100=true := by decide +kernel
private theorem rows47101 : batch 47101 246535908021012206402709721691 100=true := by decide +kernel
private theorem rows47201 : batch 47201 780873226442256652740459074355 100=true := by decide +kernel
private theorem rows47301 : batch 47301 887958062708500636398968224979 100=true := by decide +kernel
private theorem rows47401 : batch 47401 758735414388329106582679885881 100=true := by decide +kernel
private theorem rows47501 : batch 47501 283306446583025660465084209972 100=true := by decide +kernel
private theorem rows47601 : batch 47601 256622998858091661272253301915 100=true := by decide +kernel
private theorem rows47701 : batch 47701 759692732738959261219302183473 100=true := by decide +kernel
private theorem rows47801 : batch 47801 226274181006391815167899010355 100=true := by decide +kernel
private theorem rows47901 : batch 47901 285255235889250119294787883955 100=true := by decide +kernel
private theorem rows48001 : batch 48001 254574663505104014363107824451 100=true := by decide +kernel
private theorem rows48101 : batch 48101 681238370567259912200361556403 100=true := by decide +kernel
private theorem rows48201 : batch 48201 200456340539566533608215360313 100=true := by decide +kernel
private theorem rows48301 : batch 48301 768165411587631065918122087305 100=true := by decide +kernel
private theorem rows48401 : batch 48401 124791620730387718362149001525 100=true := by decide +kernel
private theorem rows48501 : batch 48501 182503349251631935648018667161 100=true := by decide +kernel
private theorem rows48601 : batch 48601 720852590361858608719627260699 100=true := by decide +kernel
private theorem rows48701 : batch 48701 285472357473197237311874083121 100=true := by decide +kernel
private theorem rows48801 : batch 48801 938846470755879384598917520529 100=true := by decide +kernel
private theorem rows48901 : batch 48901 278760432299338313393650637411 100=true := by decide +kernel
private theorem rows49001 : batch 49001 124279623096595696943635869107 100=true := by decide +kernel
private theorem rows49101 : batch 49101 245638734392021990557571715251 100=true := by decide +kernel
private theorem rows49201 : batch 49201 130787761213431502757298345577 100=true := by decide +kernel
private theorem rows49301 : batch 49301 283083527125193255435795405109 100=true := by decide +kernel
private theorem rows49401 : batch 49401 281497901968195649619772421299 100=true := by decide +kernel
private theorem rows49501 : batch 49501 759228503328364777743959890265 100=true := by decide +kernel

theorem through49601 : Checked 44201 49601 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows44201)
    (Checked.join (chunk rows44301)
    (chunk rows44401)))
    (Checked.join (chunk rows44501)
    (Checked.join (chunk rows44601)
    (chunk rows44701))))
    (Checked.join (Checked.join (chunk rows44801)
    (Checked.join (chunk rows44901)
    (chunk rows45001)))
    (Checked.join (Checked.join (chunk rows45101)
    (chunk rows45201))
    (Checked.join (chunk rows45301)
    (chunk rows45401)))))
    (Checked.join (Checked.join (Checked.join (chunk rows45501)
    (Checked.join (chunk rows45601)
    (chunk rows45701)))
    (Checked.join (Checked.join (chunk rows45801)
    (chunk rows45901))
    (Checked.join (chunk rows46001)
    (chunk rows46101))))
    (Checked.join (Checked.join (chunk rows46201)
    (Checked.join (chunk rows46301)
    (chunk rows46401)))
    (Checked.join (Checked.join (chunk rows46501)
    (chunk rows46601))
    (Checked.join (chunk rows46701)
    (chunk rows46801))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows46901)
    (Checked.join (chunk rows47001)
    (chunk rows47101)))
    (Checked.join (chunk rows47201)
    (Checked.join (chunk rows47301)
    (chunk rows47401))))
    (Checked.join (Checked.join (chunk rows47501)
    (Checked.join (chunk rows47601)
    (chunk rows47701)))
    (Checked.join (Checked.join (chunk rows47801)
    (chunk rows47901))
    (Checked.join (chunk rows48001)
    (chunk rows48101)))))
    (Checked.join (Checked.join (Checked.join (chunk rows48201)
    (Checked.join (chunk rows48301)
    (chunk rows48401)))
    (Checked.join (Checked.join (chunk rows48501)
    (chunk rows48601))
    (Checked.join (chunk rows48701)
    (chunk rows48801))))
    (Checked.join (Checked.join (chunk rows48901)
    (Checked.join (chunk rows49001)
    (chunk rows49101)))
    (Checked.join (Checked.join (chunk rows49201)
    (chunk rows49301))
    (Checked.join (chunk rows49401)
    (chunk rows49501)))))))

#print axioms through49601
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
