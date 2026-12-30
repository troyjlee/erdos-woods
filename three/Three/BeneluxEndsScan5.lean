import Three.BeneluxEndsScan

/-! # Checked endpoint choices for 18200 ≤ X < 21800 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem rows18200 : batch 18200 510775029180638776392887264546 100=true := by decide +kernel
private theorem rows18300 : batch 18300 253843530286500185879251199587 100=true := by decide +kernel
private theorem rows18400 : batch 18400 570559144329946274636451257187 100=true := by decide +kernel
private theorem rows18500 : batch 18500 293516567042373520642549179174 100=true := by decide +kernel
private theorem rows18600 : batch 18600 192019063914110319246625158098 100=true := by decide +kernel
private theorem rows18700 : batch 18700 253240242370650268570417967715 100=true := by decide +kernel
private theorem rows18800 : batch 18800 619916866336929212354618669158 100=true := by decide +kernel
private theorem rows18900 : batch 18900 568357674851732753607630628390 100=true := by decide +kernel
private theorem rows19000 : batch 19000 565857645102813666126221947715 100=true := by decide +kernel
private theorem rows19100 : batch 19100 598663951319021362221988343091 100=true := by decide +kernel
private theorem rows19200 : batch 19200 248018174388597781081027454662 100=true := by decide +kernel
private theorem rows19300 : batch 19300 566457243962230397476543062883 100=true := by decide +kernel
private theorem rows19400 : batch 19400 293215515515940480064678998118 100=true := by decide +kernel
private theorem rows19500 : batch 19500 268137415239974240675847956083 100=true := by decide +kernel
private theorem rows19600 : batch 19600 94822606210570092582591191911 100=true := by decide +kernel
private theorem rows19700 : batch 19700 254531109502778585689531560310 100=true := by decide +kernel
private theorem rows19800 : batch 19800 240593703410502619211212534899 100=true := by decide +kernel
private theorem rows19900 : batch 19900 725169861264801325258507761259 100=true := by decide +kernel
private theorem rows20000 : batch 20000 543227427683403723062182833462 100=true := by decide +kernel
private theorem rows20100 : batch 20100 568029150884434019889085362787 100=true := by decide +kernel
private theorem rows20200 : batch 20200 248446827870142620616706451305 100=true := by decide +kernel
private theorem rows20300 : batch 20300 362525891464651285210139422182 100=true := by decide +kernel
private theorem rows20400 : batch 20400 505819635696559023154155431106 100=true := by decide +kernel
private theorem rows20500 : batch 20500 569959425327749801698160745078 100=true := by decide +kernel
private theorem rows20600 : batch 20600 253598044779406397558632951398 100=true := by decide +kernel
private theorem rows20700 : batch 20700 191018073232824177216188409538 100=true := by decide +kernel
private theorem rows20800 : batch 20800 91112475736472722724445696614 100=true := by decide +kernel
private theorem rows20900 : batch 20900 249564842826100538466664398118 100=true := by decide +kernel
private theorem rows21000 : batch 21000 195965908586955804646461089315 100=true := by decide +kernel
private theorem rows21100 : batch 21100 249070690266143037793601042019 100=true := by decide +kernel
private theorem rows21200 : batch 21200 540485585935217370245425687667 100=true := by decide +kernel
private theorem rows21300 : batch 21300 251579966551764543988528395030 100=true := by decide +kernel
private theorem rows21400 : batch 21400 487268673482635260787694170699 100=true := by decide +kernel
private theorem rows21500 : batch 21500 617231832577514597842817329510 100=true := by decide +kernel
private theorem rows21600 : batch 21600 189528378708928076095039940386 100=true := by decide +kernel
private theorem rows21700 : batch 21700 426609868930078918542897878883 100=true := by decide +kernel

theorem through21800 : Checked 18200 21800 :=
  (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows18200) (chunk rows18300))
    (Checked.join (chunk rows18400) (chunk rows18500)))
    (Checked.join
    (Checked.join (chunk rows18600) (chunk rows18700))
    (Checked.join (chunk rows18800)
    (Checked.join (chunk rows18900) (chunk rows19000)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows19100) (chunk rows19200))
    (Checked.join (chunk rows19300) (chunk rows19400)))
    (Checked.join
    (Checked.join (chunk rows19500) (chunk rows19600))
    (Checked.join (chunk rows19700)
    (Checked.join (chunk rows19800) (chunk rows19900))))))
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows20000) (chunk rows20100))
    (Checked.join (chunk rows20200) (chunk rows20300)))
    (Checked.join
    (Checked.join (chunk rows20400) (chunk rows20500))
    (Checked.join (chunk rows20600)
    (Checked.join (chunk rows20700) (chunk rows20800)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows20900) (chunk rows21000))
    (Checked.join (chunk rows21100) (chunk rows21200)))
    (Checked.join
    (Checked.join (chunk rows21300) (chunk rows21400))
    (Checked.join (chunk rows21500)
    (Checked.join (chunk rows21600) (chunk rows21700)))))))

#print axioms through21800
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
