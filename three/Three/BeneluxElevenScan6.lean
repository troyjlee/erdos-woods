import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 28001 ≤ X < 33401, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows28001 : batch 28001 45641415160192992292893836069 100=true := by decide +kernel
private theorem rows28101 : batch 28101 882560096213738574842395431155 100=true := by decide +kernel
private theorem rows28201 : batch 28201 127685579532797004396050486937 100=true := by decide +kernel
private theorem rows28301 : batch 28301 918981403198875836632490296625 100=true := by decide +kernel
private theorem rows28401 : batch 28401 247188580087305460394476385715 100=true := by decide +kernel
private theorem rows28501 : batch 28501 125993310295943147319811676953 100=true := by decide +kernel
private theorem rows28601 : batch 28601 127269938881112669547037702455 100=true := by decide +kernel
private theorem rows28701 : batch 28701 206021036417463393822644057747 100=true := by decide +kernel
private theorem rows28801 : batch 28801 721780968239590114067465476915 100=true := by decide +kernel
private theorem rows28901 : batch 28901 283085982901472114635553077681 100=true := by decide +kernel
private theorem rows29001 : batch 29001 937025838395961617535735535001 100=true := by decide +kernel
private theorem rows29101 : batch 29101 888407216318088646947580779337 100=true := by decide +kernel
private theorem rows29201 : batch 29201 681848199962312325166823749937 100=true := by decide +kernel
private theorem rows29301 : batch 29301 272723511396925968557773788979 100=true := by decide +kernel
private theorem rows29401 : batch 29401 926350335426565410134804255433 100=true := by decide +kernel
private theorem rows29501 : batch 29501 285724312238931289727399213365 100=true := by decide +kernel
private theorem rows29601 : batch 29601 904072937999582415131827050163 100=true := by decide +kernel
private theorem rows29701 : batch 29701 757833326645998127491233454387 100=true := by decide +kernel
private theorem rows29801 : batch 29801 758491170722362477007615531443 100=true := by decide +kernel
private theorem rows29901 : batch 29901 879449529782497213457066735257 100=true := by decide +kernel
private theorem rows30001 : batch 30001 759073911625559886154130232113 100=true := by decide +kernel
private theorem rows30101 : batch 30101 681313989385946126400873482643 100=true := by decide +kernel
private theorem rows30201 : batch 30201 142894092601629196741402898995 100=true := by decide +kernel
private theorem rows30301 : batch 30301 253065847661544022410095990841 100=true := by decide +kernel
private theorem rows30401 : batch 30401 362623464997454879298537244979 100=true := by decide +kernel
private theorem rows30501 : batch 30501 246419105969250437476059284665 100=true := by decide +kernel
private theorem rows30601 : batch 30601 759073779796347110914096468761 100=true := by decide +kernel
private theorem rows30701 : batch 30701 808125342140095649534807972662 100=true := by decide +kernel
private theorem rows30801 : batch 30801 775938880979577684444052556947 100=true := by decide +kernel
private theorem rows30901 : batch 30901 246218413889260134146117833443 100=true := by decide +kernel
private theorem rows31001 : batch 31001 283189935176573183323005980593 100=true := by decide +kernel
private theorem rows31101 : batch 31101 126794070435040405788570522939 100=true := by decide +kernel
private theorem rows31201 : batch 31201 253847340072739788663379071793 100=true := by decide +kernel
private theorem rows31301 : batch 31301 124796473549948264295525742899 100=true := by decide +kernel
private theorem rows31401 : batch 31401 130511527953807700506611128211 100=true := by decide +kernel
private theorem rows31501 : batch 31501 762013947212429522708070437459 100=true := by decide +kernel
private theorem rows31601 : batch 31601 285729133777986129474371139893 100=true := by decide +kernel
private theorem rows31701 : batch 31701 262350933518629084324567922321 100=true := by decide +kernel
private theorem rows31801 : batch 31801 718686951018732403297632228099 100=true := by decide +kernel
private theorem rows31901 : batch 31901 917189885521831587945120899367 100=true := by decide +kernel
private theorem rows32001 : batch 32001 285252816856866402481713814707 100=true := by decide +kernel
private theorem rows32101 : batch 32101 293685754762505195332700314137 100=true := by decide +kernel
private theorem rows32201 : batch 32201 127268101728373471222989179315 100=true := by decide +kernel
private theorem rows32301 : batch 32301 761701361518967212272321665203 100=true := by decide +kernel
private theorem rows32401 : batch 32401 754702438280678607087627080265 100=true := by decide +kernel
private theorem rows32501 : batch 32501 919541834763741577591475909427 100=true := by decide +kernel
private theorem rows32601 : batch 32601 245496083976523982082498203859 100=true := by decide +kernel
private theorem rows32701 : batch 32701 759383396663483836932463827249 100=true := by decide +kernel
private theorem rows32801 : batch 32801 125778536441690239843721392948 100=true := by decide +kernel
private theorem rows32901 : batch 32901 260338790674922776141784789403 100=true := by decide +kernel
private theorem rows33001 : batch 33001 730137592463416602499049167281 100=true := by decide +kernel
private theorem rows33101 : batch 33101 283209283134049201760507206963 100=true := by decide +kernel
private theorem rows33201 : batch 33201 750560659518325424212732909107 100=true := by decide +kernel
private theorem rows33301 : batch 33301 878542230484495386906266735433 100=true := by decide +kernel

theorem through33401 : Checked 28001 33401 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows28001)
    (Checked.join (chunk rows28101)
    (chunk rows28201)))
    (Checked.join (chunk rows28301)
    (Checked.join (chunk rows28401)
    (chunk rows28501))))
    (Checked.join (Checked.join (chunk rows28601)
    (Checked.join (chunk rows28701)
    (chunk rows28801)))
    (Checked.join (Checked.join (chunk rows28901)
    (chunk rows29001))
    (Checked.join (chunk rows29101)
    (chunk rows29201)))))
    (Checked.join (Checked.join (Checked.join (chunk rows29301)
    (Checked.join (chunk rows29401)
    (chunk rows29501)))
    (Checked.join (Checked.join (chunk rows29601)
    (chunk rows29701))
    (Checked.join (chunk rows29801)
    (chunk rows29901))))
    (Checked.join (Checked.join (chunk rows30001)
    (Checked.join (chunk rows30101)
    (chunk rows30201)))
    (Checked.join (Checked.join (chunk rows30301)
    (chunk rows30401))
    (Checked.join (chunk rows30501)
    (chunk rows30601))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows30701)
    (Checked.join (chunk rows30801)
    (chunk rows30901)))
    (Checked.join (chunk rows31001)
    (Checked.join (chunk rows31101)
    (chunk rows31201))))
    (Checked.join (Checked.join (chunk rows31301)
    (Checked.join (chunk rows31401)
    (chunk rows31501)))
    (Checked.join (Checked.join (chunk rows31601)
    (chunk rows31701))
    (Checked.join (chunk rows31801)
    (chunk rows31901)))))
    (Checked.join (Checked.join (Checked.join (chunk rows32001)
    (Checked.join (chunk rows32101)
    (chunk rows32201)))
    (Checked.join (Checked.join (chunk rows32301)
    (chunk rows32401))
    (Checked.join (chunk rows32501)
    (chunk rows32601))))
    (Checked.join (Checked.join (chunk rows32701)
    (Checked.join (chunk rows32801)
    (chunk rows32901)))
    (Checked.join (Checked.join (chunk rows33001)
    (chunk rows33101))
    (Checked.join (chunk rows33201)
    (chunk rows33301)))))))

#print axioms through33401
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
