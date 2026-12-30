import Three.BeneluxElevenScan

/-! # Checked endpoint choices for 60401 ≤ X < 65536, excluding 1023 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

private theorem rows60401 : batch 60401 126970726196676217835359508787 100=true := by decide +kernel
private theorem rows60501 : batch 60501 728437779665682779748660122011 100=true := by decide +kernel
private theorem rows60601 : batch 60601 246528049993466227265247483489 100=true := by decide +kernel
private theorem rows60701 : batch 60701 126602606958752707662425832883 100=true := by decide +kernel
private theorem rows60801 : batch 60801 277668023345974148434840073019 100=true := by decide +kernel
private theorem rows60901 : batch 60901 918118379863720356140230679449 100=true := by decide +kernel
private theorem rows61001 : batch 61001 283364487270464760742200161073 100=true := by decide +kernel
private theorem rows61101 : batch 61101 152650133216959401690708678203 100=true := by decide +kernel
private theorem rows61201 : batch 61201 758454715200368024062770713369 100=true := by decide +kernel
private theorem rows61301 : batch 61301 203961737687318357131138326963 100=true := by decide +kernel
private theorem rows61401 : batch 61401 935016602355668958066429762707 100=true := by decide +kernel
private theorem rows61501 : batch 61501 289585907766376272471935652717 100=true := by decide +kernel
private theorem rows61601 : batch 61601 995654009728920304930527070643 100=true := by decide +kernel
private theorem rows61701 : batch 61701 762326527283235544934378485939 100=true := by decide +kernel
private theorem rows61801 : batch 61801 254659284844615096660489640505 100=true := by decide +kernel
private theorem rows61901 : batch 61901 877449507374829194997696928179 100=true := by decide +kernel
private theorem rows62001 : batch 62001 305057599876113699400593282707 100=true := by decide +kernel
private theorem rows62101 : batch 62101 916263282644630002168652798811 100=true := by decide +kernel
private theorem rows62201 : batch 62201 134656946542369008826023352629 100=true := by decide +kernel
private theorem rows62301 : batch 62301 889212934985996760224103634579 100=true := by decide +kernel
private theorem rows62401 : batch 62401 760582427012732308895324281641 100=true := by decide +kernel
private theorem rows62501 : batch 62501 144313948242490841561346305072 100=true := by decide +kernel
private theorem rows62601 : batch 62601 768518494176575143924989008307 100=true := by decide +kernel
private theorem rows62701 : batch 62701 759538141834120023068407730569 100=true := by decide +kernel
private theorem rows62801 : batch 62801 64867472512788329454007191985 100=true := by decide +kernel
private theorem rows62901 : batch 62901 879287530478700833748603713075 100=true := by decide +kernel
private theorem rows63001 : batch 63001 762014021054344807737028385041 100=true := by decide +kernel
private theorem rows63101 : batch 63101 126912095622168886717508065587 100=true := by decide +kernel
private theorem rows63201 : batch 63201 270240384154799742784689084121 100=true := by decide +kernel
private theorem rows63301 : batch 63301 768049130166497523985383265171 100=true := by decide +kernel
private theorem rows63401 : batch 63401 205570057656823696779491133873 100=true := by decide +kernel
private theorem rows63501 : batch 63501 285095053188139131885829307449 100=true := by decide +kernel
private theorem rows63601 : batch 63601 768936800996065681243387302717 100=true := by decide +kernel
private theorem rows63701 : batch 63701 205838366723050316608641917363 100=true := by decide +kernel
private theorem rows63801 : batch 63801 874513484187425908745410523315 100=true := by decide +kernel
private theorem rows63901 : batch 63901 768938604559513740955855560249 100=true := by decide +kernel
private theorem rows64001 : batch 64001 283006742627247947762648734003 100=true := by decide +kernel
private theorem rows64101 : batch 64101 243005694433634379041009644955 100=true := by decide +kernel
private theorem rows64201 : batch 64201 912887886216275477012369937347 100=true := by decide +kernel
private theorem rows64301 : batch 64301 285463283584352804738159578533 100=true := by decide +kernel
private theorem rows64401 : batch 64401 295155847786568091160203076787 100=true := by decide +kernel
private theorem rows64501 : batch 64501 728908567589588688353365170673 100=true := by decide +kernel
private theorem rows64601 : batch 64601 47565456490362402622364388533 100=true := by decide +kernel
private theorem rows64701 : batch 64701 126489435148563488990921598139 100=true := by decide +kernel
private theorem rows64801 : batch 64801 888291005698047115286425932659 100=true := by decide +kernel
private theorem rows64901 : batch 64901 679382142442377861978010118577 100=true := by decide +kernel
private theorem rows65001 : batch 65001 288927949578230690803914847891 100=true := by decide +kernel
private theorem rows65101 : batch 65101 761975561456644652484588180369 100=true := by decide +kernel
private theorem rows65201 : batch 65201 919597513682653767746490309555 100=true := by decide +kernel
private theorem rows65301 : batch 65301 780271642181415053320940369081 100=true := by decide +kernel
private theorem rows65401 : batch 65401 768977358413452514402355091769 100=true := by decide +kernel
private theorem rows65501 : batch 65501 22482762033 35=true := by decide +kernel

theorem through65536 : Checked 60401 65536 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows60401)
    (Checked.join (chunk rows60501)
    (chunk rows60601)))
    (Checked.join (chunk rows60701)
    (Checked.join (chunk rows60801)
    (chunk rows60901))))
    (Checked.join (Checked.join (chunk rows61001)
    (Checked.join (chunk rows61101)
    (chunk rows61201)))
    (Checked.join (Checked.join (chunk rows61301)
    (chunk rows61401))
    (Checked.join (chunk rows61501)
    (chunk rows61601)))))
    (Checked.join (Checked.join (Checked.join (chunk rows61701)
    (Checked.join (chunk rows61801)
    (chunk rows61901)))
    (Checked.join (chunk rows62001)
    (Checked.join (chunk rows62101)
    (chunk rows62201))))
    (Checked.join (Checked.join (chunk rows62301)
    (Checked.join (chunk rows62401)
    (chunk rows62501)))
    (Checked.join (Checked.join (chunk rows62601)
    (chunk rows62701))
    (Checked.join (chunk rows62801)
    (chunk rows62901))))))
    (Checked.join (Checked.join (Checked.join (Checked.join (chunk rows63001)
    (Checked.join (chunk rows63101)
    (chunk rows63201)))
    (Checked.join (chunk rows63301)
    (Checked.join (chunk rows63401)
    (chunk rows63501))))
    (Checked.join (Checked.join (chunk rows63601)
    (Checked.join (chunk rows63701)
    (chunk rows63801)))
    (Checked.join (Checked.join (chunk rows63901)
    (chunk rows64001))
    (Checked.join (chunk rows64101)
    (chunk rows64201)))))
    (Checked.join (Checked.join (Checked.join (chunk rows64301)
    (Checked.join (chunk rows64401)
    (chunk rows64501)))
    (Checked.join (chunk rows64601)
    (Checked.join (chunk rows64701)
    (chunk rows64801))))
    (Checked.join (Checked.join (chunk rows64901)
    (Checked.join (chunk rows65001)
    (chunk rows65101)))
    (Checked.join (Checked.join (chunk rows65201)
    (chunk rows65301))
    (Checked.join (chunk rows65401)
    (chunk rows65501)))))))

#print axioms through65536
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
