import Three.BeneluxEndsScan

/-! # Checked endpoint choices for 14500 ≤ X < 18200 -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem rows14500 : batch 14500 249608692651491844394322383719 100=true := by decide +kernel
private theorem rows14600 : batch 14600 503347400763384659774226510694 100=true := by decide +kernel
private theorem rows14700 : batch 14700 256609552547988426283081216914 100=true := by decide +kernel
private theorem rows14800 : batch 14800 249583312297354652107966396262 100=true := by decide +kernel
private theorem rows14900 : batch 14900 297858118936905941720154716259 100=true := by decide +kernel
private theorem rows15000 : batch 15000 190456681682250016569388380979 100=true := by decide +kernel
private theorem rows15100 : batch 15100 491600248791355229831047664195 100=true := by decide +kernel
private theorem rows15200 : batch 15200 572694994241366961454169930038 100=true := by decide +kernel
private theorem rows15300 : batch 15300 189993664494171290482724124262 100=true := by decide +kernel
private theorem rows15400 : batch 15400 96059297728113059911649598315 100=true := by decide +kernel
private theorem rows15500 : batch 15500 497394634076245232719463918947 100=true := by decide +kernel
private theorem rows15600 : batch 15600 562999561313342838628155733235 100=true := by decide +kernel
private theorem rows15700 : batch 15700 249723507547774178336327509858 100=true := by decide +kernel
private theorem rows15800 : batch 15800 565239569298370108856088095079 100=true := by decide +kernel
private theorem rows15900 : batch 15900 568647511773219626425665401459 100=true := by decide +kernel
private theorem rows16000 : batch 16000 249708969742562783126149812841 100=true := by decide +kernel
private theorem rows16100 : batch 16100 94823866482683076529846691110 100=true := by decide +kernel
private theorem rows16200 : batch 16200 177090950355337340485373604547 100=true := by decide +kernel
private theorem rows16300 : batch 16300 91108745029983461740227473017 100=true := by decide +kernel
private theorem rows16400 : batch 16400 490963167014740756219252909926 100=true := by decide +kernel
private theorem rows16500 : batch 16500 178016080821504456990537494918 100=true := by decide +kernel
private theorem rows16600 : batch 16600 408253575870725805692944800359 100=true := by decide +kernel
private theorem rows16700 : batch 16700 503308704498858661637842693222 100=true := by decide +kernel
private theorem rows16800 : batch 16800 252972990153201228687899567731 100=true := by decide +kernel
private theorem rows16900 : batch 16900 254535064493862541290118525803 100=true := by decide +kernel
private theorem rows17000 : batch 17000 599915187789164601648782650466 100=true := by decide +kernel
private theorem rows17100 : batch 17100 248021347094851945075945186918 100=true := by decide +kernel
private theorem rows17200 : batch 17200 565955464186917960558661050983 100=true := by decide +kernel
private theorem rows17300 : batch 17300 602381383751224645898317557046 100=true := by decide +kernel
private theorem rows17400 : batch 17400 270227799689284669457582732835 100=true := by decide +kernel
private theorem rows17500 : batch 17500 254592879251595732799659160422 100=true := by decide +kernel
private theorem rows17600 : batch 17600 499638399751381722780377768802 100=true := by decide +kernel
private theorem rows17700 : batch 17700 181096423035091134704582340690 100=true := by decide +kernel
private theorem rows17800 : batch 17800 408021470381177121408707408491 100=true := by decide +kernel
private theorem rows17900 : batch 17900 570191302020158949886251920166 100=true := by decide +kernel
private theorem rows18000 : batch 18000 251135082748319500268872742498 100=true := by decide +kernel
private theorem rows18100 : batch 18100 427267531945656935293947111011 100=true := by decide +kernel

theorem through18200 : Checked 14500 18200 :=
  (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows14500) (chunk rows14600))
    (Checked.join (chunk rows14700) (chunk rows14800)))
    (Checked.join
    (Checked.join (chunk rows14900) (chunk rows15000))
    (Checked.join (chunk rows15100)
    (Checked.join (chunk rows15200) (chunk rows15300)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows15400) (chunk rows15500))
    (Checked.join (chunk rows15600) (chunk rows15700)))
    (Checked.join
    (Checked.join (chunk rows15800) (chunk rows15900))
    (Checked.join (chunk rows16000)
    (Checked.join (chunk rows16100) (chunk rows16200))))))
    (Checked.join
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows16300) (chunk rows16400))
    (Checked.join (chunk rows16500) (chunk rows16600)))
    (Checked.join
    (Checked.join (chunk rows16700) (chunk rows16800))
    (Checked.join (chunk rows16900)
    (Checked.join (chunk rows17000) (chunk rows17100)))))
    (Checked.join
    (Checked.join
    (Checked.join (chunk rows17200) (chunk rows17300))
    (Checked.join (chunk rows17400)
    (Checked.join (chunk rows17500) (chunk rows17600))))
    (Checked.join
    (Checked.join (chunk rows17700) (chunk rows17800))
    (Checked.join (chunk rows17900)
    (Checked.join (chunk rows18000) (chunk rows18100)))))))

#print axioms through18200
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
