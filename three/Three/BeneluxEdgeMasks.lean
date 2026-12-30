import Three.BeneluxEdgeQuadratic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.GCongr

/-!
# Fast modular prefilters for the signed seventh-power quadratics

Each mask has bit i set for every square i modulo its modulus m.
The short kernel proofs below check this directly for all m inputs.
The product of the five moduli is used for evaluating both integer
discriminants with natural-number operations. A negative term is
represented by multiplying by one less than the product.

The fallback remains the exact discriminant check. The prefilters
are proved to preserve its answer on every input.
-/

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000
namespace ErdosWoods.Three.Benelux.Dividing.Edge

def modulus : ℕ := 2928046583754721
private def bit (m b x : ℕ) := Nat.beq ((b >>> (x%m))%2) 1
private def mask0 : ℕ := 0x440021010190028040102040006c10208004000082120100c804a020600001182a00400000810440024080004068011400b0040640022103008808813402801100080600090400200200018001046020012100100c41420b0000800820003000d000010008801d02242200910808444060182014008c004002050004010200008400c83141080c080200260210d00240006000001064001008104400a01501800080404232012008048014400a0110000360011000802004009a084040010003900080c0102002004808820412000182000100a8058020420011101804480401a304500ac040100048000c0020000c400a030600800880a422001108180600440020800680014001044068012010308c00402301000108208074029010000020001900002202500a2045006010213
private def mask1 : ℕ := 0x8c58019a08532150242bc10451808926052242084016100870211a680305802020a10415c280ac80131b0a6220144c2809807810253
private def mask2 : ℕ := 0x204038620200e624020129c80021cb00094632241a034000711e881088340820c4224043281224014081490e008b82180416201002620801169c90483ca120446330022830e08151cd400a825a001c439120328e080014144890e220012114122201a89060874089c80a205a121102b3
private def mask3 : ℕ := 0x1218211013309000a019968802840c9c42052204621180b1071089415800806860894001d2705620069b302100705d94000020ac8c021414456201680a2f108205013080404a838020c0244001161012a000f018030043248c14003936440210089b27000a0c493080300603c00152021a20008900c1007054808043202810423d1405a011a88a0a100c4d4100000a6e838021033658011a8392e000a44185804006a0a4423823406211881128108e4c0850045a66014002433202210613
private def mask4 : ℕ := 0x100068990458000819329a580301a25129100421406862000d00498441c0120991882a04251221034708221600a0ba10d0441d0f70010881228e50431030750860020204a849a00140c100b5801a0c8120a1040518265200086a144a841c105008180320200049101478424122040db004a040c0732105000814e50210050388a68420082310da00081642831800806c114b102028c82802080311002401d0862124883a200506810447c0028400a8eb84100005135208480202a6120010641d4a6c200889380ca84151b2213580022264223101054480d420c01a8492800d04301b00038308422200243c0044600c0f3801a84110962801003234253
private def likely (x : ℕ) :=
  bit 2431 mask0 x &&
  bit 437 mask1 x &&
  bit 899 mask2 x &&
  bit 1517 mask3 x &&
  bit 2021 mask4 x

private theorem square_bit {n m b : ℕ} {r : ℤ} (h : (n:ℤ) ≡ r*r [ZMOD modulus])
    (mp : 0<m) (div : (m:ℤ) ∣ modulus)
    (ok : ∀ i : Fin m, bit m b (i.val*i.val) = true) : bit m b n = true := by
  have hp : 0 < (m:ℤ) := by exact_mod_cast mp
  have hn := Int.emod_nonneg r hp.ne'
  have hu := Int.emod_lt_of_pos r hp
  let i : Fin m := ⟨(r%m).toNat,by omega⟩
  have e : r ≡ i.val [ZMOD (m:ℤ)] := by
    change r % m = ((r%m).toNat:ℤ) % m
    rw [Int.toNat_of_nonneg hn,Int.emod_emod]
  have eq : n%m = (i.val*i.val)%m := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_mod,Int.natCast_mod,Int.natCast_mul]
    exact (h.of_dvd div).trans (e.mul e)
  unfold bit
  rw [eq]
  exact ok i

private theorem square_likely {n : ℕ} {r : ℤ} (h : (n:ℤ) ≡ r*r [ZMOD modulus]) :
    likely n = true := by
  simp only [likely,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩ <;>
    exact square_bit h (by decide) (by decide) (by decide +kernel)

def rev (x : ℕ) := (modulus-1)*x

theorem rev_eq (x : ℕ) : (rev x : ℤ) ≡ -(x:ℤ) [ZMOD modulus] := by
  rw [rev,Int.natCast_mul,Int.natCast_sub (by decide : 1≤modulus), Int.natCast_one]
  exact Int.modEq_iff_dvd.mpr ⟨-(x:ℤ),by ring⟩

private def fdMask (f d : ℕ) :=
  let a := (f+552)*f+49488
  let b := ((2*f+120)*f+5120)*f+3396096
  let c := (((f+576)*f+99008)*f+5527296)*f+202549248
  likely (3969*(((a+rev (16*d))*d+b)*d+c))

private def tgMask (t g : ℕ) :=
  let a := t*t+rev (260*t)+15876
  let b := (260*t+rev 61968)*t*t+3616784*t+rev 1028096
  let c := (((15876*t+rev 3547152)*t+196839440)*t+177709056)*t+rev 3646963712
  likely ((a*g+b)*g+c)

def maskedFD (f d : ℕ) (F D : ℤ) := !fdMask f d || checkFD F D
def maskedTG (t g : ℕ) (T G : ℤ) := !tgMask t g || checkTG T G

theorem maskedFD_eq {f d : ℕ} {F D : ℤ}
    (hf : (f:ℤ) ≡ F [ZMOD modulus]) (hd : (d:ℤ) ≡ D [ZMOD modulus]) :
    maskedFD f d F D = checkFD F D := by
  unfold maskedFD
  cases h : checkFD F D
  · obtain ⟨r,hr⟩ := fd_square h
    have e : fdMask f d = true := by
      apply square_likely (r:=r)
      rw [←hr,sub_eq_add_neg]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      have hm := rev_eq (16*d)
      rw [Nat.cast_mul,Nat.cast_ofNat] at hm
      have hmd := hm.trans ((Int.ModEq.refl 16).mul hd).neg
      gcongr
    rw [e]
    rfl
  rw [Bool.or_true]

theorem maskedTG_eq {t g : ℕ} {T G : ℤ}
    (ht : (t:ℤ) ≡ T [ZMOD modulus]) (hg : (g:ℤ) ≡ G [ZMOD modulus]) :
    maskedTG t g T G = checkTG T G := by
  unfold maskedTG
  cases h : checkTG T G
  · obtain ⟨r,hr⟩ := tg_square h
    have e : tgMask t g = true := by
      apply square_likely (r:=r)
      have h1 := rev_eq (260*t)
      rw [Nat.cast_mul,Nat.cast_ofNat] at h1
      have h2 := h1.trans ((Int.ModEq.refl 260).mul ht).neg
      have b := rev_eq 61968
      have c := rev_eq 1028096
      have d := rev_eq 3547152
      have j := rev_eq 3646963712
      simp only [Nat.cast_ofNat] at b c d j
      trans ((T*T+ -(260*T)+15876)*G+
        ((260*T+ -61968)*T*T+3616784*T+ -1028096))*G+
        ((((15876*T+ -3547152)*T+196839440)*T+177709056)*T+ -3646963712)
      · simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
        gcongr
      rw [←hr]
      convert Int.ModEq.refl _ using 1
      ring
    rw [e]
    rfl
  rw [Bool.or_true]

end ErdosWoods.Three.Benelux.Dividing.Edge
