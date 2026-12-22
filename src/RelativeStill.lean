import RelativeForm

/-!
# One full unit from a preceding row at zero weight

Evaluate the oriented marked pair in the completion. Both twelfth
roots and the oriented ratio are integral there. Thus the actual
kernel equation at the earlier stage yields a congruence modulo p.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Selected Relative Descent
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  (v : FinPlace E)
open Local Haar
variable {s : Size} {u : ℝ} {x : Slot} {b c : Bool} {i n : ℕ} {w : Shift}
  (P : Prism v.resPrime r.coeff) (T : ShiftAt q v.resPrime u)
  {a d : P.R}

theorem form_still (hz : rate q v.resPrime.val = 0) (i : ℕ) (b : Bool) (x : Slot)
    (a d : P.R) :
    let j := r.indexAt v i b
    r.form v P T i b x a d =
      applyRow (x.markRow (r.localU v:ℂ_[v.resPrime]) (r.localZ v) ((r.localZ v)⁻¹:PadicAlgCl _))
        (P.ev j a) (P.ev j d) := by
  dsimp only [form,weighted,axisA,axisB]
  rw [T.still_shift _ hz,r.localFrame_zero v b hz,FlagBasis.along_identity,
    FlagBasis.across_identity,r.embedded_eq]
  simp [Slot.markRow,row,applyRow,splitRow,PadicComplex.coe_eq,Slot.map_direct,
    Slot.map_reversed,inv_pow]

theorem form_still_low (hz : rate q v.resPrime.val = 0) (n : ℕ) (c : Bool) (a d : P.R) :
    let j := r.indexAt v n c
    r.form v P T n c ⟨power c,0⟩ a d =
      applyRow (initialRow (power c) (r.localU v:ℂ_[v.resPrime]) (r.localZ v)
        ((r.localZ v)⁻¹:PadicAlgCl _)) (P.ev j a) (P.ev j d) := by
  dsimp only [form,weighted,axisA,axisB]
  rw [T.still_shift _ hz,r.localFrame_zero v c hz,FlagBasis.along_identity,
    FlagBasis.across_identity,r.embedded_first]
  simp [initialRow,row,applyRow,splitRow,PadicComplex.coe_eq,inv_pow]

theorem form_zero_share (hq : q.Primitive) (hz : rate q v.resPrime.val = 0)
    (h : w.Valid x) (hp : w.p = v.resPrime.val) (hb : x.k = power b)
    (hc : w.low = power c) (low : r.form v P T n c ⟨power c,0⟩ a d = 0) :
    VBound v.resPrime.val (r.form v P T (n+w.step) b x a d) 1 := by
  let t : OC v.resPrime := ⟨(r.localU v:ℂ_[v.resPrime]),by
    have h₁ := (r.localU_integral v hq).coe
    rwa [VBound,neg_zero,rpow_zero] at h₁⟩
  have h₁ := (r.localZ_jet v).val
  let z : OC v.resPrime := ⟨(r.localZ v:ℂ_[v.resPrime]),norm_le h₁.coe le_rfl⟩
  let l : OC v.resPrime := ⟨((r.localZ v)⁻¹:PadicAlgCl _),
    norm_le h₁.inv.coe (by simp)⟩
  have he : z^12 = 1 := by
    apply Subtype.ext
    change (r.localZ v:ℂ_[v.resPrime])^12 = 1
    rw [PadicComplex.coe_eq,← map_pow,r.localZ_pow,map_one]
  have hi : l^12 = 1 := by
    apply Subtype.ext
    change (((r.localZ v)⁻¹:PadicAlgCl _):ℂ_[v.resPrime])^12 = 1
    rw [PadicComplex.coe_eq,← map_pow,inv_pow,r.localZ_pow,inv_one,map_one]
  have hl : z*l = 1 := by
    apply Subtype.ext
    change (r.localZ v:ℂ_[v.resPrime]) * (((r.localZ v)⁻¹:PadicAlgCl _):ℂ_[v.resPrime]) = 1
    rw [PadicComplex.coe_eq,PadicComplex.coe_eq,← map_mul,mul_inv_cancel₀ h₁.ne,map_one]
  rw [r.form_still_low v P T hz] at low
  rw [r.form_still v P T hz]
  apply zero_weight r P (extend v.embedding) n h hp hb hc a d (u:=t) he hi hl
  rw [hc]
  exact low

#print axioms form_zero_share
end ErdosWoods.Comparison.Orders.Radicals
