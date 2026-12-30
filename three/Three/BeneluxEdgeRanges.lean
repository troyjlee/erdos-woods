import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product bounds for the signed seventh-power remainders

Write v = |u|, f = |F|. We have s·t close to 4v². Unless D = 0
the linear relations imply v ≤ 128s and |D|·v ≤ 130s. When t ≥ 2v
this bounds f·|D|. In the remaining range f·t ≤ 18v and the last
linear relation bounds min(f,t)·|G|.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Dividing.Edge

private theorem nonzeroD {u s t D F : ℤ} (lo : 1155 ≤ s)
    (d : D=s*t-4*u^2+32*u-120) (df : D*(u+1)=126*s-288-F)
    (fu : F*u=2*s+2*t-228) (tp : 0<t) : D ≠ 0 := by
  rintro rfl
  have f : F = 126*s-288 := by linarith only [df]
  rw [f] at fu
  have up : 0<u := by
    by_contra! h
    nlinarith only [h,lo,tp,fu]
  have e : (63*s^2-144*s-4*u+32)*u=s^2-114*s+120 := by
    linarith only [d,congrArg (fun z : ℤ => z*s) fu]
  have pos : 0<s^2-114*s+120 := by nlinarith
  have bp : 1≤63*s^2-144*s-4*u+32 := by
    by_contra! h
    have h' : 63*s^2-144*s-4*u+32 ≤ 0 := by omega
    exact pos.not_ge (e ▸ mul_nonpos_of_nonpos_of_nonneg h' up.le)
  have us : u ≤ s^2-114*s+120 := by
    rw [←e]; exact le_mul_of_one_le_left up.le bp
  have big : s^2-114*s+120 < 63*s^2-144*s-4*u+32 := by nlinarith
  exact big.not_ge (e ▸ le_mul_of_one_le_right (by omega) (by omega : 1≤u))

private theorem basic {u s t D F : ℤ} (hi : 1000 ≤ |u|) (lo : 1155 ≤ s)
    (tp : 0<t) (d : D=s*t-4*u^2+32*u-120) (df : D*(u+1)=126*s-288-F)
    (fu : F*u=2*s+2*t-228) :
    8 ≤ |F| ∧ s*t ≤ 5 * |u|^2 ∧ (0<F ∧ 0<D ∨ F<0 ∧ D<0) ∧ |D| * |u| ≤ 130*s := by
  have vp : 0 < |u| := by omega
  have de := nonzeroD lo d df fu tp
  have dp : 1 ≤ |D| := by rw [←Int.natCast_natAbs];omega
  have eq : |F| * |u| = 2*s+2*t-228 := by
    rw [←abs_mul,fu,abs_of_pos (by omega : 0 < 2*s+2*t-228)]
  have dup : |u|-1 ≤ |u+1| := by
    rw [le_abs] at hi
    rcases hi with hu|hu
    · rw [abs_of_pos (by omega : 0<u),abs_of_pos (by omega : 0<u+1)];omega
    rw [abs_of_neg (by omega : u<0),abs_of_neg (by omega : u+1<0)];omega
  have est : |D| * (|u|-1) ≤ 126*s+288+|F| := by
    apply (mul_le_mul_of_nonneg_left dup (abs_nonneg D)).trans
    rw [←abs_mul,df,abs_le]
    constructor <;> linarith only [le_abs_self F,neg_le_abs F,lo]
  have ts : s ≤ s*t := le_mul_of_one_le_right (by omega) (by omega)
  have tt : t ≤ s*t := le_mul_of_one_le_left tp.le (by omega)
  have fb : |F| ≤ s*t := by
    linarith only [eq,ts,tt,mul_le_mul_of_nonneg_left hi (abs_nonneg F),abs_nonneg F]
  have rough : 7 * |D| ≤ s*t := by
    linarith only [est,lo,ts,fb,mul_le_mul_of_nonneg_left hi (abs_nonneg D),abs_nonneg D]
  have vv : |u|^2=u^2 := sq_abs _
  have v2 : 1000 * |u| ≤ |u|^2 := by nlinarith only [hi,vp]
  have upper : s*t ≤ 5 * |u|^2 := by
    linarith only [d,vv,rough,v2,le_abs_self D,neg_le_abs u,hi]
  have lower : 33 * |u|^2 ≤ 10*s*t := by
    linarith only [d,vv,rough,v2,neg_le_abs D,le_abs_self u,hi]
  have large : 8 ≤ |F| := by
    by_contra! h
    have n : 100*(2*s+2*t) ≤ 723 * |u| := by
      linarith only [mul_le_mul_of_nonneg_right (by omega : |F| ≤ 7) vp.le,eq,hi]
    have m := pow_le_pow_left₀ (by omega) n 2
    linarith only [m,lower,sq_nonneg (s-t),hi,v2]
  have fe : 100 * |F| ≤ s+|u| := by
    have tf : 200*t ≤ |u|^2 := by nlinarith only [lo,tp,upper]
    apply le_of_mul_le_mul_right _ vp
    linarith only [tf,eq,mul_le_mul_of_nonneg_left hi (by omega : 0≤s),lo]
  have small : |F| ≤ 2*s := by
    linarith only [fe,est,lo,
      mul_le_mul_of_nonneg_right dp (by omega : 0≤ |u|-1)]
  have same : 0<F ∧ 0<D ∨ F<0 ∧ D<0 := by
    have up : 0 < F*u := by omega
    have uq : 0 < D*(u+1) := by linarith only [df,small,le_abs_self F,lo]
    rcases mul_pos_iff.mp up with h|h <;>
      rcases mul_pos_iff.mp uq with g|g <;> omega
  have fin : |D| * |u| ≤ 130*s := by
    linarith only [est,small,lo,mul_le_mul_of_nonneg_left hi (abs_nonneg D)]
  exact ⟨large,upper,same,fin⟩


private theorem short {v f t u F G : ℤ} (hi : 1000 ≤ v) (vu : v=|u|)
    (ff : f=|F|) (tp : 0<t) (small : f*t ≤ 18*v)
    (a : G*(u+1)=64*F+126*t-14076) :
    f * |G| ≤ 3500 ∨ t * |G| ≤ 3500 := by
  let m := min f t
  have fp : 0≤f := ff.symm ▸ abs_nonneg F
  have mp : 0≤m := le_min fp tp.le
  have mf : m≤f := min_le_left _ _
  have mt : m≤t := min_le_right _ _
  have me : 100*m ≤ 14*v := by
    have m2 := mul_le_mul mf mt mp fp
    by_contra! h
    have o := pow_le_pow_left₀ (by omega : 0≤14*v) h.le 2
    nlinarith only [o,m2,small,hi]
  have hm : m * |G*(u+1)| ≤ 3420*v := by
    have mf' := mul_le_mul_of_nonneg_right mt fp
    have mt' := mul_le_mul_of_nonneg_right mf tp.le
    rw [a]
    rcases le_total 0 (64*F+126*t-14076) with h|h
    · rw [abs_of_nonneg h]
      have l := mul_le_mul_of_nonneg_left (le_abs_self F) mp
      rw [←ff] at l
      linarith only [l,mf',mt',mp,small]
    rw [abs_of_nonpos h]
    have l := mul_le_mul_of_nonneg_left (neg_le_abs F) mp
    rw [←ff] at l
    linarith only [l,mf',me,small,hi,mul_nonneg mp tp.le]
  have v1 : v-1 ≤ |u+1| := by
    subst v
    rw [le_abs] at hi
    rcases hi with hu|hu
    · rw [abs_of_pos (by omega : 0<u),abs_of_pos (by omega : 0<u+1)];omega
    rw [abs_of_neg (by omega : u<0),abs_of_neg (by omega : u+1<0)];omega
  rw [abs_mul,←mul_assoc] at hm
  have bound : m * |G| ≤ 3500 := by
    apply le_of_mul_le_mul_right _ (by omega : 0<v-1)
    linarith only [hm,mul_le_mul_of_nonneg_left v1 (mul_nonneg mp (abs_nonneg G)),hi]
  rcases min_choice f t with h|h
  · exact .inl (h ▸ bound)
  exact .inr (h ▸ bound)

theorem ranges {u s t D F G : ℤ} (hi : 1000 ≤ |u|) (lo : 1155 ≤ s)
    (tp : 0<t) (d : D=s*t-4*u^2+32*u-120) (df : D*(u+1)=126*s-288-F)
    (fu : F*u=2*s+2*t-228) (a : G*(u+1)=64*F+126*t-14076) :
    8 ≤ |F| ∧ (0<F ∧ 0<D ∨ F<0 ∧ D<0) ∧
    (|F| * |D| ≤ 3000 ∨ |F| * |G| ≤ 3500 ∨ t * |G| ≤ 3500) := by
  obtain ⟨big,st,sign,lim⟩ := basic hi lo tp d df fu
  refine ⟨big,sign,?_⟩
  have vp : 0 < |u| := by omega
  have sp : 0 < s := by omega
  have eq : |F| * |u| = 2*s+2*t-228 := by
    rw [←abs_mul,fu,abs_of_pos (by omega : 0 < 2*s+2*t-228)]
  rcases le_total (2 * |u|) t with tall|small
  · left
    have cap : 2*s ≤ 5 * |u| := by
      apply le_of_mul_le_mul_right _ vp
      linarith only [st,mul_le_mul_of_nonneg_left tall sp.le]
    have fs : 2 * |F| * s ≤ 45 * |u| := by
      apply le_of_mul_le_mul_right _ vp
      linarith only [pow_le_pow_left₀ (by omega) cap 2,st,sp,congrArg (fun z => z*s) eq]
    apply le_of_mul_le_mul_right _ vp
    linarith only [fs,mul_le_mul_of_nonneg_left lim (abs_nonneg F),hi]
  right
  apply short hi rfl rfl tp _ a
  apply le_of_mul_le_mul_right _ vp
  linarith only [pow_le_pow_left₀ tp.le small 2,st,tp,congrArg (fun z => z*t) eq]

end ErdosWoods.Three.Benelux.Dividing.Edge
