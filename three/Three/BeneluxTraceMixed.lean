import Three.BeneluxTraceOther

/-!
# Composite obstructions at the odd index
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem three_deltaU {z : ℤ} {r : ℕ} (dv : 3∣deltaU z r) : 3∣2*r+1 := by
  have e : U z r ≡ U z (r+1) [ZMOD 3] := Int.modEq_iff_dvd.mpr dv
  have p : -(U z r)^2*z ≡ 1 [ZMOD 3] := by
    rw [←U.pell z r]
    convert ((Int.ModEq.refl (U z r^2)).add (e.pow 2)).sub
      (e.mul_left ((z+2)*U z r)) using 1
    ring
  have q : U z r^2 ≡ 0 [ZMOD 3] ∨ U z r^2 ≡ 1 [ZMOD 3] := by
    have v : U z r ≡ 0 [ZMOD 3] ∨ U z r ≡ 1 [ZMOD 3] ∨ U z r ≡ 2 [ZMOD 3] := by
      simp only [Int.ModEq];omega
    rcases v with v|v|v
    · left;simpa using v.pow 2
    · right;simpa using v.pow 2
    · right;exact (v.pow 2).trans (by decide)
  have dz : 3∣z+4 := by
    rcases q with q|q <;> have l := ((q.neg.mul_right z).symm.trans p) <;>
      rw [Int.modEq_iff_dvd] at l <;> omega
  have d : (3:ℤ)∣U z (2*r+1) := by
    rw [(U.doubling z r).2,sq_sub_sq]
    exact dvd_mul_of_dvd_right dv _
  have h := ((U.at_minus_four z r).2.of_dvd dz).dvd_iff.mp d
  exact_mod_cast h

theorem composite_stride {z b : ℤ} {n k : ℕ} (lo : 16≤z) (ev : 16∣z)
    (sq : U z (n+1)-U z n=b^2) (big : 2*k+1<2*n+1) (d : 2*k+1∣2*n+1)
    {a : ℕ} (cover : ∀ m : Fin (2*k+2), m.val∣2*k+1 → m.val%8=1 →
      m.val=1 ∨ m.val=a^2 ∨ m.val=33) (aux : 33∣2*k+1 → ¬9∣2*n+1) :
    ∃ c u:ℤ, 16∣c ∧ 5776≤c ∧ deltaU c k=u^2 := by
  obtain ⟨v,hv⟩ := d
  have odd := (Nat.odd_mul.mp (show Odd ((2*k+1)*v) by rw [←hv];simp)).2
  obtain ⟨r,rfl⟩ := odd
  rw [mul_comm (2*k+1)] at hv
  have rp : 0<r := by
    by_contra! hr
    rw [show r=0 by omega] at hv
    simp at hv;omega
  obtain ⟨d,u,pd,de,_,dl,e⟩ := deltaU_reduce (by omega : 0<z) (by omega) hv sq
  have h := Nat.le_of_dvd (show 0<2*k+1 by omega) pd
  have sqd : ∃ w : ℕ, d=w^2 := by
    have q : d=1 ∨ d=a^2 ∨ d=33 := cover ⟨d,by omega⟩ pd de
    rcases q with h|h|h
    · exact ⟨1,by omega⟩
    · exact ⟨a,h⟩
    rw [h] at pd dl
    have q := three_deltaU ((by decide : (3:ℤ)∣(33:ℕ)) |>.trans dl)
    apply (aux pd ?_).elim
    rw [hv]
    exact mul_dvd_mul q (dvd_trans (by decide : 3∣33) pd)
  obtain ⟨w,rfl⟩ := sqd
  refine ⟨_,u*w,ev.trans (trace_dvd z (2*r+1)),trace_odd_high lo rp,?_⟩
  rw [e,Nat.cast_pow,mul_pow]

theorem minus49_high {z x : ℤ} (lo : 5760≤z) (ev : 16∣z)
    (e : U z 25-U z 24=x^2) : False := by
  have ok : Bracket.verify false 24 (-1) 5760 16 32768
      [43882477871500640649542685239704198474484718784353, 1462252199763791203036481336443396531475148140637, 22332372611720174575231836631309957072526825632, 206710958523452904454512403574361235138717696, 1291504449579933862319800054788400965943296, 5738069114092217331001006423901143564288, 18589274810704855131136186366516264960, 44245136472055438844501077461565440, 76788367531711221713145581010944, 94768235163452831359370788864, 78946689188501247393529856, 39858514026891761942528, 9223372036854775808] = true := by decide +kernel
  exact Bracket.nonsquare (z:=z) (x:=x) ok (by decide) lo (by omega)
    (by simpa [Bracket.factor,Bracket.shape,sub_eq_add_neg] using e)

theorem orbit_other_composite {z b : ℤ} {n : ℕ} (lo:16≤z) (ev:16∣z) (big:26≤n)
    (sq : U z (n+1)-U z n=b^2) :
    ¬9∣2*n+1 ∧ ¬21∣2*n+1 ∧ ¬33∣2*n+1 ∧ ¬49∣2*n+1 := by
  have h9 : ¬9∣2*n+1 := by
    intro d
    obtain ⟨c,u,e,h,q⟩ := composite_stride (k:=4) (a:=3) lo ev sq (by omega) d
      (by decide +kernel) (by intro bad;exact ((by decide : ¬33∣2*4+1) bad).elim)
    exact Bracket.minus9 (x:=u) (by omega : 16≤c) e q
  refine ⟨h9,fun d => ?_,fun d => ?_,fun d => ?_⟩
  · obtain ⟨c,u,e,h,q⟩ := composite_stride (k:=10) (a:=1) lo ev sq (by omega) d
      (by decide +kernel) (fun _ => h9)
    exact Bracket.minus21 (x:=u) (by omega : 16≤c) e q
  · obtain ⟨c,u,e,h,q⟩ := composite_stride (k:=16) (a:=1) lo ev sq (by omega) d
      (by decide +kernel) (fun _ => h9)
    exact Bracket.minus33 (x:=u) (by omega : 16≤c) e q
  · obtain ⟨c,u,e,h,q⟩ := composite_stride (k:=24) (a:=7) lo ev sq (by omega) d
      (by decide +kernel) (fun _ => h9)
    exact minus49_high (x:=u) (by omega : 5760≤c) e q

#print axioms orbit_other_composite
end ErdosWoods.Three.Benelux.Vieta
