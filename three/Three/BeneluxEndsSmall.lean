import Three.BeneluxEndsVanishing

/-!
# Two small-multiplier ranges at the endpoints

When s is small relative to X², first use H. For the very smallest
multipliers use sP−80Z−1120, where Z = X².
-/

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ninth

private theorem first {Z s P : ℤ} (high : 1000000≤Z) (lo : 1155≤s) (h : 10000*s≤Z)
    (p : P*den Z s=pNum Z s) : False := by
  let R := s*P-80*Z-1120
  have q := den_pos high lo
  have b : R*den Z s =
      -4480-320*Z+s*(3504-2992*Z-176*Z^2)+s^2*(-64+4176*Z)-s^3*(4+1020*Z) := by
    unfold R den
    unfold den pNum at p
    linarith only [congrArg (fun t : ℤ => s*t) p]
  have small : -den Z s<R*den Z s ∧ R*den Z s<0 := by
    rw [b]
    let u := Z-10000*s
    let v := s-1155
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    unfold den
    rw [show Z=u+10000*s by unfold u;ring,show s=v+1155 by unfold v;ring]
    constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity
  have neg := neg_of_mul_neg_left small.2 q.le
  linarith only [small.1,mul_le_mul_of_nonneg_right (show R≤-1 by omega) q.le]

private theorem second {Z s H : ℤ} (high : 1000000≤Z) (lo : 4000≤s) (h : 100*s≤Z)
    (e : H*den Z s=hNum Z s) : False := by
  have q := den_pos (s:=s) high (by omega)
  have small : 0<hNum Z s ∧ hNum Z s<den Z s := by
    let u := Z-100*s
    let v := s-4000
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    unfold den hNum
    rw [show Z=u+100*s by unfold u;ring,show s=v+4000 by unfold v;ring]
    constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity
  have pos := pos_of_mul_pos_left (e.trans_gt small.1) q.le
  linarith only [small.2,e,mul_le_mul_of_nonneg_right (show 1≤H by omega) q.le]

theorem floor {Z s P H : ℤ} (lo : 1155≤s) (big : s≤300000 → 49000000≤Z)
    (p : P*den Z s=pNum Z s) (e : H*den Z s=hNum Z s) : 300000<s := by
  by_contra! small
  have z := big small
  rcases le_total s 4000 with a|a
  · exact first (by omega) lo (by omega) p
  exact second (by omega) a (by omega) e

#print axioms floor
end ErdosWoods.Three.Benelux.Dividing.Ends.Ninth
