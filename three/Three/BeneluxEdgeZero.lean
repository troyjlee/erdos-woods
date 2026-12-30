import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Vanishing G in the signed seventh-power equations

The linear equation gives t = 32k + 2. For k ≥ 5 the large root
v = −u is within one unit of (2016k² − 6786k − 496) / 8.
The difference after clearing the denominator is positive, even
and at most eight. The four discriminants are between squares.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ErdosWoods.Three.Benelux.Dividing.Edge

private theorem no_root {a b c k : ℤ} (n : ℤ) (e : a*k^2+b*k+c = 0)
    (h : 0≤n ∧ n^2 < b^2-4*a*c ∧ b^2-4*a*c < (n+1)^2) : False := by
  have d : |2*a*k+b|^2=b^2-4*a*c := by
    rw [show |2*a*k+b|^2 = (2*a*k+b)^2 by
      rcases le_total 0 (2*a*k+b) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,neg_sq]]
    linarith only [congrArg (fun x : ℤ => 4*a*x) e]
  rcases le_or_gt |2*a*k+b| n with hl|hh
  · exact h.2.1.not_ge (d ▸ pow_le_pow_left₀ (abs_nonneg _) hl 2)
  · have nn : n+1 ≤ |2*a*k+b| := by omega
    exact h.2.2.not_ge (d ▸ pow_le_pow_left₀ (by omega) nn 2)

private theorem four_discriminants {m k : ℤ} (mn : 1≤m) (mx : m≤4)
    (e : (2016*k^2-6786*k-496-2*m)*(2*m) = 8*(2048*k^2-14978*k+27008)) : False := by
  interval_cases m
  · exact no_root (a:=-12352) (b:=106252) (c:=-217060) (k:=k)
      23769 (by linarith only [e]) (by decide)
  · exact no_root (a:=-8320) (b:=92680) (c:=-218064) (k:=k)
      36502 (by linarith only [e]) (by decide)
  · exact no_root (a:=-4288) (b:=79108) (c:=-219076) (k:=k)
      50004 (by linarith only [e]) (by decide)
  · exact no_root (a:=-256) (b:=65536) (c:=-220096) (k:=k)
      63793 (by linarith only [e]) (by decide)

theorem zeroG {u F t : ℤ} (hi : 1000 ≤ |u|) (ht : 0<t) (hp : 0<F*u)
    (a : 64*F+126*t=14076) (b : 8*u^2-(64+F*t)*u+2*t^2-228*t+240+126*F=0) : False := by
  obtain ⟨k,kn,tk,fk⟩ : ∃ k : ℤ, 0≤k ∧ t=32*k+2 ∧ F=216-63*k :=
    ⟨(t-2)/32, by omega⟩
  subst t F
  rw [le_abs] at hi
  by_cases small : k≤4
  · interval_cases k <;> rcases hi with h|h <;> nlinarith [sq_nonneg (u-1000)]
  have high : 5≤k := by omega
  have neg : u≤ -1000 := by
    rcases hi with h|h
    · nlinarith
    · omega
  let v := -u
  have hv : 1000 ≤ v := by unfold v;omega
  let m := 1008*k^2 - 3393*k - 248 - 4*v
  have e : 2*m*v = 2048*k^2-14978*k+27008 := by
    unfold m v
    linarith only [b]
  have mn : 1≤m := by
    have p : 0 < 2*m*v := by nlinarith only [e,high,sq_nonneg (k-5)]
    by_contra! l
    nlinarith
  have mx : m≤4 := by
    have lim : 16*(2*m*v) ≤ 17*(2*m+8*v) := by
      rw [e]
      unfold m
      nlinarith only [high,sq_nonneg (k-5)]
    by_contra! h
    nlinarith [mul_nonneg (show 0≤m-5 by omega) (show 0≤v-1000 by omega)]
  exact four_discriminants mn mx (k:=k) (by
    rw [show 2016*k^2-6786*k-496-2*m=8*v by unfold m;ring,←e];ring)

#print axioms zeroG
end ErdosWoods.Three.Benelux.Dividing.Edge
