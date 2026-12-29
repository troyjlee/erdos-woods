import Three.BeneluxTightSharp
import Three.BeneluxTightCharge

/-!
# The individual reverse exponents for 2, 3, 7

The stronger square and cube estimate raises all three thresholds.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

theorem individual {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    (¬ x+i ∣ (y+i)^6) ∧ (¬ x+j ∣ (y+j)^13) ∧ (¬ x+k ∣ (y+k)^23) := by
  obtain ⟨high,_,d₁,d₂,d₃⟩ := height hx lt same hi hj hk ij jk ik sq cube seven
  have low := square_cube_sharp hx lt high.le hi hj ij sq cube
  have a := pow_dvd_pow_of_dvd sq 21
  have b := pow_dvd_pow_of_dvd cube 14
  have c := pow_dvd_pow_of_dvd seven 6
  rw [←pow_mul] at a b c
  have h1 := loss_two hx lt (same i hi) d₁ (by decide) a
  have h2 := loss_two hx lt (same j hj) d₂ (by decide) b
  have h3 := loss_two hx lt (same k hk) d₃ (by decide) c
  refine ⟨?_,?_,?_⟩
  · have lim := charge (hx.trans lt) (by decide : 0 < 42) (w:=22) (d:=22) (by decide) (by decide)
      (product hx lt hi hj hk ij jk ik) h2 h3
    exact prohibit (c:=32) hx (by decide) (by decide) (by decide) sq lim high.le low
      (by decide) (by decide) (by decide) (by decide)
  · have lim := charge (hx.trans lt) (by decide : 0 < 42) (w:=15) (d:=15) (by decide) (by decide)
      (product hx lt hj hi hk ij.symm ik jk) h1 h3
    exact prohibit (c:=66) hx (by decide) (by decide) (by decide) cube lim high.le low
      (by decide) (by decide) (by decide) (by decide)
  · have lim := charge (hx.trans lt) (by decide : 0 < 42) (w:=7) (d:=7) (by decide) (by decide)
      (product hx lt hk hi hj ik.symm ij jk.symm) h1 h2
    exact prohibit (c:=196) hx (by decide) (by decide) (by decide) seven lim high.le low
      (by decide) (by decide) (by decide) (by decide)

#print axioms individual
end ErdosWoods.Three.Benelux.Tight
