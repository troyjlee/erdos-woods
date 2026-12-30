import Three.BeneluxValCost

/-! # Consequences of simultaneous divisibility at the two multiplier values -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem multiplier_bounds {x y s U V W : ℕ} (hx : 1<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y=x*U) (m : y+1=(x+1)*V) (r : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    (s < 1154*Val.cost s U V W ∨ s^6 < 19000*(x+1)^2*Val.cost s U V W) ∧
    (∃ t : ℕ, (s+1)^3*(s-2)^3*t = Val.T s V * Val.debt s U V W ∧
      s ∣ 16*t+30*Val.debt s U V W ∧ 10*s^3*t < 27*(x+1)^2*Val.debt s U V W) ∧
    ((s+1)^3 ∣ U*W →
      ((s-2)^3 ∣ V → s^4 < 45*(x+1)^2) ∧
      ((s-2)^4 ∣ V → s^5 < 2333*(x+1)^2) ∧
      ((s-2)^5 ∣ V → s^6 < 19000*(x+1)^2)) := by
  have f : Val.Frame x y s U V W := ⟨hx,lt,same,l,m,r,gap⟩
  exact ⟨f.cost_bound,f.debt_bound,
    fun e => ⟨f.cubic_saturated e,f.quartic_saturated e,f.fifth_saturated e⟩⟩

#print axioms multiplier_bounds
end ErdosWoods.Three.Benelux.Shared
