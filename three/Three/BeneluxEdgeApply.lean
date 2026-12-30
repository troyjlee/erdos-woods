import Three.BeneluxEdgeExceptional
import Three.BeneluxEvenRank
import Three.BeneluxLiftSound

/-! # Applying the signed cofactor classification to both endpoints -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem cancel_seventh {n N B : ℕ} (hn : 0<n) (no : ¬N∣n^6)
    (e : n^7=N*B) (dvd : (n:ℤ)∣(B:ℤ)) : False := by
  have hd : n∣B := by exact_mod_cast dvd
  obtain ⟨k,rfl⟩ := hd
  apply no
  refine ⟨k,Nat.eq_of_mul_eq_mul_left hn ?_⟩
  rw [←pow_succ',e]
  ring

theorem endpoint_seven_of_classification
    (seventh : ∀ {u s B : ℤ}, 1000 ≤ |u| → 1155 ≤ s → 0<B →
      2*(u-1)^6=(2+s*(u*(u+1)))*B →
      B = 1-63*u ∨ (u-1) ∣ B ∨ u = -1007 ∧ s=1623)
    {x y : ℕ} (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬ y∣x^7 ∧ ¬ y+2∣(x+2)^7 := by
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have high := dividing_start hx lt same l m r
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have det : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  obtain ⟨nl,nr⟩ := Dividing.endpoint_six (by omega) lt same l m r
  constructor
  · rintro ⟨B,e⟩
    have p : 0<B := Nat.pos_of_mul_pos_left (e ▸ Nat.pow_pos hx)
    have b : 2*x^6=(2+s*((x+1)*(x+2)))*B := by
      apply Nat.eq_of_mul_eq_mul_left hx
      linarith only [e,congrArg (fun z => z*B) det]
    have t := seventh (u:=(x:ℤ)+1) (s:=s) (B:=B)
      (by rw [abs_of_nonneg (by omega)];omega) (by omega) (by omega) (by
        rw [show (x:ℤ)+1-1=x by ring,show (x:ℤ)+1+1=x+2 by ring]
        exact_mod_cast b)
    rcases t with h|h|h
    · omega
    · rw [show (x:ℤ)+1-1=x by ring] at h
      exact cancel_seventh hx nl e h
    · omega
  · rintro ⟨B,e⟩
    have p : 0<B := Nat.pos_of_mul_pos_left (e ▸ Nat.pow_pos (by omega : 0<x+2))
    have b : 2*(x+2)^6=(2+s*((x+1)*x))*B := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
      linarith only [e,congrArg (fun z => z*B) det]
    have t := seventh (u:=-((x:ℤ)+1)) (s:=s) (B:=B)
      (by rw [abs_of_nonpos (by omega)];omega) (by omega) (by omega) (by
        rw [show -((x:ℤ)+1)-1 = -(x+2:ℤ) by ring,
          show -((x:ℤ)+1)*(-((x:ℤ)+1)+1)=(x+1:ℤ)*x by ring,
          show (-(x+2:ℤ))^6=(x+2:ℤ)^6 by ring]
        exact_mod_cast b)
    rcases t with h|h|h
    · exact Dividing.Edge.linear high lt same gap r e (by omega)
    · rw [show -((x:ℤ)+1)-1 = -(x+2:ℤ) by ring,neg_dvd] at h
      exact cancel_seventh (by omega) nr e (by push_cast;exact h)
    · exact Dividing.Edge.small lt same gap (by omega) (by omega)

#print axioms endpoint_seven_of_classification
end ErdosWoods.Three.Benelux.Shared
