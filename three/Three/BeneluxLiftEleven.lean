import Three.BeneluxLiftClasses

/-!
# The multiplier 1154

At the prime 577 the center support {2,3} has exponent dividing 144,
so the center class has exponent dividing 72. Only 1 and 6 survive.
The endpoint support {3,5,7,11} similarly gives eight candidates.
Cross congruences at primes at most 11 eliminate all triples of classes.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Shared

private def exterior : Fin 8 → ℕ := ![1,3,11,33,35,105,385,1155]
private def interior : Fin 2 → ℕ := ![1,6]

private theorem ex_table : ∀ d : Fin 1156, d.val ∣ 1155 → d.val^288 ≡ 1 [MOD 577] →
    ∃ i : Fin 8, exterior i = d.val := by
  decide +kernel

private theorem in_table : ∀ d : Fin 1153, d.val ∣ 1152 → ¬4 ∣ d.val → ¬9 ∣ d.val →
    d.val^72 ≡ 1 [MOD 577] → ∃ i : Fin 2, interior i = d.val := by
  decide +kernel

private theorem ex_power : ∀ d : Fin 1156, d.val ∣ 1155 → d.val^(2*288) ≡ 1 [MOD 577] := by
  decide +kernel

private theorem in_power : ∀ d : Fin 1153, d.val ∣ 1152 → d.val^(2*72) ≡ 1 [MOD 577] := by
  decide +kernel

private def good (d n : ℕ) : Prop :=
  ∀ j : Fin 12, j.val ∣ n → ∃ z : Fin j.val, 2*d*z.val^2 ≡ 2 [MOD j.val]

private theorem empty : ∀ i k : Fin 8, ∀ j : Fin 2,
    exterior i ≠ interior j → interior j ≠ exterior k → exterior i ≠ exterior k →
    Nat.Coprime (exterior i) (exterior k) →
    good (exterior i) (exterior k) → good (exterior k) (exterior i) →
    good (interior j) (exterior i) → good (interior j) (exterior k) → False := by
  unfold good
  decide +kernel

private theorem ex_member {d b c : ℕ} (cl : LiftClass 1154 1155 d b c) :
    ∃ i : Fin 8, exterior i = d := by
  have low : d ≤ 1155 := Nat.le_of_dvd (by decide) cl.dvd
  refine ex_table ⟨d,by omega⟩ cl.dvd (cl.power ?_ (by decide) ?_)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 577 ∣ 1154) _) _
  intro p _ h
  exact ex_power ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h

private theorem in_member {d b c : ℕ} (cl : LiftClass 1154 1152 d b c) :
    ∃ i : Fin 2, interior i = d := by
  have low : d ≤ 1152 := Nat.le_of_dvd (by decide) cl.dvd
  refine in_table ⟨d,by omega⟩ cl.dvd (fun h => (by decide : ¬IsUnit (2:ℕ)) (cl.sq 2 h))
    (fun h => (by decide : ¬IsUnit (3:ℕ)) (cl.sq 3 h)) (cl.power ?_ (by decide) ?_)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 577 ∣ 1154) _) _
  intro p _ h
  exact in_power ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h

private theorem pass {s N d b c n : ℕ} (cl : LiftClass s N d b c)
    (pos : 0 < n) (dv : n ∣ b*c) : good d n := by
  intro j hj
  obtain ⟨z,hz⟩ := cl.residue (show j.val ∣ s*b*c by
    rw [mul_assoc]; exact dvd_mul_of_dvd_right (hj.trans dv) _)
  refine ⟨⟨z%j.val,Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hj pos)⟩,?_⟩
  have t : z%j.val ≡ z [MOD j.val] := Nat.mod_mod _ _
  exact ((t.pow 2).mul_left _).trans hz

theorem eleven_fifty_four {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*1154) : False := by
  obtain ⟨a,b,c,A,B,C,ab,bc,ac,co,da,_,dc⟩ := lift_classes hx lt same l m r (by decide) eq
  obtain ⟨i,rfl⟩ := ex_member A
  obtain ⟨j,rfl⟩ := in_member B
  obtain ⟨k,rfl⟩ := ex_member C
  have pa := Nat.pos_of_dvd_of_pos da (by omega)
  have pc := Nat.pos_of_dvd_of_pos dc (by omega)
  exact empty i k j ab bc ac co (pass A pc (dvd_mul_left _ _)) (pass C pa (dvd_mul_right _ _))
    (pass B pa (dvd_mul_right _ _)) (pass B pc (dvd_mul_left _ _))

#print axioms eleven_fifty_four
end ErdosWoods.Three.Benelux.Shared
