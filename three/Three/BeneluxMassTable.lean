import Three.BeneluxMassRows

/-!
# Small supports and a finite comparison

All possible odd primes divide a common integer from 1 through 57.
Two odd primes suffice since 3·5·7 > 57. The table permits extra
primes so a single scan covers several possible integers.
-/

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option Elab.async false
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Screen

def bases : List (ℕ × ℕ) :=
  [(3,5),(3,7),(3,11),(3,13),(3,17),(3,19),(3,23),(3,29),(3,31),
   (3,37),(3,41),(3,43),(3,47),(3,53),(5,7),(5,11)]

private theorem table :
    ∀ n : Fin 58, 0<n.val → ∃ t ∈ bases,
      3≤t.1 ∧ 5≤t.2 ∧ ∀ d : Fin 58, d.val.Prime → d.val∣n.val →
        d.val=2 ∨ d.val=t.1 ∨ d.val=t.2 := by decide +kernel

attribute [local irreducible] scan

private theorem checked {t : ℕ × ℕ} (mem : t∈bases) : scan t.1 t.2 67 = true := by
  simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row3_5
  · exact row3_7
  · exact row3_11
  · exact row3_13
  · exact row3_17
  · exact row3_19
  · exact row3_23
  · exact row3_29
  · exact row3_31
  · exact row3_37
  · exact row3_41
  · exact row3_43
  · exact row3_47
  · exact row3_53
  · exact row5_7
  · exact row5_11

theorem covered {n : ℕ} (np : 0<n) (small : n≤57) :
    ∃ p q : ℕ, 3≤p ∧ 5≤q ∧ scan p q 67 = true ∧
      ∀ d : ℕ, d.Prime → d∣n → d=2 ∨ d=p ∨ d=q := by
  obtain ⟨⟨p,q⟩,mem,hp,hq,test⟩ := table ⟨n,by omega⟩ np
  refine ⟨p,q,hp,hq,checked mem,?_⟩
  intro d prime dv
  have := Nat.le_of_dvd np dv
  exact test ⟨d,by omega⟩ prime dv

#print axioms covered
end ErdosWoods.Three.Benelux.Dividing.Nine.Screen
