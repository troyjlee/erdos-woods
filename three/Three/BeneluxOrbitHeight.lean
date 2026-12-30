import Three.BeneluxOrbitExtra
import Three.BeneluxTraceOther
import Three.BeneluxTraceDyadic

/-!
# A height bound from both orbit indices

Below 201 the restrictions on m = n+1 and 2m−1 force the index to be
squarefree with three exceptions. Then Z m square forces m ∣ Z.
Four additional polynomial comparisons exclude the small survivors.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Vieta

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
private theorem rangeTable : ∀ i : Fin 200, let m := i.val+1
    26 ≤ i.val → ¬8∣m → ¬9∣m → ¬21∣m → ¬33∣m → ¬49∣m →
    ¬5∣m → ¬13∣m → ¬17∣m → ¬29∣m → ¬37∣m → ¬41∣m →
    ¬6∣m → ¬14∣m → ¬22∣m → ¬38∣m → ¬46∣m → ¬62∣m →
    ¬5∣2*i.val+1 → ¬13∣2*i.val+1 → ¬29∣2*i.val+1 → ¬37∣2*i.val+1 →
    (m=121 ∨ m=172 ∨ m=188) ∨
    (Squarefree m ∧ ((m%2=0 ∧ m%4=2 ∧ 86≤m) ∨
      (m%2=1 ∧ (m=31 ∨ m=47 ∨ m=57 ∨ m=61 ∨ 67≤m)))) := by
  decide +kernel

private theorem full {Z m : ℕ} (pos : 0<Z) (mp : 0<m) (sf : Squarefree m)
    (cl : IsSquare (Z*m)) : m ∣ Z := by
  obtain ⟨r,h⟩ := cl
  have rp : r≠0 := by rintro rfl;simp at h;omega
  rw [←sq] at h
  apply (Nat.factorization_le_iff_dvd mp.ne' pos.ne').mp
  intro p
  have c := (Nat.squarefree_iff_factorization_le_one mp.ne').mp sf p
  have a := congrArg (fun v : ℕ => v.factorization p) h
  rw [Nat.factorization_mul pos.ne' mp.ne',Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] at a
  omega

theorem IndexTest.height {Z n : ℕ} {b : ℤ} (test : IndexTest Z (n+1)) (big : 26≤n)
    (eight : ¬8∣n+1) (cl : IsSquare (Z*(n+1))) (sq : U Z (n+1)-U Z n=b^2) :
    (66≤n ∧ 4288≤Z) ∨ (85≤n ∧ 688≤Z) ∨ 200≤n := by
  by_cases hi : 200≤n
  · exact Or.inr (Or.inr hi)
  have z := test.pos
  have d := test.ev
  obtain ⟨a,c,e,f⟩ := test.forbidden
  obtain ⟨i,j,k,l⟩ := orbit_other test.high d big sq
  have ex (p : ℕ) (hp : p.Prime) (le : p≤41) (r : p%4=1) : ¬p∣n+1 :=
    fun dv => test.one_mod_four hp dv le r
  have twice (p : ℕ) (hp : p.Prime) (le : p≤41) (ne : p≠2) : ¬2*p∣n+1 :=
    fun dv => (test.small_prime hp ((dvd_mul_left _ _).trans dv) ne le).1
      ((dvd_mul_right _ _).trans dv)
  have table := rangeTable ⟨n,by omega⟩ big eight a c e f
    (ex 5 (by decide) (by decide) (by decide))
    (ex 13 (by decide) (by decide) (by decide))
    (ex 17 (by decide) (by decide) (by decide))
    (ex 29 (by decide) (by decide) (by decide))
    (ex 37 (by decide) (by decide) (by decide))
    (ex 41 (by decide) (by decide) (by decide))
    (twice 3 (by decide) (by decide) (by decide))
    (twice 7 (by decide) (by decide) (by decide))
    (twice 11 (by decide) (by decide) (by decide))
    (twice 19 (by decide) (by decide) (by decide))
    (twice 23 (by decide) (by decide) (by decide))
    (twice 31 (by decide) (by decide) (by decide)) i j k l
  dsimp only at table
  rcases table with (r|r|r)|⟨sf,alt⟩
  · change n+1=121 at r
    have dv := (test.small_prime (p:=11) (by decide) (by omega)
      (by decide) (by decide)).2.1
    have := test.oddCase
    omega
  · change n+1=172 at r
    have := test.primes (p:=43) (by decide) (by omega)
    omega
  · change n+1=188 at r
    have := test.primes (p:=47) (by decide) (by omega)
    omega
  have dz := full (m:=n+1) (by omega) (by omega) sf cl
  rcases alt with ⟨_,o,h⟩|⟨o,h⟩
  · have odd : Odd ((n+1)/2) := Nat.odd_iff.mpr (by omega)
    have s : (n+1)/2∣Z := dvd_trans (by exact ⟨2,by omega⟩) dz
    have m := ((Nat.coprime_two_left.mpr odd).pow_left 4).mul_dvd_of_dvd_of_dvd
      (by omega : 2^4∣Z) s
    have := Nat.le_of_dvd (by omega : 0<Z) m
    omega
  have t : 64*(n+1)∣Z := ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr o)).pow_left 6
    ).mul_dvd_of_dvd_of_dvd (by have := test.oddCase;omega) dz
  have tl := Nat.le_of_dvd (by omega : 0<Z) t
  have r : (64:ℤ)*(n+1) ∣ (Z:ℤ) := by exact_mod_cast t
  rcases h with a|a|a|a|a
  · have := show n=30 by omega
    subst n
    exact (Bracket.at31 z (by omega) (by simpa using cl) sq).elim
  · have := show n=46 by omega
    subst n
    exact (Bracket.at47 z (by omega) (by simpa using cl) sq).elim
  · have := show n=56 by omega
    subst n
    have g := (U.split z (by omega) (k:=28) (test.classOf (by decide) (by decide))).1
      (fun p _ h => dvd_trans (by exact_mod_cast h : (p:ℤ)∣↑(2*28+1:ℕ)) (by omega))
    obtain ⟨v,hv⟩ := g
    exact (Bracket.at57 z (by omega) (by simpa using cl) hv).elim
  · have := show n=60 by omega
    subst n
    have g := (U.split z (by omega) (k:=30) (test.classOf (by decide) (by decide))).1
      (fun p _ h => dvd_trans (by exact_mod_cast h : (p:ℤ)∣↑(2*30+1:ℕ)) (by omega))
    obtain ⟨v,hv⟩ := g
    exact (Bracket.at61 z (by omega) (by simpa using cl) hv).elim
  omega

#print axioms IndexTest.height
end ErdosWoods.Three.Benelux.Vieta
