import Three.BeneluxQuotFinal

/-!
# Two available squarefree parts cannot fill three positions

Suppose s is odd, p divides X, and both endpoint squarefree parts are
constrained to the same two choices 1 and e. They differ, so one of
them must be e. Testing the center part modulo e as well as modulo s
can leave no third choice. The calculation is independent of X.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux.Shared

private def fails (m d : ℕ) : Bool :=
  (List.range m).all fun z => decide ((2*d*z^2)%m ≠ 2%m)

private def two (s N m e : ℕ) (mid : Bool) : Bool :=
  (List.range (N+1)).all fun d =>
    if d ∣ N ∧ ¬4 ∣ d ∧ ¬9 ∣ d ∧ ¬25 ∣ d ∧ ¬121 ∣ d ∧ (mid=true → d%4=1)
    then decide (d=1 ∨ d=e) || fails m d || fails s d
    else true

private def test (s p e : ℕ) : Bool :=
  two s (s+1) p e false && two s (s-2) e e true

private theorem verified :
    test 849 11 34 = true ∧ test 857 3 13 = true ∧ test 911 3 19 = true ∧
    test 965 3 46 = true ∧ test 1019 3 85 = true := by
  decide +kernel

private theorem good {m d : ℕ} (hm : 0 < m)
    (ok : ∃ z : ℕ, 2*d*z^2 ≡ 2 [MOD m]) : fails m d ≠ true := by
  rintro bad
  obtain ⟨z,hz⟩ := ok
  have no := of_decide_eq_true (List.all_eq_true.mp bad (z%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm)))
  apply no
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,←Nat.pow_mod,←Nat.mul_mod]
  exact hz

private theorem choices {s N m e d : ℕ} {mid : Bool} (ns : 0 < s) (nn : 0 < N)
    (nm : 0 < m) (cl : MultiplierClass s N d)
    (ok : ∃ z : ℕ, 2*d*z^2 ≡ 2 [MOD m]) (odd : mid=true → d%4=1)
    (hit : two s N m e mid = true) : d=1 ∨ d=e := by
  obtain ⟨sq,dn,res⟩ := cl
  have avoid (n : ℕ) (big : 1<n) : ¬n*n ∣ d :=
    fun h => big.ne' (Nat.isUnit_iff.mp (sq n h))
  have f := List.all_eq_true.mp hit d (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd nn dn)))
  rw [ite_eq_left ⟨dn,avoid 2 (by decide),avoid 3 (by decide),avoid 5 (by decide),
      avoid 11 (by decide),odd⟩,Bool.or_eq_true,Bool.or_eq_true] at f
  exact of_decide_eq_true ((f.resolve_right (good ns res)).resolve_right (good nm ok))

private theorem impossible {x y s p e D : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s) (lo : 2<s) (odd : s%2=1)
    (hp : p.Prime) (small : ¬8 ∣ p) (sf : Squarefree D) (split : s=2+D*p^2)
    (he : 0<e) (ok : test s p e = true) : False := by
  have px : p ∣ x+1 := by
    rcases centre_split hx lt same l m r eq sf split with h|⟨q,hq,_,qp,qx,_⟩
    · exact (small h.1).elim
    exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp qp) ▸ qx
  obtain ⟨a,b,c,ca,cb,cc,ab,bc,ac,_,_,bo,za,zc,ba,bc'⟩ :=
    residue_classes hx lt same l m r lo eq
  rw [test,Bool.and_eq_true] at ok
  have endpoint (u : ℕ) (cl : MultiplierClass s (s+1) u)
      (hit : ∃ z : ℕ, 2*u*z^2 ≡ 2 [MOD x+1]) : u=1 ∨ u=e := by
    obtain ⟨z,hz⟩ := hit
    exact choices (by omega) (by omega) hp.pos cl ⟨z,hz.of_dvd px⟩ (by simp) ok.1
  have fa := endpoint a ca za
  have fc := endpoint c cc zc
  have zb : ∃ z : ℕ, 2*b*z^2 ≡ 2 [MOD e] := by
    rcases (show a=e ∨ c=e by omega) with rfl|rfl
    · exact ba
    exact bc'
  have fb := choices (by omega) (by omega) he cb zb (fun _ => bo odd) ok.2
  omega

private theorem last_five {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (cases : s=849 ∨ s=857 ∨ s=911 ∨ s=965 ∨ s=1019) : False := by
  obtain ⟨j,k,u,v,w⟩ := verified
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact impossible (D:=7) hx lt same l m r eq (by decide) (by decide)
      (by decide) (by decide) (by decide : Nat.Prime 7).squarefree (by decide) (by decide) j
  · exact impossible (D:=95) hx lt same l m r eq (by decide) (by decide)
      (by decide) (by decide) ((Nat.squarefree_mul (by decide : Nat.Coprime 5 19)).mpr
        ⟨(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 19).squarefree⟩) (by decide) (by decide) k
  · exact impossible (D:=101) hx lt same l m r eq (by decide) (by decide)
      (by decide) (by decide) (by decide : Nat.Prime 101).squarefree (by decide) (by decide) u
  · exact impossible (D:=107) hx lt same l m r eq (by decide) (by decide)
      (by decide) (by decide) (by decide : Nat.Prime 107).squarefree (by decide) (by decide) v
  · exact impossible (D:=113) hx lt same l m r eq (by decide) (by decide)
      (by decide) (by decide) (by decide : Nat.Prime 113).squarefree (by decide) (by decide) w

theorem dividing_gap_1129 {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 1129 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,lo,eq⟩ := dividing_gap_849 hx lt same l m r
  obtain ⟨t,cases,et⟩ := dividing_gap_1129_cases hx lt same l m r
  have st := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*(x+1)*(x+2)) (eq.symm.trans et)
  refine ⟨s,?_,eq⟩
  by_contra! small
  exact last_five hx lt same l m r eq (by omega)

#print axioms dividing_gap_1129
end ErdosWoods.Three.Benelux.Shared
