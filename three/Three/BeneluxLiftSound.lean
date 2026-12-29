import Three.BeneluxLiftTable
import Three.BeneluxScoreGap

/-!
# Soundness of the fixed-start residue tests

Each quotient has the form d z² for d squarefree dividing the smaller
entry and z supported on it. The Pell obstruction gives pairwise
distinct d's, and the two endpoint quotients are coprime.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared.Scan

private theorem factor_mem {n d : ℕ} (pos : 0 < n) (hi : n ≤ 1001)
    (dv : d ∣ n) : d ∈ factors n := by
  apply List.mem_flatMap.mpr
  by_cases sm : d < 32
  · exact ⟨d,List.mem_range.mpr sm,by simp [Nat.mod_eq_zero_of_dvd dv]⟩
  have sm' : n/d < 32 := by
    by_contra! h
    have t := Nat.mul_le_mul h (show 32 ≤ d by omega)
    rw [Nat.div_mul_cancel dv] at t
    omega
  refine ⟨n/d,List.mem_range.mpr sm',?_⟩
  simp [Nat.mod_eq_zero_of_dvd (Nat.div_dvd_of_dvd dv),Nat.div_div_self dv pos.ne']

private theorem choice_mem {n d : ℕ} (pos : 0 < n) (hi : n ≤ 1001)
    (dv : d ∣ n) (sf : Squarefree d) : d ∈ choices n := by
  refine List.mem_filter.mpr ⟨factor_mem pos hi dv,List.all_eq_true.mpr ?_⟩
  intro k hk
  have big : 1 < k := by simp at hk;omega
  have h : ¬ k*k ∣ d := fun f => big.ne' (Nat.isUnit_iff.mp (sf k f))
  simpa [Nat.dvd_iff_mod_eq_zero] using h

private theorem hit {x i code z : ℕ} (pos : 0 < x+i) (hi : x+i ≤ 1001)
    (zpos : 0 < z) (sub : ∀ p : ℕ, p.Prime → p ∣ z → p ∣ x+i)
    (ok : closed x code i = true) : ((x+i)*z^2)%(code%1024) ∈ vals code i := by
  simp only [closed,Bool.and_eq_true,bne_iff_ne] at ok
  have mp := Nat.pos_of_ne_zero ok.1.1
  induction z using Nat.strong_induction_on with
  | h z ih =>
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ mp),?_⟩
    by_cases unit : z=1
    · simpa [unit] using ok.1.2
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd unit
    have dv := Nat.div_dvd_of_dvd dp
    have prev := ih (z/p) (Nat.div_lt_self zpos hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd zpos dp) hp.pos)
      (fun q hq dq => sub q hq (dq.trans dv))
    have step := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ prev)
      p (factor_mem pos hi (sub p hp dp))
    rw [Nat.mod_mul_mod, mul_assoc, ←mul_pow, Nat.div_mul_cancel dp] at step
    exact step

private theorem class_data {n N U : ℕ} (pos : 0 < n) (hi : n ≤ 1001) (np : 0 < N)
    (sub : N.primeFactors ⊆ n.primeFactors) (rel : N=n*U) :
    ∃ z d : ℕ, U=z^2*d ∧ d ∈ choices n ∧ 0 < z ∧
      ∀ p : ℕ, p.Prime → p ∣ z → p ∣ n := by
  obtain ⟨z,d,e,sf⟩ := exists_sq_mul_squarefree U
  have supp (p : ℕ) (hp : p.Prime) (dp : p ∣ U) : p ∈ n.primeFactors :=
    sub (hp.mem_primeFactors (by rw [rel]; exact dvd_mul_of_dvd_right dp _) np.ne')
  refine ⟨z,d,e.symm,choice_mem pos hi ?_ sf,?_,?_⟩
  · rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff pos.ne']
    intro p hp
    exact supp p (Nat.prime_of_mem_primeFactors hp)
      (e ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _)
  · by_contra! bad
    rw [←e,Nat.eq_zero_of_le_zero bad] at rel
    simp [rel] at np
  intro p hp dp
  exact Nat.dvd_of_mem_primeFactors (supp p hp
    (e ▸ dvd_mul_of_dvd_left (dvd_pow dp (by decide)) _))

private theorem sep {a b c d u v m n : ℕ}
    (ns : ¬ IsSquare (a*b*(c*d))) (left : b=a*(u^2*m)) (right : d=c*(v^2*n)) :
    m ≠ n := by
  rintro rfl
  exact ns ⟨a*u*c*v*m,by rw [left,right]; ring⟩

private theorem passes {x y u v w a b c q : ℕ}
    (l : y=x*(u^2*a)) (m : y+1=(x+1)*(v^2*b)) (r : y+2=(x+2)*(w^2*c))
    (hu : ((x+0)*u^2)%(q%1024) ∈ vals q 0)
    (hv : ((x+1)*v^2)%(q%1024) ∈ vals q 1)
    (hw : ((x+2)*w^2)%(q%1024) ∈ vals q 2) : rejects a b c q ≠ true := by
  intro bad
  have h := List.all_eq_true.mp (List.all_eq_true.mp bad _ hu) _ hv
  rw [Bool.or_eq_true] at h
  rcases h with wrong|wrong
  · apply (bne_iff_ne.mp wrong)
    rw [Nat.mod_mul_mod, ←Nat.mod_add_mod, Nat.mod_mul_mod, Nat.mod_add_mod,
      Nat.add_zero x, mul_assoc, ←l, mul_assoc, ←m]
  · apply bne_iff_ne.mp (List.all_eq_true.mp wrong _ hw)
    rw [Nat.mod_mul_mod, ←Nat.mod_add_mod, Nat.mod_mul_mod, Nat.mod_add_mod,
      Nat.add_zero x, mul_assoc, ←l, mul_assoc, ←r]

private theorem impossible {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (hi : x < 1000) (ok : ∃ rows, clear x rows = true) : False := by
  obtain ⟨s,_,eq⟩ := dividing_gap hx lt same l m r
  obtain ⟨U,l⟩ := l
  obtain ⟨V,m⟩ := m
  obtain ⟨W,r⟩ := r
  have pos : 0 < x := by omega
  obtain ⟨_,_,cp,_⟩ := endpoint_support pos lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  obtain ⟨u,a,ha,da,up,us⟩ := class_data pos (by omega) (by omega)
    (same 0 (by decide)).symm.subset l
  obtain ⟨v,b,hb,db,vp,vs⟩ := class_data (by omega) (by omega) (by omega)
    (same 1 (by decide)).symm.subset m
  obtain ⟨w,c,hc,dc,wp,ws⟩ := class_data (by omega) (by omega) (by omega)
    (same 2 (by decide)).symm.subset r
  have cop := ((cp.of_dvd_left (show a ∣ U by rw [ha];exact dvd_mul_left _ _)).of_dvd_right
    (show c ∣ W by rw [hc];exact dvd_mul_left _ _)).gcd_eq_one
  rw [ha] at l
  rw [hb] at m
  rw [hc] at r
  have ab := sep (Overlap.positions pos lt same (i:=0) (j:=1) (by decide) (by decide)) l m
  have bc := sep (Overlap.positions pos lt same (i:=1) (j:=2) (by decide) (by decide)) m r
  have ac := sep (Overlap.positions pos lt same (i:=0) (j:=2) (by decide) (by decide)) l r
  obtain ⟨rows,test⟩ := ok
  rw [clear,Bool.and_eq_true] at test
  have t := List.all_eq_true.mp (List.all_eq_true.mp test.2 _ da) _ db
  simp only [ab,beq_iff_eq,Bool.or_eq_true,false_or] at t
  have f := List.all_eq_true.mp t _ dc
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,ac,bc,cop,ne_eq,not_true_eq_false,
    false_or,List.any_eq_true] at f
  obtain ⟨q,hq,bad⟩ := f
  have h := List.all_eq_true.mp test.1 _ hq
  simp only [Bool.and_eq_true] at h
  exact passes l m r
    (hit (by omega) (by omega) up us h.1.1)
    (hit (by omega) (by omega) vp vs h.1.2)
    (hit (by omega) (by omega) wp ws h.2) bad

end ErdosWoods.Three.Benelux.Shared.Scan

namespace ErdosWoods.Three.Benelux.Shared

/-- The residue certificate rules out every smaller start below 1000.
There is no bound on the larger start. -/
theorem dividing_start {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) : 1000 ≤ x := by
  have h : 1 < x := by
    by_contra! h
    have e : x=1 := by omega
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
    have d : q ∣ x := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
      (hq.mem_primeFactors dq (by omega)))
    exact hq.not_dvd_one (e ▸ d)
  by_contra! hi
  exact Scan.impossible h lt same l m r hi (Scan.checked h hi)

#print axioms dividing_start
end ErdosWoods.Three.Benelux.Shared
