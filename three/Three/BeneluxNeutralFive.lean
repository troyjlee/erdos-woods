import Three.BeneluxNeutral44
import Three.BeneluxTightFilter
import Three.BeneluxTripleSixteen
import Three.BeneluxTightDyadic

/-!
# Eliminating an unchanged factor of five

A residual at least 5^43 at the square forces 2^180 ≤ y < 2^250.
This puts the multiplier gcd(X,Y)^2/Y strictly between 10 and 22.
In this range the positions must be opposite endpoints, where the
multiplier is 6 or 10 modulo 16.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 41000000
namespace ErdosWoods.Three.Benelux.Aligned

private theorem square_id {X Y K R : ℕ}
    (hy : 0 < Y) (sq : X^2 = Y*K) (eq : (X.gcd Y)^87 = X*Y^43*R) :
    ((X.gcd Y)^2/Y)^87 = K*R^2 := by
  have div : Y ∣ (X.gcd Y)^2 := by
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd ⟨K,sq⟩ (dvd_pow_self _ (by decide))
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=87) hy)
  calc
    _ = ((X.gcd Y)^2)^87 := by rw [←mul_pow,Nat.mul_div_cancel' div]
    _ = (X*Y^43*R)^2 := by rw [Nat.pow_right_comm,eq]
    _ = _ := by rw [mul_pow,mul_pow,sq]; ring

private theorem lower_k {x y i K : ℕ} (high : 2^180 ≤ y)
    (hi : i < 3) (low : y^4 ≤ 2^7*x^5) (eq : (x+i)^2 = (y+i)*K) : 2^100 ≤ K := by
  have py : 0 < y := by omega
  have h : (2^180)^3 ≤ 2^19*K^5 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=5) py)
    calc
      _ ≤ y^5*y^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
      _ = (y^4)^2 := by ring
      _ ≤ (2^7*x^5)^2 := Nat.pow_le_pow_left low _
      _ ≤ (2^7*(x+i)^5)^2 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
      _ = (2^7)^2*((y+i)*K)^5 := by rw [mul_pow,←eq,Nat.pow_right_comm (x+i)]
      _ ≤ (2^7)^2*((2*y)*K)^5 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
      _ = _ := by ring
  by_contra! l
  have b := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l.le 5))
  revert b
  decide

private theorem upper_k {x y i K R : ℕ} (hx : 0 < x) (lt : x < y) (hi : i < 3)
    (high : 2^180 ≤ y) (top : y < 2^250) (eq : (x+i)^2 = (y+i)*K)
    (pr : 2^99 ≤ R) (trade : x^162017*R^40217 < 2^3498879*y^130990) : K < 2^160 := by
  have off : 2^3498879 ≤ R^40217 := by
    apply le_trans _ (Nat.pow_le_pow_left pr _)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have h : x^162017 < y^130990 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^3498879)
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ off) trade
  have large : 2 ≤ x := by
    by_contra! bad
    have q := (Nat.pow_le_pow_left (by omega : x+i ≤ 3) 2)
    have t : y+i ≤ (x+i)^2 := Nat.le_of_dvd (Nat.pow_pos (by omega)) ⟨_,eq⟩
    omega
  have cost : x^162017*1^0 < 2^0*y^130990 := by simpa using h
  have cap : y*K ≤ (2*x)^2 := by
    exact (Nat.mul_le_mul_right _ (by omega : y ≤ y+i)).trans
      (eq.symm.le.trans (Nat.pow_le_pow_left (by omega) _))
  have tiny : y^1 ≤ 2^250*x^0 := by simpa using top.le
  have res := Tight.sieve (c:=81008) (H:=160) (m:=0) hx (hx.trans lt) (by decide)
    cost cap tiny (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simpa using res

private theorem no_five_square {x y i j R : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (ij : i ≠ j)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3)
    (low : y^4 ≤ 2^7*x^5) (cross : x%8 ≠ y%8)
    (eq : ((x+i).gcd (y+i))^87 = (x+i)*(y+i)^43*R)
    (trade : x^162017*R^40217 < 2^3498879*y^130990)
    (ru : R < 2^102) (rl : 2^99 ≤ R) : False := by
  have cost := Nat.pow_le_pow_left rl 40217
  rw [←pow_mul] at cost
  have t := lt_of_le_of_lt (Nat.mul_le_mul_left _ cost) trade
  have high : 2^180 ≤ y := by
    by_contra! small
    exact short (by decide) t low small (by decide)
  have bad (h : y^9 ≤ 2^10*x^11) : False := by
    have z := cutoff (h:=0) (hx.trans lt) (by decide) t h (by decide)
    omega
  have top := (Tight.uniform_height hx lt hi hj ij sq cube).resolve_right bad
  have sep : i+2=j ∨ j+2=i := by
    by_contra ne
    exact bad (Tight.adjacent hx (by omega) hi (by omega) sq cube)
  have res := (crossed_multiplier hx (hx.trans lt) same hi hj sep sq cube cross).1
  obtain ⟨K,sk⟩ := sq
  have kl := lower_k high hi low sk
  have ku := upper_k hx lt hi high top sk rl trade
  let B := ((x+i).gcd (y+i))^2/(y+i)
  have id : B^87 = K*R^2 := square_id (by omega) sk eq
  have bl : 10 < B := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 87 ≠ 0)).mp
    rw [id]
    exact lt_of_lt_of_le (by decide : 10^87 < 2^100*(2^99)^2)
      (Nat.mul_le_mul kl (Nat.pow_le_pow_left rl _))
  have bu : B < 22 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 87 ≠ 0)).mp
    rw [id]
    exact lt_of_le_of_lt (Nat.mul_le_mul ku.le (Nat.pow_le_pow_left ru.le _))
      (by decide : 2^160*(2^102)^2 < 22^87)
  change B%16 = _ at res
  split at res <;> omega

private theorem keeps {X Y p : ℕ} (hp : Nat.Prime p) (dv : p ∣ equalPart X Y) :
    p ∈ X.primeFactors ∧ X.factorization p = Y.factorization p := by
  unfold equalPart at dv
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff _).mp dv
  have hit := Finset.mem_filter.mp hq
  have eq := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hit.1)).mp (hp.dvd_of_dvd_pow h)
  exact eq.resolve_left hp.ne_one |>.symm ▸ hit

private theorem isolate {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) (low : y^4 ≤ 2^7*x^5) :
    ∃ R, ((x+i).gcd (y+i))^87 = (x+i)*(y+i)^43*R ∧
      (equalPart (x+i) (y+i))^43 ≤ R ∧
      x^162017*R^40217 < 2^3498879*y^130990 ∧ R < 2^102 ∧
      equalPart (x+j) (y+j) < 5 ∧ equalPart (x+k) (y+k) < 3 := by
  obtain ⟨R,eq⟩ := joint_power (by decide : 0 < 2) (by decide) sq back.1
  have a := part (by omega) (by omega) (Or.inl rfl) sq back.1
  have b := part (by omega) (by omega) (Or.inr (.inl rfl)) cube back.2.1
  have c := part (by omega) (by omega) (Or.inr (.inr rfl)) seven back.2.2
  have cost : R*(x+i)^1*(y+i)^43 ≤ ((x+i).gcd (y+i))^87 := by
    rw [eq,mul_assoc,mul_comm R]
  have result := joint hx lt hi hj hk ij jk ik cost b c
  have pay : equalPart (x+i) (y+i)^43 ≤ R := by
    rw [eq,mul_assoc,mul_comm ((equalPart _ _)^_)] at a
    exact Nat.le_of_mul_le_mul_left a (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have pr : 0 < R := lt_of_lt_of_le (Nat.pow_pos part_pos) pay
  let S := equalPart (x+j) (y+j)
  let T := equalPart (x+k) (y+k)
  let M := R^40217*(S^86)^26709*(T^258)^11397
  have total : M < 2^4100000 := by
    by_contra! ge
    have t := lt_of_le_of_lt (Nat.mul_le_mul_left _ ge) result
    rcases Tight.uniform_height hx lt hi hj ij sq cube with small|slope
    · exact short (by decide) t low small (by decide)
    have bad := cutoff (h:=0) (hx.trans lt) (by decide) t slope (by decide)
    omega
  have ps : 0 < (S^86)^26709 := Nat.pow_pos (Nat.pow_pos part_pos)
  have pt : 0 < (T^258)^11397 := Nat.pow_pos (Nat.pow_pos part_pos)
  have qr : 0 < R^40217 := Nat.pow_pos pr
  have r : R^40217 ≤ M := (Nat.le_mul_of_pos_right _ ps).trans (Nat.le_mul_of_pos_right _ pt)
  refine ⟨R,by simpa only [show 2-1=1 from rfl,pow_one] using eq,pay,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ r) result,?_,?_,?_⟩
  · by_contra! ge
    apply total.not_ge
    apply le_trans _ ((Nat.pow_le_pow_left ge 40217).trans r)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  · by_contra! ge
    have q : (S^86)^26709 ≤ M :=
      (Nat.le_mul_of_pos_left _ qr).trans (Nat.le_mul_of_pos_right _ pt)
    apply total.not_ge
    apply le_trans _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_left
      ((show 2^2 ≤ 5 by decide).trans ge) 86) 26709).trans q)
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  · by_contra! ge
    have q : (T^258)^11397 ≤ M := Nat.le_mul_of_pos_left _ (Nat.mul_pos qr ps)
    apply total.not_ge
    have paid := (show 2^360 ≤ 3^258 by decide).trans (Nat.pow_le_pow_left ge 258)
    apply le_trans _ ((Nat.pow_le_pow_left paid 11397).trans q)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)

theorem no_five {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) :
    ¬5 ∣ equalPart (x+i) (y+i) * equalPart (x+j) (y+j) * equalPart (x+k) (y+k) := by
  have high := (Tight.height hx lt same hi hj hk ij jk ik sq cube seven).1
  have low := Tight.square_cube_sharp hx lt high.le hi hj ij sq cube
  obtain ⟨R,eq,pay,trade,ru,b,c⟩ := isolate hx lt hi hj hk ij jk ik sq cube seven back low
  intro dv
  rcases (Nat.prime_five.dvd_mul.mp dv) with u|u
  · rcases Nat.prime_five.dvd_mul.mp u with t|t
    · obtain ⟨hit,five⟩ := keeps Nat.prime_five t
      have cross : x%8 ≠ y%8 :=
        fun al => odd_change hx lt same hi hj hk ij jk ik sq cube seven back al i hi 5 hit
          (by decide) five
      have rl := (show 2^99 ≤ 5^43 by decide).trans
        ((Nat.pow_le_pow_left (Nat.le_of_dvd part_pos t) 43).trans pay)
      exact no_five_square hx lt same hi hj ij sq cube low cross eq trade ru rl
    exact b.not_ge (Nat.le_of_dvd part_pos t)
  exact c.not_ge ((by decide : 3 ≤ 5).trans (Nat.le_of_dvd part_pos u))

#print axioms no_five

private theorem two_part {X Y : ℕ} (hx : 0 < X)
    (res : X%8 ≠ 4) (small : equalPart X Y ≤ 5) (d : 2 ∣ equalPart X Y) :
    X%4 = 2 ∧ equalPart X Y = 2 := by
  obtain ⟨p,h⟩ := keeps Nat.prime_two d
  have two := Nat.dvd_of_mem_primeFactors p
  have dv : equalPart X Y ∣ X := by
    unfold equalPart
    calc
      _ ∣ ∏ p ∈ X.primeFactors, p^X.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      _ = X := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  have n : ¬4 ∣ X := by
    intro four
    have high : 3 ≤ X.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp (by omega)
    have paid : 2^(X.factorization 2) ∣ equalPart X Y :=
      Finset.dvd_prod_of_mem (fun q => q^(X.factorization q)) (Finset.mem_filter.mpr ⟨p,h⟩)
    have big := (Nat.pow_le_pow_right (by decide : 0 < 2) high).trans (Nat.le_of_dvd part_pos paid)
    omega
  have ne : ¬4 ∣ equalPart X Y := fun bad => n (bad.trans dv)
  omega

private theorem four_case {x a b c i j k : ℕ}
    (hi : i < 3) (hj : j < 3) (hk : k < 3) (ij : i ≠ j) (ik : i ≠ k)
    (f : 2 ∣ a → (x+i)%4 = 2 ∧ a = 2)
    (g : 2 ∣ b → (x+j)%4 = 2 ∧ b = 2)
    (h : 2 ∣ c → (x+k)%4 = 2 ∧ c = 2)
    (even : 2 ∣ a) (eq : a*b*c = 4) : False := by
  obtain ⟨m,rfl⟩ := f even
  rw [mul_assoc] at eq
  rcases Nat.prime_two.dvd_mul.mp (by omega : 2 ∣ b*c) with t|t
  · have := (g t).1
    omega
  have := (h t).1
  omega

/-- Across all three positions, the unchanged prime powers multiply
to at most three. The bound is uniform in the six placements. -/
theorem neutral_three {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) :
    equalPart (x+i) (y+i) * equalPart (x+j) (y+j) * equalPart (x+k) (y+k) ≤ 3 := by
  have small := neutral_bound hx lt same hi hj hk ij jk ik sq cube seven back
  have five := no_five hx lt same hi hj hk ij jk ik sq cube seven back
  have res := (Tight.residues_44 hx lt same hi hj hk ij jk ik sq cube seven back).1
  let a := equalPart (x+i) (y+i)
  let b := equalPart (x+j) (y+j)
  let c := equalPart (x+k) (y+k)
  have pa : 0 < a := part_pos
  have pb : 0 < b := part_pos
  have pc : 0 < c := part_pos
  have ab : a*b ≤ 5 := (Nat.le_mul_of_pos_right _ pc).trans small
  have f := two_part (X:=x+i) (Y:=y+i) (by omega) (by omega)
    ((Nat.le_mul_of_pos_right _ pb).trans ab)
  have g := two_part (X:=x+j) (Y:=y+j) (by omega) (by omega)
    ((Nat.le_mul_of_pos_left _ pa).trans ab)
  have h := two_part (X:=x+k) (Y:=y+k) (by omega) (by omega)
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pa pb)).trans small)
  by_contra! large
  change a*b*c ≤ 5 at small
  change ¬ 5 ∣ a*b*c at five
  change 3 < a*b*c at large
  have he : a*b*c = 4 := by omega
  rcases Nat.prime_two.dvd_mul.mp (by omega : 2 ∣ a*b*c) with u|u
  · rcases Nat.prime_two.dvd_mul.mp u with v|v
    · exact four_case hi hj hk ij ik f g h v he
    · exact four_case hj hi hk ij.symm jk g f h v (by rw [mul_comm b,he])
  exact four_case hk hi hj ik.symm jk.symm h f g u (by rw [mul_assoc,mul_comm,he])

#print axioms neutral_three

/-- A prime whose multiplicity stays fixed occurs just once on each
side. It is two in the aligned case, or three away from the seventh
power in the crossed case. -/
theorem neutral_location {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) :
    ∀ s < 3, ∀ p ∈ (x+s).primeFactors,
      (x+s).factorization p = (y+s).factorization p →
      (x+s).factorization p = 1 ∧
      ((p=2 ∧ x%8 = y%8) ∨ (p=3 ∧ x%8 ≠ y%8 ∧ s ≠ k)) := by
  intro s hs p hp eq
  have top := neutral_three hx lt same hi hj hk ij jk ik sq cube seven back
  have small : equalPart (x+s) (y+s) ≤ 3 := by
    have ab := le_trans (Nat.le_mul_of_pos_right _ part_pos) top
    rcases (show s=i ∨ s=j ∨ s=k by omega) with rfl|rfl|rfl
    · exact (Nat.le_mul_of_pos_right _ part_pos).trans ab
    · exact (Nat.le_mul_of_pos_left _ part_pos).trans ab
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos part_pos part_pos)).trans top
  have pp := (Nat.prime_of_mem_primeFactors hp).two_le
  have hit := Nat.le_of_dvd part_pos (hit_part hp eq)
  have one : (x+s).factorization p = 1 := by
    have dv : p^((x+s).factorization p) ∣ equalPart (x+s) (y+s) :=
      Finset.dvd_prod_of_mem (fun q => q^((x+s).factorization q)) (Finset.mem_filter.mpr ⟨hp,eq⟩)
    rw [←Nat.support_factorization,Finsupp.mem_support_iff] at hp
    by_contra bad
    have lower := (Nat.pow_le_pow_left pp 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ (x+s).factorization p))
    exact (by decide : ¬2^2 ≤ 3) (lower.trans ((Nat.le_of_dvd part_pos dv).trans small))
  refine ⟨one,?_⟩
  rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
  · left
    have fx := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (by omega : x+s ≠ 0)
    have fy := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (by omega : y+s ≠ 0)
    have a := Nat.dvd_of_mem_primeFactors hp
    have b := Nat.dvd_of_mem_primeFactors ((same s hs).subset hp)
    have r := triple_mod_eight hx (hx.trans lt) same
    omega
  refine .inr ⟨rfl,fun al => odd_change hx lt same hi hj hk ij jk ik sq cube seven back al
    s hs 3 hp (by decide) eq,?_⟩
  intro se
  have high := (Tight.height hx lt same hi hj hk ij jk ik sq cube seven).1
  have low := Tight.square_cube_sharp hx lt high.le hi hj ij sq cube
  obtain ⟨_,_,_,_,_,_,c⟩ := isolate hx lt hi hj hk ij jk ik sq cube seven back low
  rw [se] at hit
  exact c.not_ge hit

#print axioms neutral_location

end ErdosWoods.Three.Benelux.Aligned
