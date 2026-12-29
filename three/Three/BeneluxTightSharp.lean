import Three.BeneluxTightBalance

/-!
# Second square–cube comparison across both gaps

For d = ±1 or ±2, put k = X²/Y and N = (3k−d)Y−(k−3d)X.
We have Y+d ∣ dN and gcd(X,Y) ∣ N, so 4N/(Y+d) is an integer
multiple of gcd(X,Y). Scaling X, Y, k, d and N/(Y+d) by 16
makes the auxiliary coefficients integral in both orientations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Tight

private theorem clear {x y b d N : ℕ} (pd : 0 < d) (le : d ≤ 2)
    (near : y+d=b ∨ b+d=y) (gg : Nat.gcd x y ∣ N) (bb : b ∣ d*N) :
    ∃ M, Nat.gcd x y ∣ M ∧ b*M = 4*N := by
  let g := Nat.gcd x y
  have gb : Nat.gcd g b ∣ d := by
    have gy := (Nat.gcd_dvd_left g b).trans (Nat.gcd_dvd_right x y)
    have gz := Nat.gcd_dvd_right g b
    rcases near with h|h
    · rw [show d=b-y by omega]; exact Nat.dvd_sub gz gy
    · rw [show d=y-b by omega]; exact Nat.dvd_sub gy gz
  have both : g*b ∣ d*(d*N) := by
    rw [←Nat.gcd_mul_lcm]
    exact mul_dvd_mul gb (Nat.lcm_dvd (dvd_mul_of_dvd_right gg _) bb)
  have four : g*b ∣ 4*N := by
    rw [←mul_assoc] at both
    have dv : d*d ∣ 4 := by rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> decide
    exact both.trans (Nat.mul_dvd_mul dv dvd_rfl)
  obtain ⟨u,hu⟩ := four
  exact ⟨g*u,dvd_mul_right _ _,by rw [hu];ring⟩

private theorem relation {x y k a b d : ℕ} (large : 100000*x ≤ y)
    (pd : 0 < d) (le : d ≤ 2) (hk : 1000 ≤ k) (sq : x^2=y*k)
    (cube : b ∣ a^3) (sep : x+d=a ∧ y+d=b ∨ a+d=x ∧ b+d=y) :
    ∃ M, Nat.gcd x y ∣ M ∧
      ((y+d)*M+4*d*y+4*k*x = 12*(k*y+d*x) ∨
        y*M+4*(k+3*d)*x = 4*(3*k+d)*y+d*M) := by
  have gx := Nat.gcd_dvd_left x y
  have gy := Nat.gcd_dvd_right x y
  have kx := Nat.mul_le_mul_left k large
  have ky := Nat.mul_le_mul_right y (by omega : d ≤ k)
  have dx := Nat.mul_le_mul_right x (by omega : d ≤ k)
  rcases sep with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let N := 3*(k*y+d*x)-(d*y+k*x)
    have eq : N+(d*y+k*x) = 3*(k*y+d*x) :=
      Nat.sub_add_cancel (by nlinarith only [kx,ky, Nat.zero_le (d*x),Nat.zero_le (k*x)])
    have e : d*N + (y+d)*(k*x+d^2) = (x+d)^3 := by
      nlinarith only [congrArg (fun z => d*z) eq,congrArg (fun z => x*z) sq,
        congrArg (fun z => d*z) sq]
    have dv := (Nat.dvd_add_iff_left (dvd_mul_right (y+d) (k*x+d^2))).mpr (e.symm ▸ cube)
    have dN : Nat.gcd x y ∣ N :=
      Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right gy _)
        (dvd_mul_of_dvd_right gx _)) _) (dvd_add (dvd_mul_of_dvd_right gy _)
        (dvd_mul_of_dvd_right gx _))
    obtain ⟨M,g,w⟩ := clear pd le (.inl rfl) dN dv
    exact ⟨M,g,.inl (by nlinarith only [eq,w])⟩
  · let N := (3*k+d)*(b+d)-(k+3*d)*(a+d)
    have eq : N+(k+3*d)*(a+d) = (3*k+d)*(b+d) :=
      Nat.sub_add_cancel (by nlinarith only [kx,dx,Nat.zero_le (d*(b+d)),Nat.zero_le (k*(a+d))])
    have e : d*N + a^3 = b*(k*(a+d)+d^2) := by
      nlinarith only [congrArg (fun z => d*z) eq,congrArg (fun z => a*z) sq,
        congrArg (fun z => d*z) sq]
    have dv := (Nat.dvd_add_iff_left cube).mpr (e.symm ▸ dvd_mul_right _ _)
    have dN : Nat.gcd (a+d) (b+d) ∣ N :=
      Nat.dvd_sub (dvd_mul_of_dvd_right gy _) (dvd_mul_of_dvd_right gx _)
    obtain ⟨M,g,w⟩ := clear pd le (.inr rfl) dN dv
    exact ⟨M,g,.inr (by nlinarith only [eq,w])⟩

private theorem scaled {x y k a b d : ℕ} (hx : 0 < x) (large : 100000*x ≤ y)
    (pd : 0 < d) (le : d ≤ 2) (hk : 1000 ≤ k) (sq : x^2=y*k)
    (cube : b ∣ a^3) (sep : x+d=a ∧ y+d=b ∨ a+d=x ∧ b+d=y) :
    400*y^4 ≤ 46128*x^5 := by
  obtain ⟨M,g,rel⟩ := relation large pd le hk sq cube sep
  have div : y ∣ (Nat.gcd x y)^2 := by
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (by rw [sq]; exact dvd_mul_right _ _) (dvd_pow_self _ (by decide))
  have de : 16*y ∣ (4*M)^2 := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul_left _ (div.trans (pow_dvd_pow_of_dvd g _))
  have dz : 16*y ∣ (4*M)*(16*x) := by
    have d₁ : y ∣ M*x :=
      div.trans (by rw [pow_two]; exact Nat.mul_dvd_mul g (Nat.gcd_dvd_left _ _))
    have h := dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left 16 d₁) 4
    convert h using 1
    ring
  obtain ⟨E,hE⟩ := de
  obtain ⟨Z,hZ⟩ := dz
  have bound := balance (k:=16*k) (D:=16*d) (by omega : 0 < 16*x)
    (by omega : 100000*(16*x) ≤ 16*y) (by nlinarith only [sq]) (by omega) (by omega) (by omega)
    hE.symm hZ.symm (by
      rcases rel with r|r
      · left; nlinarith only [r]
      · right; nlinarith only [r])
  nlinarith only [bound]

/-- Second square–cube estimate at any pair of distinct positions. -/
theorem square_cube_sharp {x y i j : ℕ} (hx : 0 < x) (lt : x < y) (high : 2^87 ≤ y)
    (hi : i < 3) (hj : j < 3) (ne : i ≠ j)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) :
    y^4 ≤ 2^7*x^5 := by
  have coarse := square_cube hx lt (by omega) hi hj ne sq cube
  have big : 1000 ≤ x := by
    by_contra! l
    have := (Nat.pow_le_pow_left high 3).trans (coarse.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l.le 4)))
    omega
  obtain ⟨k,hk⟩ := sq
  have wide : 1000 ≤ k := by
    have upper : (y+i)^3 ≤ 2^15*(x+i)^4 := by
      calc
        _ ≤ (2*y)^3 := Nat.pow_le_pow_left (by omega) _
        _ ≤ 8*(2^12*x^4) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ coarse
        _ ≤ _ := by
          rw [←mul_assoc]
          exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by omega) _)
    have cost : y+i ≤ 2^15*k^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (y+i)^2)
      calc
        _ = (y+i)^3 := by ring
        _ ≤ 2^15*(x+i)^4 := upper
        _ = (y+i)^2*(2^15*k^2) := by
          rw [show (x+i)^4=((x+i)^2)^2 by ring, hk]; ring
    by_contra! l
    have := cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l.le 2))
    omega
  have bound : 400*(y+i)^4 ≤ 46128*(x+i)^5 := by
    by_cases large : 100000*(x+i) ≤ y+i
    · rcases lt_or_gt_of_ne ne with t|t
      · exact scaled (d:=j-i) (by omega) large (by omega) (by omega) wide hk cube
          (.inl ⟨by omega, by omega⟩)
      · exact scaled (d:=i-j) (by omega) large (by omega) (by omega) wide hk cube
          (.inr ⟨by omega, by omega⟩)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < y+i)
    calc
      _ = 400*(y+i)^5 := by ring
      _ ≤ 400*(100000*(x+i))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (y+i)*(46128*(x+i)^5) := by
        rw [mul_pow, ←mul_assoc,←mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 500^5*400)
  calc
    _ = 500^5*(400*y^4) := by ring
    _ ≤ 500^5*(46128*(x+i)^5) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : y ≤ y+i) 4)).trans bound)
    _ = 46128*(500*(x+i))^5 := by ring
    _ ≤ 46128*(501*x)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 500^5*400*(2^7*x^5) := by
      rw [mul_pow,←mul_assoc,←mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

#print axioms square_cube_sharp
end ErdosWoods.Three.Benelux.Tight
