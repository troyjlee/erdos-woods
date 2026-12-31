import Three.BeneluxTenthNormalized

/-!
# Recovering a quotient at a normalized prime power

If h = N + δ divides δV + N, it also divides δⁱV + Nⁱ for
every odd i. This can be divided by a common factor M coprime to h.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

theorem recover_power {N h V C M t δ : ℕ} (k : ℕ) (hn : N+δ=h)
    (form : h∣δ*V+N) (prod : V=M*C) (shift : N^(2*k+1)=M*t)
    (co : h.Coprime M) : h∣δ^(2*k+1)*C+t := by
  have h2 : N^2 ≡ δ^2 [MOD h] := by
    apply Nat.ModEq.add_right_cancel' (N*δ)
    rw [show N^2+N*δ=h*N by rw [←hn];ring,
      show δ^2+N*δ=h*δ by rw [←hn];ring]
    simp [Nat.ModEq]
  have h5 : N^(2*k+1) ≡ δ^(2*k)*N [MOD h] := by
    rw [pow_succ,pow_mul,pow_mul]
    exact (h2.pow k).mul_right N
  apply co.dvd_of_dvd_mul_left
  rw [mul_add, mul_left_comm M _ C, ←prod, ←shift]
  apply ((h5.add_left (δ^(2*k+1)*V)).dvd_iff (dvd_refl h)).mpr
  rw [show δ^(2*k+1)*V+δ^(2*k)*N = δ^(2*k)*(δ*V+N) by rw [pow_succ];ring]
  exact dvd_mul_of_dvd_right form _

theorem recover_small {h C t : ℕ} (d : h∣C+t)
    (cp : 0<C) (small : C≤h) : h-t%h = C := by
  have dh : h∣C+t%h := ((Nat.mod_modEq t h).add_left C |>.dvd_iff (dvd_refl h)).mpr d
  have lt := Nat.mod_lt t (by omega : 0<h)
  have ge := Nat.le_of_dvd (by omega : 0<C+t%h) dh
  by_contra ne
  have hi := Nat.le_of_dvd (by omega : 0<C+t%h-h) (Nat.dvd_sub dh (dvd_refl h))
  omega

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
