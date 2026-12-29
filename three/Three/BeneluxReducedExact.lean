import Three.BeneluxReducedCost

/-!
# Exact four-way support and divisibility tests

Write the smaller row of gcd quotients as u,v and the larger row as r,s.
With P=uv, Q=rs and reduced gap D, the four required radical divisibilities
are against P+D, |P-D|, Q-D and Q+D. The same four neighbours test
divisibility with arbitrary multipliers and powers, without radicalizing.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

private theorem lower_shift {a b D c t P : ℕ} (ha : 0 < a)
    (step : high a b = low a b + c*D)
    (eq : P = low a b*t + a.gcd b*(high a b*D)) :
    used b a = (low a b).gcd P := by
  have iff (d : ℕ) (hd : d ∣ low a b) : d ∣ a.gcd b ↔ d ∣ P := by
    have cp := Nat.Coprime.of_dvd_left hd (primitive ha (dvd_refl (high a b))).symm
    have cd : d.Coprime D := by
      have dv : d.gcd D ∣ high a b := step.symm ▸
        dvd_add ((Nat.gcd_dvd_left d D).trans hd) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right d D) c)
      exact Nat.dvd_one.mp (cp ▸ Nat.dvd_gcd (Nat.gcd_dvd_left d D) dv : d.gcd D ∣ 1)
    rw [eq, ← Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd t)]
    exact ⟨fun h => dvd_mul_of_dvd_left h _, (cp.mul_right cd).dvd_of_dvd_mul_right⟩
  unfold used high
  rw [Nat.gcd_comm b a]
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((iff _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((iff _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)))

theorem reverse_shifts {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    used b a = (high b a).gcd (high a b * high (a+1) (b+1) - gap a b) ∧
    used (b+1) (a+1) = (high (b+1) (a+1)).gcd (high a b * high (a+1) (b+1) + gap a b) := by
  have st := steps lt
  have det : high a b * low (a+1) (b+1) = low a b * high (a+1) (b+1) + gap a b :=
    determinant lt
  have sw (x y : ℕ) : high y x = low x y := by unfold low high; rw [Nat.gcd_comm]
  rw [sw a b,sw (a+1) (b+1)]
  constructor
  · apply lower_shift (t := high (a+1) (b+1)) ha st.1
    apply Nat.sub_eq_of_eq_add
    calc high a b * high (a+1) (b+1) =
           high a b * low (a+1) (b+1) + a.gcd b * (high a b * gap a b) := by
              rw [st.2]; ring
         _ = _ := by rw [det]; ring
  · apply lower_shift (t := high a b) (by omega : 0 < a+1) st.2
    calc high a b * high (a+1) (b+1) + gap a b =
           low a b * high (a+1) (b+1) + gap a b +
             (a+1).gcd (b+1) * (high (a+1) (b+1) * gap a b) := by
              rw [st.1]; ring
         _ = _ := by rw [←det]; ring

private theorem inclusion {a b P : ℕ} (ha : 0 < a) (hb : 0 < b)
    (shift : used a b = (high a b).gcd P) :
    b.primeFactors ⊆ a.primeFactors ↔ rad (high a b) ∣ P := by
  have pos : 0 < high a b := Nat.pos_of_mul_pos_left
    ((high_mul a b).symm ▸ hb : 0 < a.gcd b * high a b)
  constructor
  · intro sub
    have s : (high a b).primeFactors ⊆ P.primeFactors ∨ P = 0 := by
      by_cases hp : P = 0
      · exact Or.inr hp
      left
      intro p mem
      obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp mem
      have pb := pd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b))
      have pa := Nat.dvd_of_mem_primeFactors (sub (Nat.mem_primeFactors.mpr ⟨pr,pb,hb.ne'⟩))
      have d : p ∣ used a b := Nat.dvd_gcd pd (Nat.dvd_gcd pa pb)
      rw [shift] at d
      exact Nat.mem_primeFactors.mpr ⟨pr,d.trans (Nat.gcd_dvd_right _ _),hp⟩
    rcases s with s|s
    · exact (Finset.prod_dvd_prod_of_subset _ _ id s).trans (Nat.prod_primeFactors_dvd _)
    · rw [s]; exact dvd_zero _
  · intro h p mem
    obtain ⟨pr,pb,_⟩ := Nat.mem_primeFactors.mp mem
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,ha.ne'⟩
    rw [← high_mul a b] at pb
    apply dvd_trans _ (Nat.gcd_dvd_left a b)
    rcases pr.dvd_mul.mp pb with d|d
    · exact d
    have hit : p ∣ rad (high a b) :=
      Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨pr,d,pos.ne'⟩)
    have e := Nat.dvd_gcd d (hit.trans h)
    rw [←shift] at e
    exact e.trans (Nat.gcd_dvd_right _ _)

/-- Four tests on the two products and their determinant are necessary and
sufficient. They test both lost and gained prime factors. -/
theorem support_iff {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    (a.primeFactors = b.primeFactors ∧ (a+1).primeFactors = (b+1).primeFactors) ↔
    (rad (high a b) ∣ base a b + gap a b ∧
     rad (high (a+1) (b+1)) ∣ distance a b ∧
     rad (low a b) ∣ high a b * high (a+1) (b+1) - gap a b ∧
     rad (low (a+1) (b+1)) ∣ high a b * high (a+1) (b+1) + gap a b) := by
  have sw (x y : ℕ) : low x y = high y x := by unfold low high; rw [Nat.gcd_comm]
  rw [sw a b, sw (a+1) (b+1), ←inclusion ha (ha.trans lt) (shifts ha lt).1,
    ←inclusion (by omega) (by omega) (shifts ha lt).2,
    ←inclusion (ha.trans lt) ha (reverse_shifts ha lt).1,
    ←inclusion (by omega) (by omega) (reverse_shifts ha lt).2]
  exact ⟨fun h => ⟨h.1.symm.subset,h.2.symm.subset,h.1.subset,h.2.subset⟩,
    fun h => ⟨Finset.Subset.antisymm h.2.2.1 h.1,Finset.Subset.antisymm h.2.2.2 h.2.1⟩⟩

private theorem gcd_scale (r g m k : ℕ) :
    r ∣ m*g^k ↔ r ∣ m*(r.gcd g)^k := by
  by_cases h : k = 0
  · simp [h]
  rw [← Nat.pow_gcd_pow, ← Nat.gcd_mul_left]
  exact ⟨fun d => Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow_self _ h) _) d,
    fun d => d.trans (Nat.gcd_dvd_right _ _)⟩

private theorem weighted {a b P : ℕ} (ha : 0 < a) (m k : ℕ)
    (shift : used a b = (high a b).gcd P) :
    b ∣ m*a^(k+1) ↔ high a b ∣ m*P^k := by
  have eq : m*a^(k+1) = a.gcd b * ((m*(a.gcd b)^k) * low a b^(k+1)) := by
    calc m*a^(k+1) = m*(a.gcd b * low a b)^(k+1) := by rw [low_mul]
         _ = _ := by rw [mul_pow, pow_succ]; ring
  have dv : b ∣ m*a^(k+1) ↔ high a b ∣ m*(a.gcd b)^k := by
    have c := (primitive ha (dvd_refl (high a b))).pow_right (k+1)
    rw [eq]
    conv_lhs => lhs; rw [← high_mul a b]
    exact ⟨fun d => c.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left
      (Nat.gcd_pos_of_pos_left b ha) d),
      fun d => mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left d _)⟩
  unfold used at shift
  rw [dv, gcd_scale (high a b) (a.gcd b), gcd_scale (high a b) P, shift]

/-- Each power test can be transported to its corresponding neighbour,
including arbitrary integer multipliers and arbitrary heights. -/
theorem powers {a b : ℕ} (ha : 0 < a) (lt : a < b) (m k : ℕ) :
    (b ∣ m*a^(k+1) ↔ high a b ∣ m*(base a b + gap a b)^k) ∧
    (b+1 ∣ m*(a+1)^(k+1) ↔ high (a+1) (b+1) ∣ m*distance a b^k) ∧
    (a ∣ m*b^(k+1) ↔ low a b ∣ m*(high a b * high (a+1) (b+1) - gap a b)^k) ∧
    (a+1 ∣ m*(b+1)^(k+1) ↔ low (a+1) (b+1) ∣ m*(high a b * high (a+1) (b+1) + gap a b)^k) := by
  have sw (x y : ℕ) : low x y = high y x := by unfold low high; rw [Nat.gcd_comm]
  rw [sw a b,sw (a+1) (b+1)]
  exact ⟨weighted ha m k (shifts ha lt).1, weighted (by omega) m k (shifts ha lt).2,
    weighted (ha.trans lt) m k (reverse_shifts ha lt).1,
    weighted (by omega) m k (reverse_shifts ha lt).2⟩

#print axioms support_iff
#print axioms powers
end ErdosWoods.Three.Benelux.Reduced
