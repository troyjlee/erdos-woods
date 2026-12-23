module

public import Grid.Comparison.CRTDecode
public import Grid.Comparison.CRTExcess
import Mathlib.Data.Nat.ModEq

/-!
# Every possible offset assignment reaches a checked leaf

After processing a divisor `N` of the modulus, the running sum `r` is
congruent to the putative start modulo `N` and vanishes modulo the
remaining product. The inverse checks preserve both invariants.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.CRT

private theorem select {g lo hi M w c r i : ℕ} {cs : List ℕ}
    (ok : visit g lo hi M w (c :: cs) r = true) (hi' : i < 4) :
    visit g lo hi M w cs (r + c*i) = true := by
  change (visit g lo hi M w cs r && visit g lo hi M w cs (r+c) &&
    visit g lo hi M w cs (r+c+c) && visit g lo hi M w cs (r+c+c+c)) = true at ok
  simp only [Bool.and_eq_true] at ok
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · simpa using ok.1.1.1
  · simpa using ok.1.1.2
  · rw [show r+c*2 = r+c+c by omega]
    exact ok.1.2
  · rw [show r+c*3 = r+c+c+c by omega]
    exact ok.2

theorem Splits.reaches {g M y m lo hi w N r : ℕ} {cs : List ℕ}
    (s : Splits g M y m cs) (low : lo ≤ y) (high : y ≤ hi) (small : y < M)
    (prod : M = N*m^g) (same : y ≡ r [MOD N]) (zero : m^g ∣ r)
    (ok : visit g lo hi M w cs r = true) : passes g w y = true := by
  induction s generalizing N r with
  | nil =>
    rw [one_pow,mul_one] at prod
    subst N
    have rr : r % M = y := Eq.trans (show r%M = y%M from same.symm) (Nat.mod_eq_of_lt small)
    change (Nat.ble (r%M+1) lo || Nat.ble (hi+1) (r%M) || passes g w (r%M)) = true at ok
    rw [rr] at ok
    simp only [Bool.or_eq_true,Nat.ble_eq] at ok
    exact ok.resolve_left (by omega)
  | @step f m c cs pos site other inv rest ih =>
    obtain ⟨i,hi',loc⟩ := site
    have fact : M / f^g = N*m^g := by
      rw [prod,mul_pow,mul_comm (f^g),← mul_assoc,Nat.mul_div_cancel _ (pow_pos pos g)]
    rw [fact] at other
    have nc : N ∣ c := (dvd_mul_right _ _).trans other
    have mc : m^g ∣ c := (dvd_mul_left _ _).trans other
    have cp : N.Coprime (f^g) := Nat.Coprime.of_dvd nc inv
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
    rw [mul_pow] at zero
    have zr := (dvd_mul_right _ _).trans zero
    have zm := (dvd_mul_left _ _).trans zero
    have next : y ≡ r+c*i [MOD N*f^g] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      constructor
      · have z : c*i ≡ 0 [MOD N] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left nc _)
        simpa using same.add z.symm
      · apply Nat.ModEq.add_right_cancel' i
        have dvd : f^g ∣ r+c*i+i := by
          rw [show r+c*i+i = r+(c+1)*i by ring]
          exact Nat.dvd_add zr (dvd_mul_of_dvd_left inv _)
        exact (Nat.modEq_zero_iff_dvd.mpr loc).trans (Nat.modEq_zero_iff_dvd.mpr dvd).symm
    exact ih (by rw [prod,mul_pow,mul_assoc]) next
      (Nat.dvd_add zm (dvd_mul_of_dvd_left mc _)) (select ok hi')

theorem one_sound {g L Y a i y z : ℕ} (idx : i < count) (pf : Prefix g y a (atIndex i))
    (hy : 0 < y) (lo : L ≤ y) (hi : y+3 ≤ Y) (cap : Y ≤ 2^(17*g))
    (ok : one g L Y a i z = true) : D (g-1) y ≤ y := by
  let m := a * atIndex i
  let M := m^g
  let x := unpack g M (through (i+1)) 12 m z
  let t := a^g - 3
  let u := Y - 3
  let v := M - 4
  change (Nat.ble 1 x.1 && visit g (bif Nat.ble L t then t else L)
    (bif Nat.ble u v then u else v) M x.1 x.2 0) = true at ok
  rw [Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨s,sq,dw,dr⟩ := unpack_sound pf (through_squarefree idx) dvd_rfl ok.1
  have bound' : y+3 < M := pf.crossed
  have low : (bif Nat.ble L t then t else L) ≤ y := by
    have : t ≤ y := by unfold t; have := pf.previous; omega
    cases Nat.ble L t <;> simp only [Bool.cond_true,Bool.cond_false] <;> assumption
  have high : y ≤ (bif Nat.ble u v then u else v) := by
    have hu : y ≤ u := by unfold u; omega
    have hv : y ≤ v := by unfold v; omega
    cases Nat.ble u v <;> simp only [Bool.cond_true,Bool.cond_false] <;> assumption
  have leaf := s.reaches low high (by omega) (N := 1) (one_mul M).symm
    (Nat.modEq_zero_iff_dvd.mpr (one_dvd y)) (dvd_zero _) ok.2
  exact passes_sound pf hy (hi.trans cap) sq
    (fun q hq le => (small_dvd idx hq le).trans dw)
    (fun q hq dvd => dr q hq (dvd_mul_of_dvd_left dvd _)) leaf

theorem middle_sound {g L Y a i j : ℕ} {zs : List ℕ}
    (ok : middle g L Y a i zs = true) (lo : i ≤ j) (hi : j < i+zs.length) :
    ∃ z, one g L Y a j z = true := by
  induction zs generalizing i with
  | nil => simp at hi; omega
  | cons z zs ih =>
    change (one g L Y a i z && middle g L Y a (i+1) zs) = true at ok
    rw [Bool.and_eq_true] at ok
    rw [List.length_cons] at hi
    by_cases eq : i = j
    · subst j; exact ⟨z,ok.1⟩
    · exact ih ok.2 (by omega) (by omega)

end ErdosWoods.Comparison.Four.CRT
