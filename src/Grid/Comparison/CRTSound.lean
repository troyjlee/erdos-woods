module

public import Grid.Comparison.CRTPairs
public import Grid.Comparison.CRTVisit
public import Grid.Comparison.FourLater

/-!
# Soundness of complete CRT interval certificates

The divisor field gives an upper bound for the final prime of a
descending prefix. The sorted prime table then places it in exactly
one of three ranges. The crossing test, the explicit CRT sweep and
the two-power separation certificate address the three ranges.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.CRT

private theorem strict {g y a p : ℕ} (pf : Prefix g y a p) (hy : 0 < y) : p < a := by
  have le := pf.least.trans (Nat.minFac_le_of_dvd pf.lower (dvd_refl a))
  refine le.lt_of_ne ?_
  intro eq
  subst p
  have hp := pf.prime
  obtain ⟨i,hi,dv⟩ := pf.places _ hp (dvd_mul_right _ _)
  have eq : a ^ (g * (a*a).factorization a) = (a*a)^g := by
    rw [Nat.factorization_mul hp.ne_zero hp.ne_zero,Finsupp.add_apply,
      hp.factorization_self, ← sq, ← pow_mul,mul_comm g]
  rw [eq] at dv
  have := Nat.le_of_dvd (by omega : 0 < y+i) dv
  have := pf.crossed
  omega

private theorem location {g y a p q : ℕ} (pf : Prefix g y a p)
    (hq : q.Prime) (dv : q ∣ a*p) : ∃ i < 4, q^g ∣ y+i := by
  have pos := Nat.mul_ne_zero (by have := pf.lower; omega : a ≠ 0) pf.prime.ne_zero
  have ge := hq.factorization_pos_of_dvd pos dv
  obtain ⟨i,hi,di⟩ := pf.places _ hq dv
  exact ⟨i,hi,(pow_dvd_pow _ (Nat.le_mul_of_pos_right _ ge)).trans di⟩

theorem row_sound {g L Y a y p : ℕ} {r : Row} (pf : Prefix g y a p)
    (hy : 0 < y) (lo : L ≤ y) (hi : y+3 ≤ Y) (cap : Y ≤ 2^(17*g))
    (ok : row g L Y a r = true) : D (g-1) y ≤ y := by
  let cut := r.start + r.codes.length
  change (Nat.ble r.stop count && Nat.ble cut r.stop &&
      Nat.ble 2 r.divisor && Nat.beq (a % r.divisor) 0 &&
      (Nat.ble (r.divisor+1) (atIndex r.stop) || Nat.ble a (atIndex r.stop)) &&
      (Nat.beq r.start 0 || Nat.ble ((a*atIndex (r.start-1))^g) (L+3)) &&
      middle g L Y a r.start r.codes &&
      (Nat.beq cut r.stop ||
        (prime a && wide g (a^g) (Y/a^g) cut r.width r.bits (r.stop-cut)))) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨stop,cutle⟩,loD⟩,dv⟩,upper⟩,lower⟩,mid⟩,top⟩ := ok
  have lt : p < atIndex r.stop := by
    rcases upper with h | h
    · exact (pf.least.trans (Nat.minFac_le_of_dvd loD (Nat.dvd_of_mod_eq_zero dv))).trans_lt h
    · exact (strict pf hy).trans_le h
  obtain ⟨i,istop,rfl⟩ := index_of pf.prime lt stop
  have start : r.start ≤ i := by
    by_contra! bad
    rcases lower with zero | low
    · omega
    · have lim : r.start ≤ cut := Nat.le_add_right _ _
      have below := at_mono (show i ≤ r.start-1 by omega) (by omega)
      have le := (Nat.pow_le_pow_left (Nat.mul_le_mul_left a below) g).trans low
      have := pf.crossed
      omega
  by_cases below : i < cut
  · obtain ⟨z,cert⟩ := middle_sound mid start below
    exact one_sound (istop.trans_le stop) pf hy lo hi cap cert
  · obtain eq | ⟨pr,w⟩ := top
    · omega
    have ha := (prime_iff.mp pr).1
    obtain ⟨b,hb⟩ := wide_sound w (by omega : cut ≤ i) (by omega)
    obtain ⟨j,hj,dj⟩ := location pf ha (dvd_mul_right _ _)
    obtain ⟨k,hk,dk⟩ := location pf pf.prime (dvd_mul_left _ _)
    exact (separate_sound hb (pow_pos ha.pos g) (pow_pos pf.prime.pos g)
      hy hj hk dj dk (Nat.div_le_div_right (by omega : y+j ≤ Y))).elim

theorem Checked.sound {g P L : ℕ} (ok : Checked g L (P^g) 2 (P+1))
    (hg : 3 ≤ g) (hp : P ≤ bound) (hl : 7 ≤ L) :
    ∀ y : ℕ, L ≤ y → y ≤ P^g-3 → D (g-1) y ≤ y := by
  intro y lo hi
  have cap : P^g ≤ 2^(17*g) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hp.trans (by decide)) _
  by_contra! bad
  obtain ⟨a,p,pf⟩ := exists_prefix hg (hl.trans lo) bad
  have up : a ≤ P :=
    (Nat.pow_le_pow_iff_left (by omega : g ≠ 0)).mp (pf.previous.trans (by omega))
  obtain ⟨r,cert⟩ := ok a pf.lower (Nat.lt_add_one_of_le up)
  exact bad.not_ge (row_sound pf (by omega) lo (by omega) cap cert)

theorem empty {L : ℕ} (b : Band) (hg : 3 ≤ b.g) (hp : b.limit ≤ bound) (hl : 7 ≤ L)
    (ok : Checked b.g L (b.limit ^ b.g) 2 (b.limit+1)) :
    b.g ≠ 0 → Band.hits L b = ∅ :=
  fun _ => (Band.hits_empty_iff hg hl).mpr (ok.sound hg hp hl)

end ErdosWoods.Comparison.Four.CRT
