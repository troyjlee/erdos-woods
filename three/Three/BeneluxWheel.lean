import Three.Benelux
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt

/-!
# A lower bound for the radical of the other position

The product of primes through 3600 and its proof follow
`lower/src/Grid/Comparison/ScreenWheel.lean`. We remove all powers
of those primes from the neighbouring integer. The remaining part is
smaller than 3600³. A repeated prime would make it a perfect square.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace Initial

def cap : ℕ := 1000000001

def wheel : Nat := 2570533117723038041095112497495025805617223556846046737137152124989168879817927331507927766260026636850711400750362780240745126450983645223562183528197932860932911730757825381154508983525491841697991087059850757430382305362916129732055722592091433395780646274960533445995986611211688396862358199765416917009011684845271697231625407816064725861916979209992260471375210858748030180891924552945811180648738019989876360814658411826625978651870045261297686714437944481624208366175265591579693189443307899080518927244112249620844360825586320476843874330439440183308955065347198559843286937316507268481488489628817937016299546481976032551418259234175363087090465070430666431355380314698742439167257138517122373788166913738678841105908785333409240919049098555562247728844564678360747175722622542106594893087898044995321878918304289312190572376085586287811235732785584191533993049996450585712028896154395343949049617241078080346220987569818602153900874571237600996888900320940828738170990309914044661355577128966477005619893265958964292048714431080629293772761153139879659221583343153612775680584955693649746753213993379840867650262413142389966571401233298582013996229479507743717327835394716621630733221542717228830696725828472760393889679236029111980600166324007790494484665461662435087221781507436947600775283580702768504858979602280113073241266028370152470149942389277687839302391067020548093837867781438824706119499504633327793158503107397116574361652822312228429024260342619649962400032891043326979321986914854277071008247526963482110

def price (m : ℕ) : ℕ :=
  let d := Nat.gcd m wheel
  let t := m / Nat.gcd m (d^30)
  bif Nat.ble 12960000 t && Nat.beq ((Nat.sqrt t)^2) t then d else d*t

private def build : ℕ → ℕ
  | 0 => 1
  | n+1 => bif Nat.beq ((n+1).gcd (build n)) 1 then (n+1) * build n else build n

structure Wheel (k M : ℕ) : Prop where
  sq : Squarefree M
  mem : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ k)

private theorem build_spec (n : ℕ) : Wheel n (build n) := by
  induction n with
  | zero =>
    refine ⟨squarefree_one, fun p hp => ?_⟩
    exact iff_of_false hp.not_dvd_one (by have := hp.two_le; omega)
  | succ n ih =>
    simp only [build, Bool.cond_eq_ite, Nat.beq_eq]
    split
    next hg =>
      have hco : Nat.Coprime (n+1) (build n) := Nat.coprime_iff_gcd_eq_one.mpr hg
      refine ⟨(Nat.squarefree_mul hco).mpr ⟨?_, ih.sq⟩, ?_⟩
      · refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp h => ?_
        have lt : p ≤ n := by
          have := (Nat.mul_le_mul_left p hp.two_le).trans (Nat.le_of_dvd (Nat.succ_pos n) h)
          have := hp.two_le
          omega
        have d := Nat.dvd_gcd ((dvd_mul_right p p).trans h) ((ih.mem p hp).mpr lt)
        exact hp.not_dvd_one (hg ▸ d)
      · intro p hp
        rw [hp.dvd_mul, ih.mem p hp]
        constructor
        · rintro (h|h)
          · exact Nat.le_of_dvd (Nat.succ_pos n) h
          · omega
        · intro h
          rcases Nat.eq_or_lt_of_le h with e|lt
          · left
            rw [e]
          · exact Or.inr (by omega)
    next hg =>
      refine ⟨ih.sq, ?_⟩
      intro p hp
      rw [ih.mem p hp]
      refine ⟨fun h => by omega, ?_⟩
      intro h
      rcases Nat.eq_or_lt_of_le h with e|lt
      · subst p
        by_contra bad
        exact hg (Nat.coprime_iff_gcd_eq_one.mp (hp.coprime_iff_not_dvd.mpr
          (fun d => bad ((ih.mem _ hp).mp d))))
      · omega

set_option maxRecDepth 20000 in
theorem full_wheel : Wheel 3600 wheel := by
  rw [show wheel = build 3600 by decide +kernel]
  exact build_spec _

/-- No prime of `d` survives division by this gcd. -/
private theorem stripped {n d p r : ℕ} (hn : 0 < n) (hi : n < 2^r) (hp : p.Prime)
    (hd : p ∣ n / Nat.gcd n (d^r)) : ¬p ∣ d := by
  intro h
  have ord := Nat.ordProj_dvd n p
  have small : n.factorization p ≤ r := by
    by_contra large
    have := ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : r ≤ n.factorization p)).trans (Nat.pow_le_pow_left hp.two_le _)).trans
      (Nat.le_of_dvd hn ord)
    exact (Nat.not_lt_of_ge this) hi
  have dv := Nat.dvd_gcd ord ((Nat.pow_dvd_pow p small).trans (pow_dvd_pow_of_dvd h r))
  have bad := Nat.mul_dvd_mul dv hd
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← pow_succ] at bad
  exact Nat.pow_succ_factorization_not_dvd hn.ne' hp bad


private theorem rough {t : ℕ} (ht : 0 < t) (hi : t < 3600^3)
    (high : ∀ p : ℕ, p.Prime → p ∣ t → 3600 ≤ p)
    (test : (Nat.ble 12960000 t && Nat.beq ((Nat.sqrt t)^2) t) = false) :
    Squarefree t := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have h := high p hp ((dvd_mul_right p p).trans hd)
  obtain ⟨x,hx⟩ := hd
  have one : x = 1 := by
    by_contra ne
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd ne
    have h' := high q hq (hx.symm ▸ dvd_mul_of_dvd_right dq (p*p))
    have l : 3600^3 ≤ t := by
      rw [hx, pow_succ, pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul h h) (h'.trans
        (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (hx ▸ ht : 0 < p*p*x)) dq))
    exact hi.not_ge l
  rw [one, mul_one, ← sq] at hx
  have ge : 12960000 ≤ t := hx.symm ▸ Nat.pow_le_pow_left h 2
  rw [Nat.ble_eq.mpr ge, hx, Nat.sqrt_eq', Nat.beq_refl] at test
  contradiction

private theorem dvd_odd {m d : ℕ} (hm : 0 < m)
    (ds : Squarefree d) (dvd : d ∣ m) : d ∣ 2 * oddRad m := by
  have sub : d.primeFactors ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨pr,h,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,h.trans dvd,hm.ne'⟩
  have mid : d ∣ m.primeFactors.prod id :=
    Nat.prod_primeFactors_of_squarefree ds ▸ Finset.prod_dvd_prod_of_subset _ _ id sub
  apply mid.trans
  unfold oddRad
  by_cases hit : 2 ∈ m.primeFactors
  · rw [mul_comm]
    exact (Finset.prod_erase_mul m.primeFactors id hit).symm.dvd
  · rw [Finset.erase_eq_of_notMem hit]
    exact dvd_mul_left _ _

/-- The computed value is bounded by twice the odd radical.
The last quotient is either squarefree or a square of a prime. -/
theorem price_le {m : ℕ} (hm : 0 < m) (hi : m ≤ cap) : price m ≤ 2 * oddRad m := by
  let d := Nat.gcd m wheel
  let t := m / Nat.gcd m (d^30)
  have hd : d ∣ m := Nat.gcd_dvd_left _ _
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have wd : d ∣ wheel := Nat.gcd_dvd_right _ _
  have ds := full_wheel.sq.squarefree_of_dvd wd
  have dt : t ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have tp := Nat.pos_of_dvd_of_pos dt hm
  have miss : ∀ p : ℕ, p.Prime → p ∣ t → ¬p ∣ d := by
    intro p hp hit
    exact stripped hm (hi.trans_lt (by decide : cap < 2^30)) hp hit
  have high : ∀ p : ℕ, p.Prime → p ∣ t → 3600 ≤ p := by
    intro p hp hit
    by_contra! h
    exact miss p hp hit (Nat.dvd_gcd (hit.trans dt) ((full_wheel.mem p hp).mpr h.le))
  have cop : d.Coprime t := Nat.coprime_of_dvd (fun p hp h h' => miss p hp h' h)
  apply Nat.le_of_dvd
  · exact Nat.mul_pos (by decide) (Nat.pos_of_dvd_of_pos
      ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset 2 m.primeFactors)).trans
        (Nat.prod_primeFactors_dvd m)) hm)
  change (bif _ then d else d*t) ∣ _
  cases e : (Nat.ble 12960000 t && Nat.beq ((Nat.sqrt t)^2) t)
  · have large := (Nat.le_of_dvd hm dt).trans_lt (hi.trans_lt (by decide : cap < 3600^3))
    exact dvd_odd hm ((Nat.squarefree_mul cop).mpr ⟨ds,rough tp large high e⟩)
      (cop.mul_dvd_of_dvd_of_dvd hd dt)
  · exact dvd_odd hm ds hd

end Initial
end ErdosWoods.Three.Benelux
