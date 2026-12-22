import SelectedNullMultiples

/-!
# Both components of every rational leaf are null

On the chosen mesh the ordinary leaf is a combination of residue
functions. For the shifted leaf the symmetric part is again a
combination of residues, and the antisymmetric part is a pulse.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def project (f : Law) (D : ℕ) (k : Mode) (n : ℕ) :=
  (f true (n/D) + k.sign * f false (n/D))/2

structure Aligned (t : Tile) (D : ℕ) : Prop where
  regular : ∀ c x, 0 ≤ x → t.value c x = t.value c (⌊D*x⌋₊/D)
  quiet : ∀ k, Quiet k (project t.value D k)

theorem aligned_of_split {t : Tile} {D : ℕ} (hD : 0 < D) {p q : ℕ → ℝ}
    (hp : Quiet .principal p) (hq : Quiet .twisted q)
    (h : ∀ c x, 0 ≤ x → t.value c x = p ⌊D*x⌋₊ + faces true c*q ⌊D*x⌋₊) :
    Aligned t D := by
  have he (c : Bool) (n : ℕ) : t.value c (n/D) = p n + faces true c*q n := by
    rw [h c _ (by positivity),mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0),Nat.floor_natCast]
  refine ⟨fun c x hx => (h c x hx).trans (he c _).symm,?_⟩
  intro k
  cases k with
  | principal =>
    have e : project t.value D .principal = p := by
      ext n
      simp [project,he,faces,Mode.sign];ring
    rwa [e]
  | twisted =>
    have e : project t.value D .twisted = q := by
      ext n
      simp [project,he,faces,Mode.sign];ring
    rwa [e]

theorem rise_cell {r : ℝ} {D H : ℕ} (hr : r = D/(H:ℝ)) (x : ℝ) :
    rise r x = (↑(⌊D*x⌋₊/H:ℕ):ℝ) := by
  rw [rise,hr,div_mul_eq_mul_div,Nat.floor_div_natCast]

theorem add_aligned {D : ℕ} (hD : 0 < D) {r s : ℝ}
    (qr : RatVal r) (qs : RatVal s) (hr : 0 ≤ r) (hs : 0 ≤ s) (cap : r+s ≤ 1)
    (a : Rate r D) (b : Rate s D) (e : Rate (r+s) D) :
    Aligned (.add r s qr qs hr hs cap) D := by
  obtain ⟨A,hA⟩ := a;obtain ⟨B,hB⟩ := b;obtain ⟨C,hC⟩ := e
  have ratio (n : ℕ) : (n:ℝ)/A + (n:ℝ)/B = (n:ℝ)/C := by
    have m (H : ℕ) : n/(H:ℝ) = (n:ℝ)/D*(D/H) := by field_simp
    rw [m A,m B,m C,← mul_add,← hA,← hB,hC]
  refine aligned_of_split hD (((dust_quiet A).add (dust_quiet B)).sub (dust_quiet C))
    (Quiet.zero _) fun c x _ => ?_
  simp only [Tile.value,addition,rise_cell hA,rise_cell hB,rise_cell hC,Pi.zero_apply,
    mul_zero,add_zero,Pi.add_apply,Pi.sub_apply,dust]
  linarith [ratio ⌊D*x⌋₊]

theorem shifted_cell (b c : Bool) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    {D H : ℕ} (e : r = D/(H:ℝ)) :
    shifted b c (r*x) =
    ((↑(⌊D*x⌋₊/H:ℕ):ℝ) - ↑(⌊D*x⌋₊/(H*2):ℕ) +
      faces b c * Twist.wave H ⌊D*x⌋₊)/2 - ↑(⌊D*x⌋₊/(H*4):ℕ) := by
  rw [shifted,quarter_count b c (mul_nonneg hr hx),oddChar_rows,chi_rows,
    e,div_mul_eq_mul_div,Nat.floor_div_ofNat,Nat.floor_div_natCast,Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul]
  rfl

theorem side_aligned {D : ℕ} (hD : 0 < D) {r : ℝ}
    (b : Bool) (qr : RatVal r) (hr : 0 < r) (cap : r ≤ 1) (a : Rate r D) :
    Aligned (.side b r qr hr cap) D := by
  obtain ⟨H,hH⟩ := a
  have hp := (dust_quiet (H*4)).add (((dust_quiet (H*2)).sub (dust_quiet H)).smul (1/2))
  have hq := (wave_quiet H).smul (faces b true/2)
  refine aligned_of_split hD hp hq fun c x hx => ?_
  have hbc : faces true c * faces b true = faces b c := by cases b <;> cases c <;> norm_num [faces]
  simp only [Tile.value, shifted_cell b c hr.le hx hH,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,dust,Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div]
  rw [← hbc]
  ring

theorem Tile.aligned (t : Tile) : Multiples (Aligned t) := by
  cases t with
  | add r s qr qs hr hs cap =>
    exact (((qr.rate hr).and (qs.rate hs)).and ((qr.add qs).rate (add_nonneg hr hs))).imp
      fun _ hd h => add_aligned hd qr qs hr hs cap h.1.1 h.1.2 h.2
  | side b r qr hr cap =>
    exact (qr.rate hr.le).imp fun _ hd h => side_aligned hd b qr hr cap h

end ErdosWoods.Comparison.Orders.Null
