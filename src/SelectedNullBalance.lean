import SelectedNullTiles

/-!
# Converting rational zero-slope combinations to binary carries

Subtract the same ordinary floor at a common denominator from each
generator, multiplied by that generator's numerator. This realizes
each balanced expression by signed copies of binary leaves.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def Tilt (s : ℝ) (f : Law) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ N : ℕ, 0 < N → q ∣ N →
    Built (fun c x => f c x - s*N*rise (1/N) x)

namespace Tilt
variable {f g : Law} {r s : ℝ}

theorem built (h : Tilt 0 f) : Built f := by
  obtain ⟨q,hq,h⟩ := h
  simpa using h q hq dvd_rfl

theorem fixed (h : Built f) : Tilt 0 f :=
  ⟨1,by decide,fun _ _ _ => by simpa using h⟩

theorem congr (h : Tilt r f) (e : r = s) (d : ∀ c x, 0 ≤ x → f c x = g c x) : Tilt s g := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨q,hq,fun N hN hd => (h N hN hd).congr fun c x hx => by rw [e,d c x hx]⟩

theorem sub (h : Tilt r f) (k : Tilt s g) : Tilt (r-s) (fun c x => f c x - g c x) := by
  obtain ⟨q,hq,h⟩ := h; obtain ⟨p,hp,k⟩ := k
  refine ⟨q*p,by positivity,fun N hN hd =>
    ((h N hN ((dvd_mul_right q p).trans hd)).sub
    (k N hN ((dvd_mul_left p q).trans hd))).congr ?_⟩
  intro c x _
  ring

theorem add (h : Tilt r f) (k : Tilt s g) : Tilt (r+s) (fun c x => f c x + g c x) := by
  obtain ⟨q,hq,h⟩ := h; obtain ⟨p,hp,k⟩ := k
  refine ⟨q*p,by positivity,fun N hN hd =>
    ((h N hN ((dvd_mul_right q p).trans hd)).add
    (k N hN ((dvd_mul_left p q).trans hd))).congr ?_⟩
  intro c x _
  ring

theorem copies (h : Tilt r f) (n : ℕ) : Tilt (n*r) (fun c x => n*f c x) := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨q,hq,fun N hN hd => ((h N hN hd).copies n).congr fun c x _ => by ring⟩

theorem integer (h : Tilt r f) (n : ℤ) : Tilt (n*r) (fun c x => n*f c x) := by
  cases n with
  | ofNat n => simpa using h.copies n
  | negSucc n =>
    refine ((fixed Built.zero).sub (h.copies (n+1))).congr ?_ (fun c x _ => ?_) <;>
      push_cast <;> ring

theorem sum (T : ℕ) (a : ℕ → ℝ) (F : ℕ → Law)
    (h : ∀ n, 0 < n → Tilt (a n) (F n)) :
    Tilt (rows T a) (fun c x => rows T (fun n => F n c x)) := by
  induction T with
  | zero => simpa using fixed Built.zero
  | succ t ih =>
    exact (ih.add (h _ (Nat.succ_pos t))).congr (rows_succ _ _).symm
      fun c x _ => (rows_succ _ _).symm

theorem many {N : ℕ} (hN : 0 < N) (p : ℕ) (hp : p ≤ N) :
    Built (fun _ x => rise (p/N) x - p*rise (1/N) x) := by
  induction p with
  | zero => simpa [rise] using Built.zero
  | succ p ih =>
    have hc : (p:ℝ)/N+1/N ≤ 1 := by
      rw [← add_div,div_le_one (by positivity)];exact_mod_cast hp
    let a := Tile.add (p/N) (1/N) ((RatVal.nat p).div (.nat N)) (RatVal.one.div (.nat N))
      (by positivity) (by positivity) hc
    refine ((ih (by omega)).add (Built.single a)).congr fun c x hx => ?_
    dsimp [a,Tile.value,addition]
    push_cast
    rw [add_div]
    ring

theorem plain (qr : RatVal r) (hr : 0 ≤ r) (cap : r ≤ 1) :
    Tilt r (fun _ x => rise r x) := by
  obtain ⟨p,q,hq,e⟩ := qr.frac hr
  refine ⟨q,hq,fun N hN hd => ?_⟩
  obtain ⟨k,hk⟩ := hd
  have h : r*N = ↑(p*k:ℕ) := by rw [e,hk];push_cast;field_simp
  have hm : p*k ≤ N := by exact_mod_cast (h ▸ mul_le_of_le_one_left (Nat.cast_nonneg N) cap : (↑(p*k:ℕ):ℝ) ≤ N)
  have eh := (eq_div_iff (by positivity : (N:ℝ) ≠ 0)).mpr h
  refine (many hN _ hm).congr fun c x hx => ?_
  rw [← eh,← h]

theorem side (b : Bool) (qr : RatVal r) (hr : 0 < r) (cap : r ≤ 1) :
    Tilt (r/4) (fun c x => (⌊r*x/4+quarter b c⌋₊:ℝ)) := by
  have hk : RatVal 4 := by simpa using RatVal.nat 4
  refine ((fixed (Built.single (.side b r qr hr cap))).add
    (plain (qr.div hk) (by positivity) (by linarith))).congr (zero_add _)
    fun c x _ => ?_
  dsimp [Tile.value,shifted,rise]
  rw [div_mul_eq_mul_div]
  ring

end Tilt
end ErdosWoods.Comparison.Orders.Null
