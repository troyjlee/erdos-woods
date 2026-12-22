import SelectedNullBackground

/-!
# The actual outer layout

Require the mesh to capture all core endpoints and all physical cuts.
This still allows arbitrary further integral refinement. No cell can
then split differently as the outer truncation grows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount OAI.NumberTheory.Beal ErdosWoods.Comparison.Four.Spectral
variable {s : Size} {D H N : ℕ} {A F : Layout s}

def Physical (s : Size) (D : ℕ) : Prop :=
  ∀ x ∈ Haar.endpoints s, 0 ≤ x → Node D x

theorem physical (s : Size) : Multiples (Physical s) := by
  have h (x : ↥(Haar.endpoints s)) : Multiples (fun D => 0 ≤ x.val → Node D x.val) := by
    by_cases hx : 0 ≤ x.val
    · exact (RatVal.node (Layout.endpoint_rat x.property) hx).imp fun _ _ he _ => he
    exact Multiples.every fun _ _ h => (hx h).elim
  exact (Multiples.finite (A:=fun x : ↥(Haar.endpoints s) => fun D =>
    0 ≤ x.val → Node D x.val) h).imp fun _ _ h x hx => h ⟨x,hx⟩

theorem Book.lattice {Y : Type} [Fintype Y] (A : Layout s) (h : A.Rational)
    (B : Book Y) (R : ℝ) :
    ∃ D H : ℕ, Physical s D ∧ Resolves A D ∧ R < (H:ℝ) ∧ Plan B D H := by
  obtain ⟨D,_,hp,hr,hm⟩ := ((physical s).and ((resolves h).and B.mesh)).choose
  obtain ⟨H,_,hH,hb⟩ := ((budget R).and hm).choose
  exact ⟨D,H,hp,hr,hH,hb⟩

def nodes (D K : ℕ) := (range (D*K+1)).image fun n : ℕ => (n:ℝ)/D

theorem Node.floor {r : ℝ} (hn : Node D r) (hd : 0 < D) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : ⌊D*x⌋₊ = ⌊D*y⌋₊) : r ≤ x ↔ r ≤ y := by
  obtain ⟨n,hn⟩ := hn
  have hp : (0:ℝ) < D := by positivity
  have h (z : ℝ) (hz : 0 ≤ z) : r ≤ z ↔ n ≤ ⌊D*z⌋₊ := by
    rw [Nat.le_floor_iff (by positivity),← hn,mul_le_mul_iff_right₀ hp]
  rw [h x hx,h y hy,he]

theorem Resolves.test (h : Resolves A D) (hd : 0 < D) (I : A.Piece)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : ⌊D*x⌋₊ = ⌊D*y⌋₊) :
    x ∈ I.val ↔ y ∈ I.val := by
  simp only [Band.mem_iff,← not_le,(h I).1.floor hd hx hy he,(h I).2.floor hd hx hy he]

theorem Resolves.step (h : Resolves A D) (hd : 0 < D) {V : Type} [AddCommMonoid V]
    (f : A.Piece → V) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : ⌊D*x⌋₊ = ⌊D*y⌋₊) :
    A.step f x = A.step f y := by
  exact sum_congr rfl fun I _ => by simp only [h.test hd I hx hy he]

structure Outer (F : Layout s) (D H N : ℕ) : Prop where
  resolution : 0 < D
  finish : F.domain.hi = (↑(H*N+1:ℕ):ℝ)
  narrow : F.Narrow
  resolves : Resolves F D
  level : ∀ I : F.Piece, ∀ x ∈ I.val, ⌊D*x⌋₊ = ⌊D*I.val.lo⌋₊

theorem outer (hd : 0 < D) (h : Physical s D) (hh : limit s ≤ H) (hn : 0 < N) :
    ∃ F : Layout s, Outer F D H N := by
  let K := H*N+1
  have he : (limit s:ℝ) ≤ K := by
    exact_mod_cast (hh.trans ((Nat.le_mul_of_pos_right H hn).trans (Nat.le_succ _)))
  let F := Layout.make s K he (Layout.integers K ∪ nodes D K)
  have hh' : F.domain.hi = (K:ℝ) := rfl
  have hc : nodes D K ⊆ F.extra := subset_union_right
  have hp : (0:ℝ) < D := by positivity
  refine ⟨F,hd,hh',F.narrow subset_union_left,?_,?_⟩
  · have hex : Haar.Exact F.cells := Haar.division_exact _ _
    have good {x : ℝ} (hx : x ∈ insert F.domain.lo
        (insert F.domain.hi (Haar.endpoints s ∪ F.extra))) (hp' : 0 ≤ x) : Node D x := by
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨D,by rw [F.start,mul_one]⟩
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨D*K,by rw [hh',Nat.cast_mul]⟩
      rcases mem_union.mp hx with hx|hx
      · exact h x hx hp'
      change x ∈ Layout.integers K ∪ nodes D K at hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨n,_,rfl⟩ := mem_image.mp hx
        exact ⟨D*n,by rw [Nat.cast_mul]⟩
      obtain ⟨n,_,rfl⟩ := mem_image.mp hx
      exact ⟨n,mul_div_cancel₀ _ hp.ne'⟩
    intro I
    exact ⟨good (hex _ I.property).1 I.val.pos.le,good (hex _ I.property).2 I.val.hi_pos.le⟩
  intro I x hx
  have hi := (F.cells.under _ I.property hx).2
  rw [hh'] at hi
  have hle : ⌊D*x⌋₊ ≤ D*K := Nat.floor_le_of_le
    (by rw [Nat.cast_mul];gcongr)
  have hcut : (⌊D*x⌋₊:ℝ)/D ∈ Haar.endpoints s ∪ F.extra :=
    mem_union_right _ (hc (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hle))))
  have hx₀ := (I.val.mem_pos hx).le
  have hx₁ : (⌊D*x⌋₊:ℝ)/D ≤ x := (div_le_iff₀' hp).mpr (Nat.floor_le (by positivity))
  have hlo := ((F.cells.clean _ I.property).test hx I.val.lo_mem hcut).mp hx₁
  exact le_antisymm (Nat.le_floor ((div_le_iff₀' hp).mp hlo))
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hx.1 hp.le))

end ErdosWoods.Comparison.Orders.Null
