import Three.Residue.MeasureProfile
import Three.Residue.HeightLaw
import P.M27798

/-!
Adapted from Project 11, P.M27798, under the Apache License 2.0.
The raw frequency is 7071 t^(b+1)/10000. Its variance has scale t^(2b).
Only one interval contributes to the approximation error.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w439130.E.w790156.Single
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

variable {A : v746865} (d : v622112 A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : w631246 A n J t Λ)

open Classical in
def OneLift (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ) (y : A.M.F) (w757149 : Finset ℕ) : Prop :=
  A.w152852 y ∧ y.v463997 = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 4 / t) * (j + 1) * w080701.lo (v066965 t) l * w080701.v489123 (v066965 t) * z + t ^ C * (22 * 10^30 * (2 * Real.log J + 4)^5) / 4 ∧
    (w757149.card : ℝ) ≤ 10 * t⁻¹ ^ 4 * w473136 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603), w369767 E →
      v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I → w080701.w631387 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        10 * t⁻¹ ^ 4

structure TightLevel (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n) : Prop where
  w865349 : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ w080701.v579514 (v066965 t) l ≤ t ^ (b + 1)
  card : (Λ.card : ℝ) ≤ 1
  w515110 : ∃ 𝒥 : w631246 A n J t Λ, (∀ P h h', (𝒥 P h h').w576916 ∧ @ζ P = @w158275 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * t ≤ z → z ≤ 2 * J → w080701.v322820 J z L →
      ∃ y w757149, OneLift d 𝒥 C l j z L y w757149


variable {d 𝒥} {C b : ℕ}

def band (b : ℕ) (t : ℝ) : Finset ℝ := {7071/10000 * t^(b+1)}

def cap (b : ℕ) (t : ℝ) : ℝ≥0 := t.toNNReal * (w682037 b t)

theorem cap_coe (ht : 0 ≤ t) :
    (cap b t : ℝ) = t * (w682037 b t : ℕ) := by
  simp only [cap, NNReal.coe_mul, Real.coe_toNNReal t ht, NNReal.coe_natCast]

theorem cap_ge (ht : 0 ≤ t) : t^(b+1) ≤ (cap b t : ℝ) := by
  rw [cap_coe ht,pow_succ']
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ht

open w357961.w560388 w357961.w560388.w480668 w357961.w080701

structure Pair {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}
    (b : ℕ) (t : ℝ) (ζ' ζ : w745122 W n) : Prop where
  exact : v307400 ζ' (w262536 (v066965 t) (band b t))
  midpoint : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → GaussianMid (ζ' E a) (ζ E a)
  gap : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → GaussianGap (ζ' E a) (ζ E a)
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ^ 2 ≤
      ∑ x, ∑ y, (a x : ℝ) * v376252 σ n ((2652 / 10000 * ((w682037 b t : ℕ) : ℝ) / t^2)^2) x y * a y
  w305471 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤
      2652/10000 * √(n:ℝ) * v066965 t * (∑ q, (a q : ℝ)) * (w682037 b t : ℕ)

/-- The squared distance also carries the length of the band. This pays
for the extra factor of t in the frequency bound. -/
theorem choosePair {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p}
    {𝒥 : w090445 W n (v066965 t) (band b t)}
    (h : MeasuredBand 𝒥) (ht : 100 ≤ t)
    (sub : ∀ l ∈ band b t, w247121 (v066965 t) l ⊆ v383305 p)
    (_hl : ∀ l ∈ band b t, v579514 (v066965 t) l ≤ t^(b+1)) :
    ∃ ζ', Pair b t ζ' (w158275 𝒥) := by
  have tpos : 0 < t := by linarith
  have η := w684300 (show 3 ≤ t by linarith)
  have tiny : v066965 t ≤ 1 / 10000 := by
    unfold v066965
    rw [inv_pow, ←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  let freq : ℝ≥0 := (7072/10000) * cap b t
  have value : (freq : ℝ) = 7072/10000 * (t * (w682037 b t : ℕ)) := by
    simp only [freq, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, cap_coe tpos.le]
  have fits : ∀ l ∈ band b t, v579514 (v066965 t) l ≤ (freq:ℝ) := by
    intro l mem
    simp only [band,Finset.mem_singleton] at mem
    rw [mem,v579514,value]
    have cap₀ := cap_ge (b:=b) tpos.le
    rw [cap_coe tpos.le] at cap₀
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cap₀ (by norm_num : (0:ℝ) ≤ 7072/10000))
    nlinarith only [mul_le_mul_of_nonneg_right tiny (pow_nonneg tpos.le (b+1)),pow_pos tpos (b+1)]
  obtain ⟨ζ', _, hex, gap⟩ := h (by simp [band]) sub freq fits
  refine ⟨ζ',hex,fun E a hE => (gap E a hE).1,fun E a hE => (gap E a hE).2.1,fun E a hE => ?_,fun E a hE => ?_⟩
  · refine (gap E a hE).2.2.2.trans_eq ?_
    have id : (band b t).card * (9 / 64 * v066965 t ^ 3 * (freq:ℝ)^2) =
        (2652 / 10000 * ((w682037 b t : ℕ) : ℝ) / t^2)^2 := by
      simp only [band, Finset.card_singleton, Nat.cast_one, one_mul, value]
      unfold v066965
      field_simp
      ring
    rw [id]
  have dist2 := (gap E a hE).2.2.1
  refine le_of_sq_le_sq (dist2.trans ?_) (by have := η.1; positivity)
  simp only [band,Finset.card_singleton,Nat.cast_one,one_mul,value,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  unfold v066965
  exact le_of_eq (by field_simp; ring)

theorem selectBand (hb : 3 ≤ b) (ht₀ : 100 ≤ t) (range : t ^ (b+1) ≤ J) (hJ : 2 ≤ J)
    (input : w439130.w181769.SingleResidues d (fun p _ _ _ 𝒥 => w071719 (p := p) 𝒥 ∧ MeasuredBand 𝒥) n 10 2 (b+1) C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n, TightLevel d b C J t (band b t) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        Pair b t (ζ' P) (ζ P) := by
  classical
  have ht : 3 ≤ t := by linarith
  obtain ⟨hη, small⟩ := w684300 ht
  have hL : 0 < t ^ (b+1) := by positivity
  have mem : ∀ l ∈ band b t, t^(b+1)/2 ≤ l ∧ v579514 (v066965 t) l ≤ t^(b+1) := by
    intro l hl
    simp only [band,Finset.mem_singleton] at hl
    subst l
    unfold v579514
    constructor
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left small hL]
  have pos : ∀ l ∈ band b t, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := input (band b t)
    (fun l hl => by
      simp only [band,Finset.mem_singleton] at hl
      subst l
      constructor <;> linarith only [hL])
    (by simp [band])
  have low : 27 ≤ t ^ (b+1) :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans
      (pow_le_pow_right₀ (by linarith) (by omega)))
  have high : 2 * t ^ (b+1) ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  have sub (p : ℕ) (hp : J ^ 10 ≤ (p:ℝ)) : ∀ l ∈ band b t, w247121 (v066965 t) l ⊆ v383305 p := by
    intro l hl
    obtain ⟨lo',hi⟩ := mem l hl
    refine Set.Ioo_subset_Ioo ?_ (by linarith)
    rw [lo]
    nlinarith
  choose ζ' hz using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    choosePair (hKN P h.1 h.2).2.2 ht₀ (sub P h.1) (fun l hl => (mem l hl).2)
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then w158275 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, by simp [band], 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · funext σ _
    exact dite_eq_left ⟨h,h'⟩
  · have e : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 := ⟨h,h'⟩
    simp only [dite_eq_left e]
    exact hz P e

#print axioms selectBand
end w439130.E.w790156.Single

namespace w439130.E.w790156.Single
open w357961 w357961.w075803 w357961.w075803.w700974 w903466
variable {A : v746865} (d : v622112 A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : w631246 A n J t Λ)

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : w131897 → ℤ} {y : A.M.F} {w757149 : Finset ℕ}

theorem OneLift.range (h : OneLift d 𝒥 C l j z L y w757149) : y.v804745 (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem OneLift.reduceAt (h : OneLift d 𝒥 C l j z L y w757149) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ w757149)
    {E : Unit → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun ω α => E α ω)
    (hat : (v780494 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.w420401 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 10 * t⁻¹ ^ 4 := by
  have w745764 : w369767 (E ()) := (w080701.w834876.1 hE).1 ()
  obtain ⟨I, hI⟩ := w745764.1.v908891 hL
  have w544493 : DependsOn (E ()) (I : Set v642603) := fun _ _ e => congrArg Prod.fst (hI e)
  have w444354 : DependsOn L (I : Set v642603) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set v642603) := fun _ _ e => by simp only [w544493 e, w444354 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I w745764 (w080701.w736670.1 w544493) (w080701.w736670.1 w444354) ?_
  rw [← w080701.w432888 dep]
  exact (w016296.w344807 fun ω hω => ⟨(), hω⟩).trans hat

end w439130.E.w790156.Single
