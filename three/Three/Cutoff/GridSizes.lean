import Three.Cutoff.Valid
import Three.Levels.Construction
import Three.Residue.MaxLog

/-! # The finite list of test sizes at the endpoint of §11 -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Cutoff
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {K : w444176 d 2}
variable {S : w361980 d 2} {J t : ℝ} {Q : ℕ}


theorem gridSonata (r : Residue.Sonata J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 := by
  have j := r.Jpos
  have q : (100:ℝ) ≤ Q := by exact_mod_cast hQ
  have one : (1:ℝ) ≤ Q := by linarith
  have small : 8*t^2 ≤ J := by
    calc
      _ ≤ t*t^2 := mul_le_mul_of_nonneg_right (le_trans (by norm_num) r.huge) (sq_nonneg _)
      _ = t^3 := by ring
      _ ≤ J := (pow_le_pow_right₀ r.one (by decide : 3 ≤ 99)).trans r.height
  have h12 : 100 ≤ (Q:ℝ)^12 := q.trans (le_self_pow₀ one (by decide))
  have h11 : 100 ≤ (Q:ℝ)^11 := q.trans (le_self_pow₀ one (by decide))
  have a := div_le_div_of_nonneg_left j.le (by norm_num) h12
  have b := div_le_div_of_nonneg_left j.le (by norm_num) h11
  constructor
  · intro z hz
    simp only [w799146,Finset.mem_insert,Finset.mem_image,Finset.mem_range] at hz
    rcases hz with rfl|⟨i,hi,rfl⟩
    · exact ⟨le_rfl,by linarith⟩
    have step : (i:ℝ) * (J/(Q:ℝ)^11) ≤ J + J/(Q:ℝ)^11 := by
      have le : (i:ℝ) ≤ (Q:ℝ)^11+1 := by exact_mod_cast (show i ≤ Q^11+1 by omega)
      refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ J/(Q:ℝ)^11)).trans_eq ?_
      rw [add_mul,mul_div_cancel₀ _ (by positivity),one_mul]
    unfold w227886
    constructor
    · linarith only [sq_nonneg t,show 0 ≤ J/(Q:ℝ)^12 by positivity,
        show 0 ≤ (i:ℝ)*(J/(Q:ℝ)^11) by positivity]
    · linarith only [step,small,a,b,j]
  · have hc : (w799146 J t Q).card ≤ Q ^ 11 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 11 + 2))
        (f := fun i : ℕ => w227886 J t Q + i * (J / (Q : ℝ) ^ 11))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((w799146 J t Q).card : ℝ) ≤ 2 * (Q : ℝ) ^ 11 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc
      _ ≤ 100 * (2:ℝ) * (2 * (Q:ℝ)^11) := by gcongr
      _ ≤ 258474853 * (Q:ℝ)^33 := by
        linarith only [h11, pow_le_pow_right₀ one (by decide : 11 ≤ 33)]
      _ ≤ _ := h

theorem gridPartita (r : Residue.Partita J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridSonata (r.lower (by decide)) hQ h

theorem gridOratorio (r : Residue.Oratorio J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridPartita (r.lower (by decide)) hQ h

theorem gridMinuet (r : Residue.Minuet J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridOratorio (r.lower (by decide)) hQ h

theorem gridIris (r : Residue.Iris J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridMinuet (r.lower (by decide)) hQ h

theorem gridHarp (r : Residue.Harp J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridIris (r.lower (by decide)) hQ h

theorem gridGale (r : Residue.Gale J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridHarp (r.lower (by decide)) hQ h

theorem gridFlight (r : Residue.Flight J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridGale (r.lower (by decide)) hQ h

theorem gridEcho (r : Residue.Echo J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridFlight (r.lower (by decide)) hQ h

theorem gridDune (r : Residue.Dune J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridEcho (r.lower (by decide)) hQ h

theorem gridCrest (r : Residue.Crest J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridDune (r.lower (by decide)) hQ h

theorem gridFlat (r : Residue.Flat J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridCrest (r.lower (by decide)) hQ h

theorem gridPacked (r : Residue.Packed J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridFlat (r.lower (by decide)) hQ h

theorem gridBalanced (r : Residue.Balanced J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridPacked (r.lower (by decide)) hQ h

theorem gridSwift (r : Residue.Swift J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 := by
  have j := r.Jpos
  have q : (100:ℝ) ≤ Q := by exact_mod_cast hQ
  have one : (1:ℝ) ≤ Q := by linarith
  have small : 8*t^2 ≤ J := by
    calc
      _ ≤ t*t^2 := mul_le_mul_of_nonneg_right (le_trans (by norm_num) r.huge) (sq_nonneg _)
      _ = t^3 := by ring
      _ ≤ J := (pow_le_pow_right₀ r.one (by decide : 3 ≤ 736)).trans r.height
  have h12 : 100 ≤ (Q:ℝ)^12 := q.trans (le_self_pow₀ one (by decide))
  have h11 : 100 ≤ (Q:ℝ)^11 := q.trans (le_self_pow₀ one (by decide))
  have a := div_le_div_of_nonneg_left j.le (by norm_num) h12
  have b := div_le_div_of_nonneg_left j.le (by norm_num) h11
  constructor
  · intro z hz
    simp only [w799146,Finset.mem_insert,Finset.mem_image,Finset.mem_range] at hz
    rcases hz with rfl|⟨i,hi,rfl⟩
    · exact ⟨le_rfl,by linarith⟩
    have step : (i:ℝ) * (J/(Q:ℝ)^11) ≤ J + J/(Q:ℝ)^11 := by
      have le : (i:ℝ) ≤ (Q:ℝ)^11+1 := by exact_mod_cast (show i ≤ Q^11+1 by omega)
      refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ J/(Q:ℝ)^11)).trans_eq ?_
      rw [add_mul,mul_div_cancel₀ _ (by positivity),one_mul]
    unfold w227886
    constructor
    · linarith only [sq_nonneg t,show 0 ≤ J/(Q:ℝ)^12 by positivity,
        show 0 ≤ (i:ℝ)*(J/(Q:ℝ)^11) by positivity]
    · linarith only [step,small,a,b,j]
  · have hc : (w799146 J t Q).card ≤ Q ^ 11 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 11 + 2))
        (f := fun i : ℕ => w227886 J t Q + i * (J / (Q : ℝ) ^ 11))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((w799146 J t Q).card : ℝ) ≤ 2 * (Q : ℝ) ^ 11 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc
      _ ≤ 100 * (2:ℝ) * (2 * (Q:ℝ)^11) := by gcongr
      _ ≤ 258474853 * (Q:ℝ)^33 := by
        linarith only [h11, pow_le_pow_right₀ one (by decide : 11 ≤ 33)]
      _ ≤ _ := h

theorem gridBrief (r : Residue.Brief J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridSwift (r.lower (by decide)) hQ h

theorem grid (r : Residue.Sizes J t) (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    (∀ z ∈ w799146 J t Q, t^2 ≤ z ∧ z ≤ 2*J) ∧
      100*(2:ℝ)*(w799146 J t Q).card ≤ t^3 :=
  gridBrief (r.toAt.lower (by decide)) hQ h

theorem parametersScaled (d : v622112 A) (hc : d.w339979 2000) (r : Residue.Scaled J t)
    (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    Q ≤ 2^960 → ∃ S : w361980 d 2, Levels.Parameters S J t Q := by
  intro upper
  have hs := r.base
  obtain ⟨bounds,count⟩ := gridSonata hs hQ h
  obtain ⟨S,num,sizes,_⟩ := Levels.levelsSonata hc r (Residue.sonataMeasured d hc hs) _ bounds count
  exact ⟨S,num,sizes,hs,hQ,upper,h⟩

theorem parametersAt (d : v622112 A) (hc : d.w339979 2000) {C : ℕ}
    (hC : 100 ≤ C) (r : Residue.SizesAt C J t)
    (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    Q ≤ 2^960 → ∃ S : w361980 d 2, Levels.Parameters S J t Q := by
  apply parametersScaled d hc _ hQ h
  refine ⟨r.lower (by omega), ?_⟩
  have hz : 1 ≤ 2 * Real.log J + 4 := by
    have htJ : t ≤ J := (le_self_pow₀ r.one (by omega : C ≠ 0)).trans r.height
    linarith only [Real.log_nonneg (r.one.trans htJ)]
  have fee : 4 * 10^23 * (2 * Real.log J + 4)^5 ≤ t :=
    (mul_le_mul (by norm_num : (4:ℝ)*10^23 ≤ 2*10^144)
      (pow_le_pow_right₀ hz (by decide : 5 ≤ 72)) (by positivity) (by positivity)).trans r.window
  exact (mul_le_mul_of_nonneg_left fee (pow_nonneg r.pos.le 99)).trans
    (by rw [←pow_succ];exact (pow_le_pow_right₀ r.one hC).trans r.height)

theorem parameters (d : v622112 A) (hc : d.w339979 2000) (r : Residue.Sizes J t)
    (hQ : 100 ≤ Q) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    Q ≤ 2^960 → ∃ S : w361980 d 2, Levels.Parameters S J t Q :=
  parametersAt d hc (by decide) r.toAt hQ h

end ErdosWoods.Three.Cutoff
