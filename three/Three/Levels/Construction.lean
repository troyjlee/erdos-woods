import Three.Levels.Lift
import Three.Levels.Accuracy
import Three.Levels.Assemble

/-!
# The residue lift for the three-term bound

This replaces the scale hypothesis of P.M77876 by the direct
comparison from §11 of Hexagon 2612.05329v1. The output comprises
the original level data with additive height cost λ² J / t.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w439130 w439130.E w439130.E.w790156

variable {A : v746865} {d : v622112 A} {J t : ℝ}

/-- General height comparison, isolating the power of t required by
the lift from that required by residue approximation. -/
theorem construct {n b C : ℕ} {c₀ : ℝ} (hc : d.w339979 c₀)
    (hs : Scales n b C c₀ J t)
    (hr : w181769.TightResidues d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) n 10 2 b C J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(n:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d n, Budget S b J t ∧ S.sizes = 𝔖 ∧ S.w888671 = c₀ := by
  have ht : 20 ≤ t := by linarith only [hs.w959163.2.1, Nat.cast_nonneg (α:=ℝ) n]
  have small : 3 * v066965 t < 1 - 1 / 2 := by
    have : v066965 t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  have range := (pow_le_pow_right₀ (show 1 ≤ t by linarith)
    (show b ≤ 2*b+18 by omega)).trans hs.w845750
  obtain ⟨ζ,ζ',hζ,hζ'⟩ := selectTight (θ:=1/2) le_rfl (by norm_num)
    (by linarith only [hs.w376248]) (by linarith) small range (by linarith only [hs.w310904]) hr
  obtain ⟨S,num,sizes,hc₀,-⟩ := supply (w403962.w017515 w403962.w071703)
    (simultaneous choose) (accuracy w403962.w829716) counted covariance
    ⟨b,C,c₀,J,t,hc,hs,ζ,ζ',hζ,hζ'⟩ 𝔖 h𝔖 card
  exact ⟨S,num,sizes,hc₀⟩

private theorem standard_allowance {C b : ℕ} (h : Residue.SizesAt C J t) (hb : 3 ≤ b) :
    t ^ 3 * t ^ C ≤ t ^ b * J :=
  mul_le_mul (pow_le_pow_right₀ h.one hb) h.height (pow_nonneg h.pos.le _) (pow_nonneg h.pos.le _)

theorem scalesRondo (hs : Residue.Rondo J t) : Scales 2 51 172 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 124)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ = t ^ 51 * t ^ 124 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsRondo (hc : d.w339979 2000) (hs : Residue.Rondo J t) (hr : Residue.ResultLevel d 51 172 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesRondo hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesQuaver (hs : Residue.Quaver J t) : Scales 2 51 172 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 125)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 51 * t ^ 125 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsQuaver (hc : d.w339979 2000) (hs : Residue.Quaver J t) (hr : Residue.ResultLevel d 51 172 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesQuaver hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesPartita (hs : Residue.Partita J t) : Scales 2 51 173 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 126)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 51 * t ^ 126 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsPartita (hc : d.w339979 2000) (hs : Residue.Partita J t) (hr : Residue.ResultLevel d 51 173 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesPartita hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesOratorio (hs : Residue.Oratorio J t) : Scales 2 51 185 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 138)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 51 * t ^ 138 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsOratorio (hc : d.w339979 2000) (hs : Residue.Oratorio J t) (hr : Residue.ResultLevel d 51 185 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesOratorio hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesMinuet (hs : Residue.Minuet J t) : Scales 2 51 196 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 149)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 51 * t ^ 149 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsMinuet (hc : d.w339979 2000) (hs : Residue.Minuet J t) (hr : Residue.ResultLevel d 51 196 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesMinuet hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesLyric (hs : Residue.Lyric J t) : Scales 2 51 197 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 150)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 51 * t ^ 150 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsLyric (hc : d.w339979 2000) (hs : Residue.Lyric J t) (hr : Residue.ResultLevel d 51 197 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesLyric hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesJade (hs : Residue.Jade J t) : Scales 2 51 197 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 151)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 51 * t ^ 150 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ t ^ 51 * t ^ 151 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one (by decide)) (pow_nonneg hs.pos.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsJade (hc : d.w339979 2000) (hs : Residue.Jade J t) (hr : Residue.ResultLevel d 51 197 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesJade hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesIris (hs : Residue.Iris J t) : Scales 2 51 199 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 153)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 51 * t ^ 152 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ t ^ 51 * t ^ 153 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one (by decide)) (pow_nonneg hs.pos.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsIris (hc : d.w339979 2000) (hs : Residue.Iris J t) (hr : Residue.ResultLevel d 51 199 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesIris hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesHarp (hs : Residue.Harp J t) : Scales 2 51 201 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*51+18 ≤ 155)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 51 * t ^ 154 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ t ^ 51 * t ^ 155 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one (by decide)) (pow_nonneg hs.pos.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsHarp (hc : d.w339979 2000) (hs : Residue.Harp J t) (hr : Residue.ResultLevel d 51 201 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 51 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesHarp hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesGale (hs : Residue.Gale J t) : Scales 2 53 216 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*53+18 ≤ 168)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 53 * t ^ 167 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ t ^ 53 * t ^ 168 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one (by decide)) (pow_nonneg hs.pos.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.height (pow_nonneg hs.pos.le _)

theorem levelsGale (hc : d.w339979 2000) (hs : Residue.Gale J t) (hr : Residue.ResultLevel d 53 216 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 53 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesGale hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesFlight (hs : Residue.Flight J t) : Scales 2 53 216 2000 J t :=
  scalesGale (hs.lower (by decide))

theorem levelsFlight (hc : d.w339979 2000) (hs : Residue.Flight J t) (hr : Residue.ResultLevel d 53 216 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 53 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesFlight hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesEcho (hs : Residue.Echo J t) : Scales 2 53 248 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*53+18 ≤ 215)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ ≤ t ^ 53 * t ^ 199 := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ hs.one (by decide)
      _ ≤ t ^ 53 * t ^ 200 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one (by decide)) (pow_nonneg hs.pos.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hs.one (by decide : 200 ≤ 215)).trans hs.height) (pow_nonneg hs.pos.le _)

theorem levelsEcho (hc : d.w339979 2000) (hs : Residue.Echo J t) (hr : Residue.ResultLevel d 53 248 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 53 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesEcho hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesDune (hs : Residue.Dune J t) : Scales 2 53 248 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*53+18 ≤ 248)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levelsDune (hc : d.w339979 2000) (hs : Residue.Dune J t) (hr : Residue.ResultLevel d 53 248 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 53 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesDune hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesCrest (hs : Residue.Crest J t) : Scales 2 53 276 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*53+18 ≤ 276)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levelsCrest (hc : d.w339979 2000) (hs : Residue.Crest J t) (hr : Residue.ResultLevel d 53 276 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 53 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesCrest hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesFlat (hs : Residue.Flat J t) : Scales 2 60 306 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*60+18 ≤ 306)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levelsFlat (hc : d.w339979 2000) (hs : Residue.Flat J t) (hr : Residue.ResultLevel d 60 306 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 60 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesFlat hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesPacked (hs : Residue.Packed J t) : Scales 2 110 520 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*110+18 ≤ 520)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levelsPacked (hc : d.w339979 2000) (hs : Residue.Packed J t) (hr : Residue.ResultLevel d 110 520 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 110 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesPacked hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesBalanced (hs : Residue.Balanced J t) : Scales 2 110 536 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*110+18 ≤ 536)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levelsBalanced (hc : d.w339979 2000) (hs : Residue.Balanced J t) (hr : Residue.ResultLevel d 110 536 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 110 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesBalanced hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesSwift (hs : Residue.Swift J t) : Scales 2 160 736 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*160+18 ≤ 736)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levelsSwift (hc : d.w339979 2000) (hs : Residue.Swift J t) (hr : Residue.ResultLevel d 160 736 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 160 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesSwift hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesBrief (hs : Residue.Brief J t) : Scales 2 190 856 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*190+18 ≤ 856)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levelsBrief (hc : d.w339979 2000) (hs : Residue.Brief J t) (hr : Residue.ResultAt d 856 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 190 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesBrief hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scalesCompact (hs : Residue.Compact J t) : Scales 2 190 971 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*190+18 ≤ 971)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levelsCompact (hc : d.w339979 2000) (hs : Residue.Compact J t) (hr : Residue.ResultAt d 971 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 190 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesCompact hs) hr 𝔖 h𝔖 (by simpa using card)

theorem scales (hs : Residue.Sizes J t) : Scales 2 190 1141 2000 J t := by
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, standard_allowance hs.toAt (by decide),
    (pow_le_pow_right₀ hs.one (by decide : 2*190+18 ≤ 1141)).trans hs.height⟩
  push_cast
  exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩

theorem levels (hc : d.w339979 2000) (hs : Residue.Sizes J t) (hr : Residue.Result d J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 190 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scales hs) hr 𝔖 h𝔖 (by simpa using card)

#print axioms levelsQuaver
#print axioms levelsMinuet
#print axioms levelsLyric

end ErdosWoods.Three.Levels
