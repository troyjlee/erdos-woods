import Three.Residue.Taper
import Three.Residue.Mesh
import P.M98400
import P.M99878

/-!
# Maintaining a joint potential under interpolation

The measurements at surviving primes are centered at the end of
every step. This leaves their angular tests unchanged and does not
increase their distances to the centered rational point.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

variable [v080436] {A : v746865} {d : v622112 A}
  {s : Sc} {𝒮 : w181769.w889322 A 2 10 s}

theorem Window.extra_mesh (hs : Window s) : 16 ≤ mesh s :=
  le_trans (by norm_num) hs.mesh_floor

theorem Window.cost_sum (hs : Window s) {c : ℝ} (hc : c ≤ 7) :
    c + 340/(mesh s)^2 ≤ 8 := by
  have h : 340/(mesh s)^2 ≤ 1 := (div_le_one (pow_pos hs.mesh_pos 2)).2
    (by nlinarith only [hs.mesh_floor])
  linarith only [hc,h]

theorem Window.slack (hs : Window s) : slack s.w900349 s.J (mesh s) := by
  have hl : 768 ≤ s.lam := by linarith only [hs.big,hs.tl]
  have l := hs.positive
  have ll := hs.mesh_large
  have ht : 2 ≤ s.lam * mesh s := by nlinarith only [hl,ll]
  have t := hs.pos
  have j := hs.size.Jpos
  have tj : 2*v594492 s^48 ≤ s.J := by
    refine (mul_le_mul_of_nonneg_right hs.ord (pow_nonneg t.le 48)).trans ?_
    rw [←pow_succ']
    exact (pow_le_pow_right₀ hs.one (show 49 ≤ 99 by decide)).trans hs.size.height
  have tj' : 2*v594492 s^24 ≤ s.J :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one (show 24 ≤ 48 by decide)) (by norm_num)).trans tj
  have hx : 2*s.J⁻¹ ≤ 1 := by rw [←div_eq_mul_inv,div_le_one j]; exact hs.large
  have hJ : 0 ≤ s.J⁻¹ := by positivity
  have hH := v724198.w882061 (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ (s.J * v594492 s ^ 24)⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    field_simp
    exact tj
  have hs' : 2 * s.J⁻¹ ^ 3 * s.J ≤ (s.J * v594492 s ^ 24)⁻¹ := by
    field_simp
    exact tj'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * (s.J * v594492 s ^ 24)⁻¹ :=
    by linarith only [hH,hsq,hs']
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have hb : 768 * (s.lam * mesh s)^2 ≤ s.J * v594492 s^24 := by
    rw [mul_pow]
    exact le_trans (by
      convert mul_le_mul_of_nonneg_left hs.mesh_capacity (sq_nonneg s.lam) using 1 <;> ring)
      hs.cube
  have fit : 768 * (s.lam * mesh s)^2 * (s.J * v594492 s ^ 24)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv,div_le_one (by positivity)]
    exact hb
  rw [Residue.slack,Sc.w900349, Real.coe_toNNReal _ l.le]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  linarith only [fit,mul_le_mul_of_nonneg_left hy (sq_nonneg (s.lam*mesh s))]

theorem Window.rim_slack (hs : Window s) : Residue.slack s.w900349 s.J (rim s) := by
  refine le_trans ?_ hs.slack
  gcongr
  exact hs.rim_le

theorem center_dist (𝒮 : w181769.w889322 A 2 10 s)
    (p : w353565 10 s.J) (u : A.M.F) (v : (𝒮 p).W.M.F) :
    dist (A.w420401 p.1 u.w219048) ((𝒮 p).v133105 v.w219048) ≤
      dist (A.w420401 p.1 u) ((𝒮 p).v133105 v) := by
  have eq : (𝒮 p).v133105 v.w219048 = ((𝒮 p).v133105 v).w219048 := by
    rw [w560912.w219048,w560912.w219048,((𝒮 p).w839020 v).1]
    rfl
  rw [eq,Lift.w767305]
  exact w560912.w473092 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass _ _

theorem center_action (𝒮 : w181769.w889322 A 2 10 s)
    (p : w353565 10 s.J) {I : Finset v642603} {v : (𝒮 p).W.M.F}
    (h : v050344 (w886509 I) v) : v050344 (w886509 I) v.w219048 := by
  intro g hg
  unfold w560912.w219048
  change (g • v).v933416 _ = _
  rw [h g hg]

variable [TowerRow]

theorem center_local (T : Towers 𝒮) (p : w353565 10 s.J) {I : Finset v642603}
    {c : v887503 2 (size 2 s)} {δ : ℝ} {v : (𝒮 p).W.M.F}
    (h : w652623 (T.low p) c I δ v) : w652623 (T.low p) c I δ v.w219048 := by
  intro E hE hI
  unfold w560912.w219048
  rw [w903466.w661912 _ (v.v933416 _), w560912.w861523,
    w903466.w661912 _ (v.v933416 _), w560912.w861523, w560912.w600814,
    w903466.w661912 v,w903466.w661912 v]
  exact h E hE hI

theorem center_scaled (T : Towers 𝒮) (p : w353565 10 s.J) {I : Finset v642603}
    {c : v887503 2 (size 2 s)} {δ : ℝ} {v : (𝒮 p).W.M.F} {M : ℝ≥0} (hm : 1 ≤ M)
    (h : w652623 (T.low p) c I δ (M • v)) :
    w652623 (T.low p) c I δ (M • v.w219048) := by
  intro E hE hI
  have mp := lt_of_lt_of_le zero_lt_one hm
  have same : ∀ a b : (𝒮 p).W.M.F,
      dist (a ⊞₂ M • v.w219048) (b ⊞₂ M • v.w219048) = dist (a ⊞₂ M • v) (b ⊞₂ M • v) := by
    intro a b
    apply mul_left_cancel₀ (NNReal.coe_pos.mpr (inv_pos.mpr mp)).ne'
    simp only [← w903466.v039638,w658576,inv_smul_smul₀ mp.ne']
    unfold w560912.w219048
    rw [w903466.w661912 _ (v.v933416 _), w560912.w861523,
      w903466.w661912 _ (v.v933416 _), w560912.w861523, w560912.w600814,
      w903466.w661912 v,w903466.w661912 v]
  rw [same]
  exact h E hE hI

def ledger (d : v622112 A) (𝒮 : w181769.w889322 A 2 10 s)
    (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (Z : Finset (w353565 10 s.J)) :=
  balance d (fun p : w353565 10 s.J => p.1) (fun p => (𝒮 p).v133105 (uo p))
    Z (chargeRate s) (mesh s) u

structure Tally (d : v622112 A) (T : Towers 𝒮) (c : v887503 2 (size 2 s))
    (I : Finset v642603) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F)
    (R ς δ a : ℝ) : Prop where
  rat : IsRat d u R (credit s)
  mem : ∀ i < 2, c.name i ∈ I
  fix : ∀ p, v050344 (w886509 I) (uo p)
  centered : ∀ p, (uo p).v463997 = 0
  small : ∃ M : ℝ≥0, 1 ≤ M ∧ (M:ℝ) ≤ 1 + a/50 ∧ ∃ Z : Finset (w353565 10 s.J), w953472 ς (fun p => p ∈ Z) ∧
    (∀ p ∈ Z, w652623 (T.low p) c I (M*δ) (M • uo p)) ∧ ledger d 𝒮 u uo Z ≤ a * countSites s


variable {T : Towers 𝒮} {c : v887503 2 (size 2 s)} {I : Finset v642603}
    {R ς δ a : ℝ} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F}
    {Z : Finset (w353565 10 s.J)}

theorem Window.bill_bound (hs : Window s)
    (bill : ledger d 𝒮 u uo Z ≤ a * countSites s) (ha : a ≤ 8) : d.D u ≤ credit s := by
  apply hs.rate_bound
  exact (le_add_of_nonneg_right
    (Finset.sum_nonneg (s:=Z) fun _ _ => (score_pos _ _).le)).trans
      (bill.trans (mul_le_mul_of_nonneg_right ha hs.sites_pos.le))

omit [v080436] in
private theorem balance_hit {ι : Type} (P : ι → Nat.Primes)
    (y : ∀ i, (A.res (P i)).M.F) (S : Finset ι) {β L N : ℝ} (hβ : 0 ≤ β) (hN : 0 < N)
    (fin : A.w152852 u) (hb : balance d P y S β L u ≤ a * N) (ha : a ≤ 8) :
    ∀ i ∈ S, score L (dist (A.w420401 (P i) u) (y i)) ≤ 8*N := by
  intro i hi
  have h := Finset.single_le_sum (f := fun j => score L (dist (A.w420401 (P j) u) (y j)))
    (fun j _ => (score_pos _ _).le) hi
  unfold balance at hb
  linarith only [h,hb,mul_le_mul_of_nonneg_right ha hN.le,mul_nonneg hβ (d.w285291 fin)]

theorem Window.close_half (hs : Window s) (fin : A.w152852 u)
    (bill : ledger d 𝒮 u uo Z ≤ a * countSites s) (ha : a ≤ 8) :
    ∀ p ∈ Z, dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)) ≤ depth s/2 := by
  intro p hp
  have q := balance_hit (fun p : w353565 10 s.J => p.1)
    (fun p => (𝒮 p).v133105 (uo p)) Z hs.rate_pos.le hs.sites_pos fin bill ha p hp
  linarith only [hs.score_bound q,hs.depth_large]

theorem Window.close_site (hs : Window s) (fin : A.w152852 u)
    (bill : ledger d 𝒮 u uo Z ≤ a * countSites s) (ha : a ≤ 8) :
    ∀ p ∈ Z, dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)) ≤ depth s/200 := by
  intro p hp
  exact hs.score_bound <| balance_hit (fun p : w353565 10 s.J => p.1)
    (fun p => (𝒮 p).v133105 (uo p)) Z hs.rate_pos.le hs.sites_pos fin bill ha p hp

theorem Tally.result (st : Tally d T c I u uo R ς δ a) (hs : Window s) (ha : a ≤ 7)
    (hd : d.w339979 2000) (hδ : δ ≤ depth s/2) :
    ∃ M : ℝ≥0, (M:ℝ) ≤ 114/100 ∧
      At d T c I (M • u) (fun p => M • uo p) (M * R) (credit s) ς (depth s) (depth s) := by
  obtain ⟨M,hm,hM,Z,hZ,stable,bill⟩ := st.small
  have b : chargeRate s * d.D u ≤ a * countSites s :=
    (le_add_of_nonneg_right (Finset.sum_nonneg (s:=Z) fun p _ =>
      (score_pos (mesh s) (dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)))).le)).trans bill
  have paid := hs.reserve_taper b ha hM
  have rat' : IsRat d u R (d.D u) := ⟨st.rat.fin,st.rat.mean,st.rat.range,le_rfl⟩
  have scale : ∀ t : ℝ, t ≤ depth s/2 → (M:ℝ) * t ≤ depth s := by
    intro t ht
    have t' := mul_le_mul_of_nonneg_left ht (NNReal.coe_nonneg M)
    have m' := mul_le_mul_of_nonneg_right (le_trans hM
      (by linarith only [ha] : 1+a/50 ≤ 2)) (show 0 ≤ depth s by linarith only [hs.depth_large])
    linarith only [t',m']
  refine ⟨M,by linarith only [hM,ha],((rat'.smul hd M).mono le_rfl paid),st.mem,
    fun p => (w140289 _).1.smul M _ (st.fix p),hZ.mono le_rfl fun p hp => ⟨?_,?_⟩⟩
  · rw [v746865.w817772, w379801.w460046, w903466.v039638]
    exact scale _ (hs.close_half st.rat.fin bill (by linarith only [ha]) p hp)
  · exact fun E hE hI => (stable p hp E hE hI).trans (scale _ hδ)

def Interpolates (d : v622112 A) (𝒮 : w181769.w889322 A 2 10 s)
    (v : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (Z : Finset (w353565 10 s.J)) (a : ℝ) :=
  ∀ (u' : A.M.F) (uo' : ∀ p, (𝒮 p).W.M.F) (Z' : Finset (w353565 10 s.J)), Z' ⊆ Z →
    (∀ p ∈ Z', dist (A.w420401 p.1 u') ((𝒮 p).v133105 (uo' p)) ≤
      dist (A.w420401 p.1 v) ((𝒮 p).v133105 (uo p)) + 1/mesh s) →
    d.D u' ≤ d.D v + energyFee s →
    ledger d 𝒮 u' uo' Z' ≤ (a + 340/(mesh s)^2)*countSites s

theorem Window.bootstrap {c : v887503 2 (w439130.E.w999802.size 2 s)} (hs : Window s) (st : Tally d T c I u uo R ς δ a)
    (ha : a ≤ 7) (bill : ledger d 𝒮 u uo Z ≤ a * countSites s) :
    ∃ v, A.w152852 v ∧ w322661 v 1 (R+2) ∧ d.D v ≤ credit s ∧
      dist v u ≤ 2 ∧ |v.v463997| ≤ 2 ∧ Interpolates d 𝒮 v uo Z a := by
  obtain ⟨v,fv,grid,near,mean,b⟩ := balanced_round d (fun p : w353565 10 s.J => p.1)
    (fun p => (𝒮 p).v133105 (uo p)) Z (chargeRate s) (mesh s) st.rat
    (fun p => ((𝒮 p).w839020 _).1.trans (st.centered _)) hs.mesh_large
  have bound : Interpolates d 𝒮 v uo Z a := by
    intro u' uo' Z' hZ' hnear hD
    exact balance_le d (fun p : w353565 10 s.J => p.1)
      (fun p => (𝒮 p).v133105 (uo p)) Z (chargeRate s) (mesh s)
      (y' := fun p => (𝒮 p).v133105 (uo' p)) hs.rate_pos.le hs.mesh_pos
      st.rat.fin bill (by linarith only [ha]) b hZ' hnear hD hs.rate_cost hs.sites_pos.le
  refine ⟨v,fv,grid,hs.bill_bound (bound v uo Z (Finset.Subset.refl _) ?_ ?_)
      (hs.cost_sum ha),near,mean,bound⟩
  · exact fun p _ => le_add_of_nonneg_right (one_div_nonneg.mpr hs.mesh_pos.le)
  · unfold energyFee
    have := hs.positive
    have := hs.pos
    have := hs.mesh_pos
    have := hs.order_pos
    have := hs.pulse_pos
    exact le_add_of_nonneg_right (by positivity)

end ErdosWoods.Three.Residue
