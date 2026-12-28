import Three.Decoupled.Numbers
import Three.Arithmetic.Scaled
import Three.Cutoff.Solution
import Three.Window.Transfer

/-!
# A single angular interval with separate ramp and coupling scales

Use the tighter variance bounds from the one-label construction to satisfy
the two-scale query estimates. The logarithmic cost of the level is charged
against the actual height, independently of the polynomial interpolation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled

open w357961 w357961.w075803 w357961.w903466 w439130 w439130.E w439130.w873140
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

section ConcreteParameters

private theorem queryParams_dec {A : v746865} {d : v622112 A} {S : w361980 d 2}
    {J t : ℝ} (p : Levels.Parameters S J t Q_dec) (ht : t_min_dec ≤ t) :
    QueryParams (Levels.frame S J t Q_dec) k_sym_dec k_sym_fine_dec w_single_dec sqrt_ws_dec
      u0_dec ((Levels.frame S J t Q_dec).w014017 * (130 / t ^ 3))
      (1 / (Q_dec : ℝ) ^ 11) rad_dec eps_dec C_gap_dec := by
  let K := Levels.frame S J t Q_dec
  have hU : ValidBase K := p.validBase (le_trans (by decide) (Q_dec_bounds).1) (Cutoff.comparison p)
  have hz := z_dec_pos
  have hQ := Q_dec_pos
  have ht0 := p.ht.pos
  have hQ_eq : K.Q = Q_dec := rfl
  refine
    { hu0_pos := u0_dec_pos
      hmat_u0 := by
        unfold u0_dec
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : (4 * sqrt_ws_dec + 3240) * 2813 ≤ 10000 * z_dec ^ 11 := by
          unfold sqrt_ws_dec z_dec; decide +kernel
        have h' : ((4 * sqrt_ws_dec + 3240 : ℕ) : ℝ) * 2813 ≤ 10000 * (z_dec : ℝ) ^ 11 := by
          exact_mod_cast this
        linarith
      hu0_sigma := by
        have hq60 : (Q_dec : ℝ) ^ 60 ≤ K.w014017 := hU.w212723
        have hσ : (Q_dec : ℝ) ^ 60 / 2 ≤ K.w338779 := by
          linarith [hq60, hU.w797536.1, hU.w355061]
        calc (4000 : ℝ) ≤ u0_dec * ((Q_dec : ℝ) ^ 60 / 2) := by
              unfold u0_dec Q_dec
              push_cast
              rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
              have : 4000 * (10000 * z_dec ^ 11 * 2) ≤ 2813 * (z_dec ^ 2) ^ 60 := by
                have hz1 : 4000 * 20000 ≤ 2813 * z_dec := by unfold z_dec; decide +kernel
                have hz2 : z_dec ^ 12 ≤ z_dec ^ 120 :=
                  Nat.pow_le_pow_right (by unfold z_dec; decide) (by decide)
                calc 4000 * (10000 * z_dec ^ 11 * 2)
                    = (4000 * 20000) * z_dec ^ 11 := by ring
                  _ ≤ (2813 * z_dec) * z_dec ^ 11 := Nat.mul_le_mul_right _ hz1
                  _ = 2813 * z_dec ^ 12 := by ring
                  _ ≤ 2813 * z_dec ^ 120 := Nat.mul_le_mul_left _ hz2
                  _ = 2813 * (z_dec ^ 2) ^ 60 := by rw [← pow_mul]
              exact_mod_cast this
          _ ≤ u0_dec * K.w338779 := mul_le_mul_of_nonneg_left hσ u0_dec_pos.le
      hH_le := le_rfl
      hS_u0 := by
        rw [hQ_eq]
        have h1 : (61 * (667 / 250) : ℝ) / (Q_dec : ℝ) ^ 11 =
            (61 * (667 / 250)) / ((z_dec : ℝ) ^ 11) ^ 2 := by
          unfold Q_dec; push_cast
          congr 1; ring
        have h2 : 3240 * (635 / 1000) * u0_dec ^ 2 =
            (3240 * (635 / 1000) * (2813 ^ 2 / 10000 ^ 2)) / ((z_dec : ℝ) ^ 11) ^ 2 := by
          unfold u0_dec
          rw [div_pow, mul_pow, ← div_div (2813 ^ 2 : ℝ), mul_div_assoc' (3240 * (635 / 1000))]
        rw [h1, h2]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      hk3 := k_sym_hk3
      hw_q9 := w_single_q9
      hw_sqrt := w_single_sqrt
      hrad_pos := rad_dec_pos
      hC := by unfold C_gap_dec; norm_num
      hε_pos := eps_dec_pos
      hq60_ε := by
        rw [hQ_eq]; unfold eps_dec
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (2 : ℝ) ^ 200 ≤ Q_dec := by exact_mod_cast (Q_dec_bounds).1
        calc 1 * (2 : ℝ) ^ 4532 ≤ 3661301435785469788160 * ((2 : ℝ) ^ 200) ^ 60 := by
              rw [one_mul, ← pow_mul]
              exact le_trans (pow_le_pow_right₀ (by norm_num) (by decide : 4532 ≤ 200 * 60))
                (le_mul_of_one_le_left (by positivity) (by norm_num))
          _ ≤ 3661301435785469788160 * (Q_dec : ℝ) ^ 60 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 60) (by norm_num)
      hq22_u0 := by
        rw [hQ_eq]; unfold u0_dec Q_dec
        push_cast
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 * (1000 * (10000 * z_dec ^ 11)) ≤ 2813 * (z_dec ^ 2) ^ 22 := by
          have h1 : 10000000 ≤ 2813 * z_dec := by unfold z_dec; decide +kernel
          have h2 : z_dec ^ 12 ≤ z_dec ^ 44 :=
            Nat.pow_le_pow_right (by unfold z_dec; decide) (by decide)
          calc 1 * (1000 * (10000 * z_dec ^ 11)) = 10000000 * z_dec ^ 11 := by ring
            _ ≤ (2813 * z_dec) * z_dec ^ 11 := Nat.mul_le_mul_right _ h1
            _ = 2813 * z_dec ^ 12 := by ring
            _ ≤ 2813 * z_dec ^ 44 := Nat.mul_le_mul_left _ h2
            _ = 2813 * (z_dec ^ 2) ^ 22 := by rw [← pow_mul]
        exact_mod_cast this
      hq10_u0 := by
        rw [hQ_eq]; unfold u0_dec Q_dec
        push_cast
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 60 * (2000 * (10000 * z_dec ^ 11)) ≤ 2813 * (z_dec ^ 2) ^ 10 := by
          have h1 : 1200000000 ≤ 2813 * z_dec ^ 9 := by unfold z_dec; decide +kernel
          calc 60 * (2000 * (10000 * z_dec ^ 11)) = 1200000000 * z_dec ^ 11 := by ring
            _ ≤ (2813 * z_dec ^ 9) * z_dec ^ 11 := Nat.mul_le_mul_right _ h1
            _ = 2813 * (z_dec ^ 2) ^ 10 := by ring
        exact_mod_cast this
      hsmall_gap := by
        change C_gap_dec * (4 * S.w199728) ≤ 667 / 1000 * (S.lam : ℝ) * eps_dec
        have h199 := p.num.w199728.2
        have two : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
          rw [Nat.cast_ofNat, ← sq, Real.sqrt_sq (by norm_num)]
        rw [two] at h199
        exact t_small_gap_dec (S:=S) h199 ht0 ht
      hexp_gap := hexp_gap_dec
      herr_gap := t_err_gap_dec hU.w355061 ht0 ht
      hrow_rad := hrow_rad_dec
      hup_k := hup_k_dec hU rfl
      hup_rad := hup_rad_dec hU rfl
      hmat_rad := hmat_rad_dec hU rfl
      hlow_step := hlow_step_dec hU rfl }

end ConcreteParameters

section WindowTransferDec

private theorem rate_dec {T : w673368} {a₀ : T.V → ℝ} {e : ℝ}
    {len : w689164 (w667447 T.ι T.V) → w689164 (w667447 T.ι T.V) → ℝ}
    {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1 / 1001) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (w689164.map (w300223 e) x) (w689164.map (w300223 e) x'))
    (h : w903476 (w405816 e T) (fun v => (1 - e) * a₀ v - e) len dp 0 η) :
    w903476 T a₀ (fun x x' => F * len (x.map (w300223 e)) (x'.map (w300223 e)))
      dp (1001 / 1000 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [w559550] at h₀
  have h₁ : ((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans
      (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g *
        (len ((v466245 a₀ r).map (w300223 e)) f.P +
          len ((v466245 a₀ r).map (w300223 e))
            (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (F * len ((v466245 a₀ r).map (w300223 e)) (f.P.map (w300223 e)) +
          F * len ((v466245 a₀ r).map (w300223 e))
            (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (v466245 a₀ r) (r.K T.o)
  change F * ((((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum -
      ((1 - e) * r.γ + e) - 0) *
    len ((v466245 a₀ r).map (w300223 e)) ((r.K T.o).map (w300223 e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]) h₄

private theorem send_valid_dec {T : w673368} {k k_sym k_sym_fine : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K T.dep T.τ k_sym k_sym_fine}
    {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}
    {xs : List (Arithmetic.Query T)}
    (small : ∀ x ∈ xs, x.v783589 (Charts.TightAllowed T k))
    (adm : ∀ v, a.v732368 (w374670 a.q a.w734448 y e v)) :
    ∀ x ∈ xs.map (·.map (sendDec a y e)), x.v783589 a.w736792 := by
  intro x h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  exact w689164.v783589.v011456 (q := fun i => a.w736792 (sendDec a y e i))
    (q' := a.w736792) (g := fun i => .atom (sendDec a y e i))
    (fun _ h => h) ((small z hz).mono (fun i hi => ⟨adm i.y.1, ⟨hi.1.1, hi.1.2.1⟩, hi.2⟩))

private theorem send_width_sq_dec {T : w673368} {k_sym k_sym_fine : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K T.dep T.τ k_sym k_sym_fine}
    {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}
    {xs : List (Arithmetic.Query T)}
    (le : (xs.map w756867).sum ≤ K.Q ^ 2) :
    ((xs.map (·.map (sendDec a y e))).map w756867).sum ≤ K.Q ^ 2 := by
  simpa only [List.map_map, Function.comp_def, w935253] using le

private theorem framed_eval_dec {k_sym k_sym_fine : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K Window.adjusted.dep Window.adjusted.τ k_sym k_sym_fine}
    {y y' : Window.adjusted.V → Window.adjusted.ι → ℤ}
    {e : Window.adjusted.V → Window.adjusted.ι → ℕ}
    {P : Nat.Primes} [NeZero ((P : ℕ) ^ 2)]
    (Z : G.w536022 Window.adjusted.dep → w080701.w131897 → ZMod ((P : ℕ) ^ 2))
    (unit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ 2)))
    (le : ∀ v i, e v i ≤ a.w734448 i)
    (lift : ∀ v, w093809 a.q (((P : ℕ) : ℤ) ^ 2) (y v) (e v) (y' v))
    (x : Arithmetic.Query Window.adjusted) :
    (x.map (sendDec a y e)).eval (fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P Z) =
    (x.map (G.v995607.map (fun v : w541061.w300491 Window.adjusted =>
      Arithmetic.sites Window.adjusted (P : ℕ) y' v.1))).eval
      (G.w616971 (K.level.w530544 P) (w900112 a.q a.w734448 0 Z) K.w338779) := by
  induction x with
  | atom i =>
    exact congrArg
      (fun U => (K.level.w530544 P U (G.wt Window.adjusted.dep i.s i.t)).step (i.β * K.w338779))
      (Arithmetic.operators (T := Window.adjusted) _ le unit lift Z i.y.1).symm
  | sup _ _ ih1 ih2 => exact congrArg₂ (· ⊔ ·) ih1 ih2
  | inf _ _ ih1 ih2 => exact congrArg₂ (· ⊓ ·) ih1 ih2

private def componentsDec :
    (Ambient.Axis ⊕ {i : Ambient.Axis // Ambient.depth i = 2}) ≃
      G.w036615 Window.adjusted.dep where
  toFun := Sum.elim Ambient.fst (fun i => Ambient.snd i.1 i.2)
  invFun := fun
    | ⟨(i, 0), _⟩ => .inl i
    | ⟨(i, _ + 1), h⟩ => .inr ⟨i, by
        change _ + 1 < Ambient.depth i at h
        have := Ambient.depth_le i; omega⟩
  left_inv := by rintro (i | ⟨i, h⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨i, _ | j⟩, h⟩
    · rfl
    · change j + 1 < Ambient.depth i at h
      have : j = 0 := by have := Ambient.depth_le i; omega
      subst j; rfl

private theorem tau_cub_window :
    ∑ β : w036615 Window.adjusted.dep,
      (Window.adjusted.τ (G.w036615.v153197 β) : ℝ) ^ 3 ≤ 309 / 25 := by
  rw [← Equiv.sum_comp componentsDec, Fintype.sum_sum_type]
  have heq1 : ∀ i : Ambient.Axis,
      (Window.adjusted.τ (G.w036615.v153197 (componentsDec (.inl i))) : ℝ) ^ 3 =
        (Window.unit i : ℝ) ^ 3 / (38500000 : ℝ) ^ 3 := fun i => by
    change (Window.rowPrice i) ^ 3 = _
    unfold Window.rowPrice
    rw [div_pow]
  have heq2 : ∀ i : {i : Ambient.Axis // Ambient.depth i = 2},
      (Window.adjusted.τ (G.w036615.v153197 (componentsDec (.inr i))) : ℝ) ^ 3 =
        (Window.unit i.1 : ℝ) ^ 3 / (38500000 : ℝ) ^ 3 := fun i => by
    change (Window.rowPrice i.1) ^ 3 = _
    unfold Window.rowPrice
    rw [div_pow]
  simp_rw [heq1, heq2, ← Finset.sum_div, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hnat : ((∑ i : Ambient.Axis, Window.unit i ^ 3) +
      (∑ i : {i : Ambient.Axis // Ambient.depth i = 2}, Window.unit i.1 ^ 3)) * 25 ≤
      309 * 38500000 ^ 3 := by
    decide +kernel
  have hreal : (((∑ i : Ambient.Axis, Window.unit i ^ 3) +
      (∑ i : {i : Ambient.Axis // Ambient.depth i = 2}, Window.unit i.1 ^ 3) : ℕ) : ℝ) * 25 ≤
      309 * (38500000 : ℝ) ^ 3 := by
    exact_mod_cast hnat
  push_cast at hreal
  exact hreal

private theorem isSupOnly_w213154 {T : w673368} (w : T.V) (ws : List T.V)
    (U : Finset T.ι) (c e : ℝ) :
    Charts.isSupOnly ((w213154 w ws U c).map (w300223 e)) = true := by
  induction ws with
  | nil => rfl
  | cons v vs ih =>
    change (true && Charts.isSupOnly ((w213154 w vs U c).map (w300223 e))) = true
    rw [ih]; rfl

private theorem graph_P_supOnly : Charts.isSupOnly Window.graph.f.P = true :=
  isSupOnly_w213154 (T := Window.adjusted) (.node Rule.first) Rule.others
    Finset.univ (435151 / 100000 * Window.e) Window.e

private theorem tightExpr_w213154 {T : w673368} (w : T.V) (ws : List T.V)
    (U : Finset T.ι) (c e : ℝ) :
    Charts.TightExpr T ((w213154 w ws U c).map (w300223 e)) := by
  induction ws with
  | nil => trivial
  | cons v vs ih => exact ⟨trivial, ih⟩

private theorem graph_P_tight : Charts.TightExpr Window.adjusted Window.graph.f.P :=
  tightExpr_w213154 (T := Window.adjusted) (.node Rule.first) Rule.others
    Finset.univ (435151 / 100000 * Window.e) Window.e

private theorem graph_ω1 :
    ∃ β : G.w036615 Window.adjusted.dep,
      1 ≤ Window.graph.r.ω (G.w036615.v153197 β) := by
  refine ⟨Ambient.fst .W, ?_⟩
  apply NNReal.coe_le_coe.mp
  change (1 : ℝ) ≤ Window.rowPrice .W
  norm_num [Window.rowPrice, Window.unit]

private theorem bounded_dec :
    Arithmetic.Bounded Window.adjusted Window.Broad.s.base Bridge.scale :=
  Window.size le_rfl Window.Broad.A_upper Window.Broad.ε_upper
    Window.Broad.N_upper Window.Broad.N_lower

private theorem required_dec {A : v746865} {d : v622112 A} {S : w361980 d 2} {J t : ℝ}
    (p : Levels.Parameters S J t Q_dec)
    (ht : t_min_dec ≤ t) :
    Window.RequiredAt (Q_dec ^ 12) J := by
  let K : w444176 d 2 := Levels.frame S J t Q_dec
  have hU : ValidBase K := p.validBase (le_trans (by decide) (Q_dec_bounds).1) (Cutoff.comparison p)
  have hpos : K.w007501 := p.positive hU
  have hneg : K.w291762 := p.negative hU
  have hcoup : CoupledFrame K := p.num.coupled
  have hH_sum : 3217 / t ≤ 1 / (Q_dec : ℝ)^11 := by
    have h1 := t_H_dec p.ht.pos ht
    have ht0 := p.ht.pos
    rw [div_le_div_iff₀ ht0 (by have := Q_dec_pos; positivity)] at h1 ⊢
    linarith only [h1, pow_nonneg Q_dec_pos.le 11]
  have hsup : SupplyDec K (K.w014017 * (130 / t ^ 3)) (1 / (Q_dec : ℝ) ^ 11) :=
    p.supplyDec (le_trans (by decide) (Q_dec_bounds).1) hH_sum
  have qp := queryParams_dec p ht
  have bnd := bounded_dec
  have I := Window.Broad.inputs
  have km := I.km
  have pm : (0 : ℝ) < Window.Broad.m := by exact_mod_cast (show 0 < Window.Broad.m by omega)
  have le_qtr := Window.quarter
  have big22 : 22 ≤ K.Q := le_trans (by decide) (Q_dec_bounds).1
  have hs : w554842 K Window.adjusted.dep Window.adjusted.τ :=
    ⟨bnd.wf.dep, bnd.tau, Window.graph.card22.trans big22, Window.graph.card22⟩
  have h16 : Fintype.card (w036615 Window.adjusted.dep) ≤ 16 := Window.graph.card.le
  have h5 : (∑ β : w036615 Window.adjusted.dep,
      if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) ≤ 5 := by
    rw [← Equiv.sum_comp componentsDec, Fintype.sum_sum_type]
    decide +kernel
  have cnt : (Window.adjusted.rules.map (·.ω)).length ≤ K.Q := by
    rw [List.length_map]
    exact (show Window.adjusted.rules.length ≤ 22 from by
      rw [Window.graph.single]; decide).trans big22
  have small := Window.graph.admittedBal bnd Window.Broad.δ_upper Window.origin
    graph_P_tight graph_ω1
  have control := Precision.controlled Window.graph bnd
  have sum_le :
      ((Window.graph.listBal Window.Broad.s Window.initial).map w756867).sum ≤ K.Q ^ 2 :=
    (Window.graph.sizesBal Window.Broad.s Window.initial graph_P_supOnly).trans cap_le_Q_sq
  intro M hM hM'
  have sizeM : |(M : ℝ)| ≤ Real.exp ((Bridge.scale : ℝ) * K.J) := w403962.w188585 hM'
  obtain ⟨a, hqM, works⟩ := primeDec (k_sym := k_sym_dec) (k_sym_fine := k_sym_fine_dec)
    hU hsup hpos hs h16 h5 tau_cub_window
    k_sym_hk1 k_sym_hk2 k_sym_hk3 k_sym_fine_hk2 k_sym_fine_hk3
    (Window.adjusted.rules.map (·.ω)) M Bridge.scale cnt hM scale_le_Q_sq sizeM
  refine ⟨a.q, a.q.property, hqM, (hU.w599225 a.q a.mem).2, fun y e_pow hV hgoal => ?_⟩
  have adm := w407216 (e := Window.e) hV
  obtain ⟨le_e, hadm_v, _, _⟩ := admissible_dec a (Q_dec ^ 12) y e_pow hU le_rfl adm
  obtain ⟨V⟩ := choose_dec a hU hs h16 hsup qp
  have ok : ∀ r ∈ Window.adjusted.rules, a.HasPoint r.ω := fun r hr =>
    works r.ω (List.mem_map.mpr ⟨r, hr, rfl⟩)
      (fun l => (adm.wt r hr l).imp_right And.left)
  obtain ⟨L, hL_eval⟩ := splitLattice_of_queries (s := Window.Broad.s.base)
    (k := Bridge.scale) (w_single := w_single_dec) (sqrt_ws := sqrt_ws_dec) (D := Q_dec ^ 12)
    V hU hneg hs h16 hcoup qp control le_rfl adm ok
  obtain ⟨P, hP, neq, avoids, X, uniform, close⟩ :=
    reduce_dec V hU hs qp
      ((Window.graph.listBal Window.Broad.s Window.initial).map (·.map (sendDec a y e_pow)))
      M Bridge.scale
      (send_valid_dec small hadm_v)
      (send_width_sq_dec sum_le) hM scale_le_Q_sq sizeM
  have : Fact (P : ℕ).Prime := ⟨P.property⟩
  have : NeZero (P : ℕ) := ⟨P.property.ne_zero⟩
  have : NeZero ((P : ℕ) ^ 2) := ⟨pow_ne_zero _ P.property.ne_zero⟩
  have unit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (((Nat.coprime_primes a.q.property P.property).mpr
        (fun h => neq (Subtype.ext h.symm))).pow_right _)
  have floor : (Window.Broad.m : ℝ) ≤ K.w338779 := by
    have h' : 2 * (Window.Broad.m : ℝ) ≤ K.w014017 :=
      le_trans (by exact_mod_cast slack_dec) hU.w212723
    linarith only [h', hU.w797536.1, Nat.cast_nonneg (α := ℝ) Window.Broad.m]
  have bound : K.w338779 ^ 3 ≤ (P : ℕ) := by
    refine le_trans (pow_le_pow_left₀ hU.w604020.le ?_ 3) (hU.w599225 P hP).1
    linarith only [hU.w355061, hU.w797536.2]
  have pσ : 0 < K.w338779 := pm.trans_le floor
  have σ1 : 1 ≤ K.w338779 :=
    (show (1 : ℝ) ≤ Window.Broad.m from by exact_mod_cast (show 1 ≤ Window.Broad.m by omega)).trans
      floor
  have eq_σ : (1 - Window.e) * (Window.Broad.s.base.N * K.w338779) ≤ K.w338779 :=
    (mul_le_of_le_one_left (mul_nonneg Window.Broad.s.base.w161285.le pσ.le)
      (by linarith only [Window.e_pos])).trans
      (mul_le_of_le_one_left pσ.le Window.Broad.N_upper)
  have ex_ζ : w560388.v307400 (K.level.w530544 P) (K.w338779 ^ 2) := by
    rw [hU.w877700]; exact K.level.isExact P hP
  refine ⟨(P : ℕ), inferInstance, (1 - Window.e) * (Window.Broad.s.base.N * K.w338779),
    Arithmetic.not_dvd_mul neq avoids, ?_, ?_, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (show (Bridge.scale : ℝ) + 1 ≤ Window.Broad.m by exact_mod_cast km).trans
      (floor.trans ((le_self_pow₀ σ1 (by norm_num : (3 : ℕ) ≠ 0)).trans bound))
  · exact I.low.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left floor Window.Broad.s.base.w161285.le)
      (by linarith only [le_qtr]))
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith only [le_qtr])
      (mul_nonneg Window.Broad.s.base.w161285.le pσ.le)) eq_σ 3).trans bound
  have laws := I.law (P : ℕ) (A.res P) (K.level.w530544 P) K.w338779
    (w900112 a.q a.w734448 0 X) y' ex_ζ
    (w564372 a.w734448 0 X unit uniform) floor bound
  have fitMod : L.FitsMod (Window.graph.listBal Window.Broad.s Window.initial)
      (K.level.w530544 P) K.w338779 (w900112 a.q a.w734448 0 X)
      (Arithmetic.sites Window.adjusted (P : ℕ) y') (327 * u0_dec) := by
    intro x hx
    have b1 := close _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [w935253, framed_eval_dec X unit le_e hy' x, ← hL_eval x] at b1
    exact b1
  have hws : 82 * (w756867 Window.graph.f.P + 3) ≤ w_single_dec := by
    rw [graph_P_count]; exact le_rfl
  have rules := Window.graph.transferSplit (s := Window.Broad.s) (η := eta_dec)
    (g_max := 3338690 / 1000000000) (diff_max := 1082 / 1000000000)
    bnd Window.Broad.δ_upper Window.origin hU.w705503
    graph_P_supOnly graph_P_tight graph_ω1
    (by have := u0_dec_pos; positivity)
    (by have := u0_dec_pos; positivity)
    (by have := u0_dec_pos; positivity)
    hws graph_fg_le (graph_diff_le hgoal) adm hy' L fitMod split_pay_dec
  have paid := window_pay_dec
  refine ⟨_, laws, rate_dec (T := Window.table) Window.e_pos.le
    (by norm_num [Window.e]) I.nonneg paid ?_ rules⟩
  exact laws.nonneg

/-- Pay the exact mantissa of the final cycle using the comparison at 9/16. -/
theorem chooseHeight_dec {J : ℝ} (hj : (997:ℝ)/1000 * 2^221683 ≤ J) :
    ∃ t, Residue.Scaled J t ∧ t_min_dec ≤ t := by
  have hT : t_min_dec = (142945:ℝ) * 2^2218 := by
    rw [t_min_dec, r_t_dec, Nat.cast_ofNat]
  refine Arithmetic.scaledHeight (bits:=1830) (by decide) ?_ ?_ ?_ ?_
  · rw [hT]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [hT]
    exact_mod_cast (show 142945 * (2:ℕ)^2218 ≤ 2^2240 by decide +kernel)
  · rw [hT]
    exact_mod_cast (show (2:ℕ)^1830 * (2 * 10^83 * 309000^7) ≤ 142945 * 2^2218 by decide +kernel)
  · have cert : (142945:ℝ)^100 ≤ (997:ℝ)/1000 * 2^1713 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
      exact_mod_cast (show (142945:ℕ)^100 * 1000 ≤ 997 * 2^1713 by decide +kernel)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (show (0:ℝ) ≤ 2^1830 by positivity))
    rw [hT,mul_pow,← pow_mul]
    calc
      _ ≤ 997/1000 * (2:ℝ)^1713 * 2^(2218*100) :=
        mul_le_mul_of_nonneg_right cert (by positivity)
      _ = (2:ℝ)^1830 * (997/1000 * 2^221683) := by
        rw [mul_assoc,← pow_add,mul_left_comm ((2:ℝ)^1830),← pow_add,
          show (1830+221683:ℕ) = 1713+2218*100 by decide]

theorem estimate_dec : Threshold.Estimate ((9:ℝ)/16 * 2^221683) := by
  refine Window.sharpAt ?_ charge_dec (by decide)
  intro J hj
  rw [Nat.cast_pow, Nat.cast_ofNat] at hj
  obtain ⟨t, sizes, ht⟩ := chooseHeight_dec hj
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  obtain ⟨S,p⟩ := Cutoff.parametersScaled d (w403962.w233010.w619976.w196616 d) sizes
    (le_trans (by decide) (Q_dec_bounds).1) (t_prec_dec ht)
    ((Q_dec_bounds).2.trans (Nat.pow_le_pow_right (by decide) (by decide)))
  exact required_dec p ht

#print axioms estimate_dec
end WindowTransferDec
end ErdosWoods.Three.Decoupled
