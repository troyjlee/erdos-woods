import Three.Precision.Errors

/-!
# Frame realization with separate budgets for errors and leaves

Adapted from the construction of P.M98938 in Project 11.
Here ε and w are independent. The hypotheses on the four estimates
are kept separate from the normalization and lattice operations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Precision
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w935253)
open w403962 w403962.w816080
open w439130.G (w036615)
open Arithmetic (Atom Allowed Bounded LatticeData Query send)
variable {A : v746865} {d : v622112 A} {n k w D : ℕ} {ε : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {K : w444176 d n}

variable {T : w673368} {s : w560388.w816080} {K : w444176 d T.n}
variable {a : v235887 K T.dep T.τ} {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}


theorem lattice (V : a.v295377) (hU : K.w919035) (est : Estimates V ε)
    (control : Controlled T s) (cap : w ≤ K.Q)
    (hQ' : K.Q^12 ≤ D) (adm : w077423 T D K.J a.q y e)
    (ok : ∀ r ∈ T.rules, a.w655499 r.ω) :
    ∃ L : w300987.w175935 T s k (fun v l => v023688 (y v l)/K.J) w ε, ∀ x : Query T,
      w919496.val (x.eval L.value) = w919496.val ((x.map (send a y e)).eval V.w130487) := by
  obtain ⟨-, hadm, hz, smallPoint⟩ := w193822 T a D y e hU hQ' adm
  have hc : 0 < K.w338779 * K.J := mul_pos hU.w604020 hU.w705503
  set toSite : w300987.w226221 T → G.v995607 T.dep (T.ι → ℤ) :=
    G.v995607.map fun v : w300987.w127686 T => w374670 a.q a.w734448 y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (w374670 a.q a.w734448 y e)
  have point : ∀ o, a.v732368 (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have integral : ∀ x : w689164 (w300987.w226221 T), A.v968609 (x.eval
      fun b => V.w130487 (toSite b)) := by
    intro x
    induction x with
    | atom b => exact v746865.w450670 _ ((V.w338160 _ _).2 _)
    | sup x x' ih ih' => exact v746865.w842092 ih ih'
    | inf x x' ih ih' => exact v746865.w067405 ih ih'
  have allowed : ∀ {b}, w300987.w226221.v732368 T k b → a.w736792 (toSite b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have supported : ∀ {x : w689164 (w300987.w226221 T)}, x.v783589 (w300987.w226221.v732368 T k)
      → (x.map toSite).v783589 a.w736792 :=
    fun hx => w689164.v783589.v011456 (q' := a.w736792) (g := fun b => w689164.atom (toSite b)) (fun _ hb => allowed hb) hx
  have atZero : ∀ s t β, toSite ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.v995607.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.v995607 T.dep (T.ι → ℤ))) hz
  have nonneg : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.w338779 := fun r hr f hf =>
    mul_nonneg ((control r hr).2 f hf).2.1 hU.w604020.le
  have away : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((adm.w031609 r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.w130487 (toSite b)
    slope := fun o S => a.w653858 (pt o) S / (K.w338779 * K.J)
    w351697 := fun S S' => w620020.w695190 A a.q S S' / (K.w338779 * K.J)
    w117465 := fun r f S S' =>
      w683092.w996999 A (y r.z f.ϖ).natAbs (f.g * s.N * K.w338779) S S' /
          (K.w338779 * K.J)
    w268067 :=
        fun x x' => div_nonneg (w620020.w805959.w855317 A d a.q a.Λ _ _ (integral x)
          (integral x')).1 hc.le
    w775172 := fun r hr f hf S S' => by
      have h1 := (w683092.w658903.1 A (y r.z f.ϖ).natAbs _ S S' (nonneg r hr f hf)).2
      rw [div_le_iff₀ hc, height]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.w705503.ne']
    w410276 := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (w683092.w658903.2.1 A _ _ S S' S'' (nonneg r hr f hf))
          hc.le
    w771415 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((w620020.w805959.w996999 A d a.q _ _ (integral x)
          (integral x')).2.1 _ _ S
        (nonneg r hr f hf) (away r hr f hf)).1 hc.le
    w380848 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((w620020.w805959.w996999 A d a.q _ _ (integral x)
          (integral x')).2.1 _ _ S
        (nonneg r hr f hf) (away r hr f hf)).2 hc.le
    w161788 := fun o x hx hw => by
      have h1 := est.upper (pt o) (x.map toSite) (point o) (supported hx)
        (by rw [w935253]; exact hw.trans cap)
      rw [w689164.v803917] at h1
      exact (div_le_iff₀ hc).2 h1
    w573106 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (w620020.w805959.w855317 A d a.q (a.move (pt o) • a.Λ) _ _ (integral x) (integral
            x')).2 hc.le
      have h4 : 4 / (K.w338779 * K.J) ≤ ε := (div_le_iff₀ hc).2 est.add
      simp only [add_div] at h1
      simp only [v235887.w653858]
      linarith
    w526573 := fun o b hb hf => by
      have side : (toSite b).y = pt o ∨ ((toSite b).y = 0 ∧ (toSite b).s ≤ (toSite b).t) ∨
          (pt o = 0 ∧ w874569 K a.q a.w734448 (toSite b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, smallPoint _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ w300987.w226221.v414455 T b) with h1 | ⟨h0, hst⟩
          · left
            change w374670 a.q a.w734448 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change w374670 a.q a.w734448 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := est.lower (pt o) (toSite b) (point o) (allowed hb) side
      rw [le_div_iff₀ hc]
      linarith
    w582169 := fun r hr f hf => by
      obtain ⟨depth, hg0, unitBound⟩ := (control r hr).2 f hf
      have hpos := ((adm.w031609 r hr).1 f hf).1
      have h1 := est.factor (w374670 a.q a.w734448 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) depth
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 unitBound
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : toSite (G.w816080.w305471 T.dep s (0 : w300987.w127686 T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨w374670 a.q a.w734448 y e T.o,
          fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.o097893 T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.v995607 T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1
    liouville := fun r hr x x' hx hx' _ _ hw hβ order => by
      obtain ⟨hω, -⟩ := control r hr
      have hw' : w756867 (x.map toSite) + w756867 (x'.map toSite) ≤ K.Q := by
        rw [w935253,w935253]
        exact hw.trans cap
      have outside : ∀ l, r.ω l ≠ T.τ l → w374670 a.q a.w734448 y e r.z l = 0 :=
          fun l hl => by
        rcases adm.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [w374670, h0, zero_mul]
      have hL := est.liouville (w374670 a.q a.w734448 y e r.z) r.ω (r.γ * s.N)
          (x.map toSite)
        (x'.map toSite) (hadm r.z) (ok r hr) hω outside (supported hx) (supported hx') hw'
        (fun β => by rw [w689164.v803917, ← atZero]; exact hβ β)
        (by rw [w689164.v803917, w689164.v803917, ← atZero]; exact order)
      rw [w689164.v803917, w689164.v803917] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have coprime := (adm.w031609 r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 coprime i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 coprime j i j.2 i.2 h1))
      have sumBound := (w620020.w805959.w996999 A d a.q _ _ (integral x) (integral x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.w338779)
        (fun i => nonneg r hr _ (List.getElem_mem i.2)) (fun i => away r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← height] at sumBound
      have key := divide (κ := Fin r.pl.length)
          (fun i => w439130.v023688 (y r.z r.pl[i].ϖ))
        (fun i => w683092.w996999 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.w338779)
          (x.eval fun b => V.w130487 (toSite b)) (x'.eval fun b => V.w130487 (toSite b)))
        (fun i => r.pl[i].g * s.N) hU.w604020 hU.w705503
        (R := w919496.rel (x.eval fun b => V.w130487 (toSite b))
          (x'.eval fun b => V.w130487 (toSite b)))
        sumBound hL (ε := ε)
      rw [← sum_list, ← sum_list]
      exact key }, fun x => congrArg w919496.val (w689164.v803917 V.w130487 toSite x).symm⟩

theorem fits (V : a.v295377) (hU : K.w919035) (est : Estimates V ε)
    (control : Controlled T s) (cap : w ≤ K.Q)
    (budget : K.Q^12 ≤ D) (adm : w077423 T D K.J a.q y e)
    (ok : ∀ r ∈ T.rules, a.w655499 r.ω) :
    Arithmetic.FitsFrame a V s k w ε y e := by
  obtain ⟨L,p⟩ := lattice (k:=k) V hU est control cap budget adm ok
  exact ⟨w144041 L,p⟩

#print axioms fits
end ErdosWoods.Three.Precision
