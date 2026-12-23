import Three.Arithmetic.Loss

/-! # Returning a rule inequality with an independently chosen tolerance -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

variable {p q : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}
variable {ζ : w075803.w745122 W T.n} {σ : ℝ}
variable {X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)}
variable {y y' : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}


def costs (T : w673368) (y : T.V → T.ι → ℤ) (J : ℝ) (v : T.V) (i : T.ι) :=
  v023688 (y v i)/J

def OriginBound (T : w673368) (a₀ : T.V → ℝ) : Prop :=
  ∀ r ∈ T.rules, 0 ≤ a₀ r.z ∧ a₀ r.z ≤ T.k

def sites (T : w673368) (p : ℕ) (y' : T.V → T.ι → ℤ) (v : T.V) (l : T.ι) :=
  ((y' v l : ℤ) : ZMod (p ^ T.n))

def localLength (s : w816080) (ζ : w075803.w745122 W T.n) (σ : ℝ)
    (X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n))
    (y' : T.V → T.ι → ℤ) (x x' : w689164 (w667447 T.ι T.V)) :=
  w919496.rel (G.w634623 s ζ X σ y' x) (G.w634623 s ζ X σ y' x')

theorem readout (hk : Bounded T s k) (ha : OriginBound T a₀)
    (hm : 1 ≤ m) (hu : k ≤ u) (pay : k^5*m ≤ u^6) (hj : 0 < J)
    (adm : w077423 T D J q y e)
    (lift : ∀ v, w093809 q ((p:ℤ)^T.n) (y v) (e v) (y' v))
    (L : LatticeData T s k (costs T y J) (width k) (delta u))
    (approx : L.w784696 T (w486619 T a₀ s) ζ σ X (sites T p y')) :
    w903476 T a₀ (localLength (T:=T) s ζ σ X y') (costs T y J) 0 (1/m) := by
  have eps := delta_nonneg u
  have low := w403962.w300987.w732879 T D J q y e p y' hk.wf adm lift
  obtain ⟨ok,_,mem⟩ := w048371 hk ha
  have compare := w812591 L eps (fun x hx => (ok x hx).2) ζ σ X y' low approx
  have kpos : 1 ≤ k := Nat.le_trans hk.wf.card.2.2 hk.k
  intro r hr
  have rule := w638853 L hk ha eps (Nat.mul_le_mul_right _ (by decide : 14 ≤ 35)) hr
  obtain ⟨_,_,_,gp,gb,len,weights⟩ := w403962.w300987.w303583 T hk.wf k hk.k r hr
  let c := fun f : w793557 T.ι T.V => costs T y J r.z f.ϖ * f.g
  have bounds (f) (hf : f ∈ r.pl) : 0 ≤ c f ∧ c f ≤ k := by
    obtain ⟨a,b⟩ := w403962.w300987.w308184 T D J q y e hk.wf hj adm r hr f hf
    have g := weights f hf
    exact ⟨mul_nonneg a g.1,
      (mul_le_of_le_one_left g.1 b).trans (g.2.1.trans (Nat.cast_le.mpr hk.k))⟩
  obtain ⟨pos,le⟩ := w403962.w017245 r.pl c k k (len.trans hk.k) (Nat.cast_nonneg _) bounds
  obtain ⟨src,tgt,factors⟩ := mem r hr
  let srcExpr := v466245 a₀ r
  let loc := localLength (T:=T) s ζ σ X y' srcExpr
  let rel := fun b x => w919496.rel (L.ev T true srcExpr) (L.ev T b x)
  have tol := w403962.w875075 r.pl c
    (fun f => rel false f.P) (fun f => rel true (.atom (.t r.z {f.ϖ} r.θ)))
    (fun f => loc f.P) (fun f => loc (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (rel false (r.K T.o)) (loc (r.K T.o))
    (14 * (k:ℝ) * (width k:ℝ) * delta u / s.N)
    (2 * ((width k:ℝ) * delta u)) (by positivity)
    (fun f hf => (bounds f hf).1) (compare _ _ _ _ src tgt)
    (fun f hf => ⟨compare _ _ _ _ src (factors f hf).1,
      compare _ _ _ _ src (factors f hf).2⟩) rule
  rw [sub_zero]
  exact tol.trans (add_le_add le_rfl
    (transfer_budget kpos hm hu hk.w098071 pay pos le gp (gb.trans (Nat.cast_le.mpr hk.k))))

#print axioms readout
end ErdosWoods.Three.Arithmetic
