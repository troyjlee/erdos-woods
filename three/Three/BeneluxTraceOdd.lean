import Three.BeneluxTraceFactors

/-!
# Changing stride in the odd half-trace

The trace at odd index 2n+1, increased by two, equals z+4 times the
square of the difference U(n+1)−U(n). This gives a composition formula
for the difference itself, using positivity.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

def deltaU (z : ℤ) (k : ℕ) := U z (k+1)-U z k

theorem deltaU_pos {z : ℤ} (pos : 0<z) (k : ℕ) : 0<deltaU z k := by
  have h := U.growth (z:=z) (by omega) k
  have a := U.cast z pos (k+1)
  unfold deltaU
  omega

theorem deltaU_trace (z : ℤ) (k : ℕ) :
    traceU z (2*k+1)+2=(z+4)*deltaU z k^2 := by
  unfold traceU deltaU
  rw [show 2*k+1+1=2*k+2 by omega,U.eq_3 z (2*k),(U.doubling z k).1,(U.doubling z k).2]
  linear_combination -2*U.pell z k

theorem trace_compose {z : ℤ} (pos : 0<z) {r p : ℕ} (rp : 0<r) (pp : 0<p) :
    traceU z (r*p)=traceU (traceU z r-2) p := by
  have cr := trace_grows pos r rp
  have u := trace_grows pos (r*p) (Nat.mul_pos rp pp)
  have b := trace_grows (z:=traceU z r-2) (by omega) p pp
  have eq : traceU z (r*p)^2=traceU (traceU z r-2) p^2 := by
    have e := trace_norm z (r*p)
    rw [U.compose] at e
    linear_combination e - trace_norm (traceU z r-2) p -
      (U (traceU z r-2) p)^2 * trace_norm z r
  nlinarith only [eq,show 0<traceU z (r*p) by omega,show 0<traceU (traceU z r-2) p by omega]

theorem deltaU_compose {z : ℤ} (pos : 0<z) {n r k : ℕ}
    (idx : 2*n+1=(2*r+1)*(2*k+1)) :
    deltaU z n=deltaU z r*deltaU (traceU z (2*r+1)-2) k := by
  have cr := trace_grows pos (2*r+1) (by omega)
  have eq : deltaU z n^2=(deltaU z r*deltaU (traceU z (2*r+1)-2) k)^2 := by
    apply mul_left_cancel₀ (show z+4≠0 by omega)
    rw [←deltaU_trace,idx,trace_compose pos (by omega) (by omega),mul_pow,←mul_assoc,
      ←deltaU_trace,show traceU z (2*r+1)+2=traceU z (2*r+1)-2+4 by omega,←deltaU_trace]
  nlinarith only [eq,deltaU_pos pos n,mul_pos (deltaU_pos pos r)
    (deltaU_pos (z:=traceU z (2*r+1)-2) (by omega) k)]

private theorem shared_part {A B x : ℤ} (pa : 0<A) (pb : 0<B)
    (h : A*B=x^2) : ∃ d : ℕ, ∃ u : ℤ, A=u^2*d ∧ (d:ℤ)∣B ∧ Squarefree d := by
  obtain ⟨r,d,e,sf⟩ := exists_sq_mul_squarefree A.toNat
  have q : A.toNat*B.toNat=x.natAbs^2 := by
    zify
    rw [Int.toNat_of_nonneg pa.le,Int.toNat_of_nonneg pb.le,sq_abs,h]
  have rp : 0<r := by
    by_contra! bad
    rw [show r=0 by omega] at e
    simp at e;omega
  rw [←e,mul_assoc] at q
  obtain ⟨y,hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show r^2∣x.natAbs^2 by rw [←q];exact dvd_mul_right _ _)
  rw [hy,mul_pow] at q
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos rp (n:=2)) q
  obtain ⟨w,rfl⟩ := (sf.dvd_pow_iff_dvd (by decide : 2≠0)).mp
    (show d∣y^2 by rw [←eq];exact dvd_mul_right _ _)
  have l : d∣B.toNat := by
    refine ⟨w^2,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero sf.ne_zero) ?_⟩
    rw [eq];ring
  refine ⟨d,r,?_,?_,sf⟩
  · zify at e
    rw [Int.toNat_of_nonneg pa.le] at e
    exact e.symm
  rw [←Int.natCast_dvd_natCast,Int.toNat_of_nonneg pb.le] at l
  exact l

theorem deltaU_reduce {z b : ℤ} {n r k : ℕ} (pos : 0<z) (ev : 8∣z)
    (idx : 2*n+1=(2*r+1)*(2*k+1)) (sq : U z (n+1)-U z n=b^2) :
    let c := traceU z (2*r+1)-2
    ∃ d : ℕ, ∃ u : ℤ, d ∣ 2*k+1 ∧ d%8=1 ∧ Squarefree d ∧
      (d:ℤ)∣deltaU z r ∧ deltaU c k=u^2*d := by
  let c := traceU z (2*r+1)-2
  have cp : 0<c := by unfold c;have := trace_grows pos (2*r+1) (by omega);omega
  have h : deltaU c k*deltaU z r=b^2 := by
    rw [mul_comm,←deltaU_compose pos idx];exact sq
  obtain ⟨d,u,e,db,sf⟩ := shared_part (deltaU_pos cp k) (deltaU_pos pos r) h
  have dd : (d:ℤ)∣c+4 := by
    rw [show c+4=traceU z (2*r+1)+2 by unfold c;omega,deltaU_trace]
    exact dvd_mul_of_dvd_right (dvd_pow db (by decide)) _
  have h1 : (d:ℤ)∣U c (2*k+1) := by
    rw [(U.doubling c k).2,sq_sub_sq]
    exact dvd_mul_of_dvd_right (show (d:ℤ)∣deltaU c k by rw [e];exact dvd_mul_left _ _) _
  have pd : d ∣ 2*k+1 := Int.natCast_dvd_natCast.mp (((U.at_minus_four c k).2.of_dvd dd).dvd_iff.mp h1)
  refine ⟨d,u,pd,?_,sf,db,e⟩
  have l : 8∣deltaU c k-1 := (ev.trans (trace_dvd z (2*r+1))).trans (U.residue c k)
  rw [e] at l
  have o : u%2=1 := by
    by_contra! g
    have a := dvd_mul_of_dvd_left (dvd_pow (show 2∣u by omega) (by decide : 2≠0)) (d:ℤ)
    omega
  have q : u^2 ≡ 1 [ZMOD 8] := by
    have a : u≡1 [ZMOD 8] ∨ u≡3 [ZMOD 8] ∨ u≡5 [ZMOD 8] ∨ u≡7 [ZMOD 8] := by
      simp only [Int.ModEq];omega
    rcases a with f|f|f|f <;> exact (f.pow 2).trans (by decide)
  have hq := q.mul_right (d:ℤ)
  rw [Int.modEq_iff_dvd] at hq
  omega

theorem deltaU_prime {z b : ℤ} {n r k : ℕ} (pos : 0<z) (ev : 8∣z)
    (idx : 2*n+1=(2*r+1)*(2*k+1)) (hp : (2*k+1).Prime)
    (sq : U z (n+1)-U z n=b^2) :
    let c := traceU z (2*r+1)-2
    (∃ u : ℤ, deltaU c k=u^2) ∨ ((2*k+1)%8=1 ∧ (↑(2*k+1:ℕ):ℤ)∣deltaU z r) := by
  obtain ⟨d,u,pd,res,_,db,e⟩ := deltaU_reduce pos ev idx sq
  rcases (Nat.dvd_prime hp).mp pd with h|rfl
  · left;exact ⟨u,by simpa [h] using e⟩
  exact .inr ⟨res,db⟩

#print axioms deltaU_prime
end ErdosWoods.Three.Benelux.Vieta
