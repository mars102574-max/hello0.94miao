import Zeta.Certificate.DirichletBlock
import Enclosure.BinarySplit.Taylor

namespace Buthe.StageTwo.DirichletInterpolation

open Complex Finset

/-- Coefficient k serves every evaluation height near c. -/
noncomputable def moment (c : ℝ) (terms : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ n ∈ terms, (n : ℂ) ^ (-(1/2 + I*c)) * (-I * (Real.log n : ℂ))^k

noncomputable def polynomial (c delta : ℝ) (terms : Finset ℕ) (K : ℕ) : ℂ :=
  ∑ k ∈ range K, (moment c terms k) * (delta:ℂ)^k / k.factorial

noncomputable def radius (u : ℝ) (K : ℕ) : ℝ :=
  u^K / K.factorial * ((K+1:ℝ) / (K+1-u))

theorem exp_tail (z : ℂ) (u : ℝ) (K : ℕ) (bound : ‖z‖ ≤ u) (small : u < K+1) :
    ‖exp z - ∑ k ∈ range K, z^k/k.factorial‖ ≤ radius u K := by
  have direct := (norm_exp_sub_sum_le_exp_norm_sub_sum z K).trans
    (BSN.exp_sub_sum_le _ K (norm_nonneg z) (bound.trans_lt small))
  apply direct.trans
  unfold radius
  have hpos : 0 < (K:ℝ)+1-u := by linarith
  have hx : 0 ≤ u := (norm_nonneg z).trans bound
  have hy : 0 < (K:ℝ)+1-‖z‖ := by linarith
  gcongr

/-- A single set of moment enclosures can be shared by the two endpoints of every
    candidate in a height band. Every frequency in the band is bounded by u. -/
theorem head_error (c delta u : ℝ) (terms : Finset ℕ) (K : ℕ)
    (positive : ∀ n ∈ terms, 0 < n)
    (width : ∀ n ∈ terms, |delta| * Real.log n ≤ u) (small : u < K+1) :
    ‖(∑ n ∈ terms, (n:ℂ)^(-(1/2 + I*(c+delta)))) - polynomial c delta terms K‖ ≤
      terms.card * radius u K := by
  let a (n : ℕ) := (n:ℂ)^(-(1/2 + I*c))
  let v (n : ℕ) := -I * (Real.log n : ℂ) * delta
  have split (n : ℕ) (hn : 0 < n) :
      (n:ℂ)^(-(1/2 + I*(c+delta))) = a n * exp (v n) := by
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have logn : Complex.log (n:ℂ) = (Real.log n:ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0:ℝ) ≤ n)]
    rw [Complex.cpow_def_of_ne_zero nz]
    unfold a v
    rw [Complex.cpow_def_of_ne_zero nz, ← exp_add, logn]
    congr 1
    ring
  have poly : polynomial c delta terms K =
      ∑ n ∈ terms, a n * ∑ k ∈ range K, (v n)^k/k.factorial := by
    unfold polynomial moment
    simp_rw [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [v, a]
    rw [mul_pow]
    ring
  rw [poly, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ terms, ‖(n:ℂ)^(-(1/2+I*(c+delta))) - a n * ∑ k ∈ range K, (v n)^k/k.factorial‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ terms, radius u K := by
      apply Finset.sum_le_sum
      intro n hn
      have np := positive n hn
      have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
      have amp : ‖a n‖ ≤ 1 := by
        dsimp only [a]
        rw [Complex.norm_natCast_cpow_of_pos np]
        apply Real.rpow_le_one_of_one_le_of_nonpos one
        simp
      have d : ‖v n‖ ≤ u := by
        dsimp only [v]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg one), mul_comm]
        exact width n hn
      rw [split n np, ← mul_sub, norm_mul]
      exact (mul_le_mul_of_nonneg_right amp (norm_nonneg _)).trans (by
        rw [one_mul]; exact exp_tail (v n) u K d small)
    _ = _ := by simp

private def derivativeTerm (Q : ℕ) (L : Native.Fx) (base : Native.Fx × Native.Fx) :
    ℕ → Native.Fx × Native.Fx
  | 0 => base
  | k+1 =>
    let p := derivativeTerm Q L base k
    (Native.Fx.mul Q p.2 L, Native.Fx.neg (Native.Fx.mul Q p.1 L))

private theorem derivativeTerm_sound {Q : ℕ} (hQ : 0 < Q) {L : Native.Fx} {l : ℝ}
    {b : Native.Fx × Native.Fx} {z : ℂ} (hl : L.Encloses Q l)
    (hr : b.1.Encloses Q z.re) (hi : b.2.Encloses Q z.im) (k : ℕ) :
    (derivativeTerm Q L b k).1.Encloses Q (z*(-I*(l:ℂ))^k).re ∧
    (derivativeTerm Q L b k).2.Encloses Q (z*(-I*(l:ℂ))^k).im := by
  induction k with
  | zero => simpa [derivativeTerm] using And.intro hr hi
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    generalize z * (-I * (l:ℂ)) ^ k = a at *
    simpa [derivativeTerm, Complex.mul_re, Complex.mul_im] using
      And.intro (Native.Fx.mul_encloses hQ ih.2 hl)
        (Native.Fx.neg_encloses (Native.Fx.mul_encloses hQ ih.1 hl))

/-- Evaluate a moment term at an exact rational center on a common integer grid. -/
def momentTerm (tn td W n k : ℕ) : Option (Native.Fx × Native.Fx) := do
  let Q := Native.dyadic W
  let H ← (Native.Fx.ofEncl Q Native.piEncl).map (Native.Fx.divNat 2)
  let L ← (Native.logNat n W).bind (Native.Fx.ofEncl Q)
  let R ← (Native.invSqrtNat n Q).bind (Native.Fx.ofEncl Q)
  let (C,S) ← Native.Fx.cosSin Q H (Native.Fx.mul Q (Native.Fx.ofRat false tn td Q) L)
  return derivativeTerm Q L (Native.Fx.mul Q C R, Native.Fx.neg (Native.Fx.mul Q S R)) k

theorem momentTerm_sound {tn td W n k : ℕ} (hd : 0 < td) (hn : 0 < n)
    {v : Native.Fx × Native.Fx} (ok : momentTerm tn td W n k = some v) :
    let t := Enclosure.sfrac false tn td
    let z := (n:ℂ)^(-(1/2+I*t)) * (-I*(Real.log n:ℂ))^k
    v.1.Encloses (Native.dyadic W) z.re ∧ v.2.Encloses (Native.dyadic W) z.im := by
  obtain ⟨H,hH,L,⟨le,hle,hL⟩,R,⟨r,hr,hR⟩,cs,hcs,rfl⟩ := by
    simpa only [momentTerm, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using ok
  have q := Native.dyadic_pos W
  have logN := Native.Fx.ofEncl_encloses q (Native.logNat_encloses hle) hL
  have inv := Native.Fx.ofEncl_encloses q (Native.invSqrtNat_encloses hr) hR
  obtain ⟨hc,hs⟩ := Native.Fx.cosSin_encloses q (Native.halfPi_encloses hH)
    (Native.Fx.mul_encloses q (Native.Fx.ofRat_encloses q hd false) logN) hcs
  dsimp only
  apply derivativeTerm_sound q logN
  · rw [BSN.cpow_neg_s_mk _ tn td n rfl (Nat.ble_eq.mpr hn)]
    simpa [Enclosure.sfrac_false_div, mul_comm] using Native.Fx.mul_encloses q hc inv
  · rw [BSN.cpow_neg_s_mk _ tn td n rfl (Nat.ble_eq.mpr hn)]
    simpa [Enclosure.sfrac_false_div, mul_comm] using
      Native.Fx.neg_encloses (Native.Fx.mul_encloses q hs inv)

/-- A contiguous frequency block for one shared coefficient. -/
def momentBlock (tn td W start k : ℕ) : ℕ → Option (Native.Fx × Native.Fx)
  | 0 => some (Native.Fx.zero, Native.Fx.zero)
  | len+1 => do
    let p ← momentBlock tn td W start k len
    let a ← momentTerm tn td W (start+len) k
    return (p.1.add a.1, p.2.add a.2)

theorem momentBlock_sound {tn td W start k : ℕ} (hd : 0 < td) (hs : 0 < start) :
    ∀ len v, momentBlock tn td W start k len = some v →
      let z := moment (Enclosure.sfrac false tn td) (Ico start (start+len)) k
      v.1.Encloses (Native.dyadic W) z.re ∧ v.2.Encloses (Native.dyadic W) z.im
  | 0, _, ok => by
    cases ok
    simp [moment, Native.Fx.zero_encloses]
  | len+1, _, ok => by
    obtain ⟨p,hp,v,hv,rfl⟩ := by
      simpa only [momentBlock, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] using ok
    obtain ⟨hr,hi⟩ := momentBlock_sound hd hs len p hp
    obtain ⟨vr,vi⟩ := momentTerm_sound hd (by omega) hv
    simp only [moment, ← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right start len),
      Complex.add_re, Complex.add_im]
    exact ⟨Native.Fx.add_encloses hr vr, Native.Fx.add_encloses hi vi⟩

theorem momentBlock_append (c : ℝ) (start len more k : ℕ) :
    moment c (Ico start (start+len+more)) k =
      moment c (Ico start (start+len)) k + moment c (Ico (start+len) (start+len+more)) k :=
  (sum_Ico_consecutive _ (Nat.le_add_right start len) (Nat.le_add_right (start+len) more)).symm

/-- Small, exact rational rectangles for publishing a block of Taylor coefficients. -/
def momentRectangle (tn td W start k len : ℕ) : Option (Native.Encl × Native.Encl) := do
  let p ← momentBlock tn td W start k len
  return (Native.Fx.toEncl (Native.dyadic W) p.1, Native.Fx.toEncl (Native.dyadic W) p.2)

theorem momentRectangle_sound {tn td W start k len : ℕ} (hd : 0 < td) (hs : 0 < start)
    {x y : Native.Encl} (ok : momentRectangle tn td W start k len = some (x,y)) :
    let z := moment (Enclosure.sfrac false tn td) (Ico start (start+len)) k
    x.Encloses z.re ∧ y.Encloses z.im := by
  obtain ⟨p,hp,rfl,rfl⟩ := by
    simpa only [momentRectangle, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] using ok
  obtain ⟨pr,pi⟩ := momentBlock_sound hd hs len p hp
  exact ⟨Native.Fx.toEncl_encloses pr, Native.Fx.toEncl_encloses pi⟩

/-- A packet can bound a whole band of heights using only integer dimensions,
    without evaluating logarithms separately at every endpoint. -/
theorem first_head_tail {center delta : ℝ} {start stop : ℕ}
    (positive : 1 ≤ start) (bound : stop ≤ 16000) (width : |delta| ≤ 1/20) :
    ‖(∑ n ∈ Ico start stop, (n:ℂ)^(-(1/2+I*(center+delta)))) -
      polynomial center delta (Ico start stop) 40‖ ≤ (1:ℝ)/10^50 := by
  have log_upper : Real.log 16000 < 10 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    rw [show (10:ℝ) = ((10:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (show (27:ℝ)/10 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 10
    linarith only [hpow, (by norm_num : (16000:ℝ) < (27/10:ℝ)^10)]
  have positive' (n : ℕ) (hn : n ∈ Ico start stop) : 0 < n := positive.trans (mem_Ico.mp hn).1
  have localWidth (n : ℕ) (hn : n ∈ Ico start stop) : |delta| * Real.log n ≤ (1:ℝ)/2 := by
    have npos : (0:ℝ) < n := by exact_mod_cast positive' n hn
    have nmax : (n:ℝ) ≤ 16000 := by exact_mod_cast (mem_Ico.mp hn).2.le.trans bound
    have hlog := (Real.log_le_log npos nmax).trans log_upper.le
    calc |delta| * Real.log n ≤ (1/20:ℝ) * 10 :=
           mul_le_mul width hlog (by apply Real.log_nonneg; exact_mod_cast positive' n hn) (by norm_num)
      _ = _ := by norm_num
  apply (head_error center delta (1/2) (Ico start stop) 40 positive' localWidth (by norm_num)).trans
  have hc : ((Ico start stop).card : ℝ) ≤ 16000 := by
    rw [Nat.card_Ico]
    exact_mod_cast (Nat.sub_le _ _).trans bound
  calc ((Ico start stop).card:ℝ) * radius (1/2) 40 ≤ 16000 * radius (1/2) 40 :=
         mul_le_mul_of_nonneg_right hc (by norm_num [radius, Nat.factorial])
    _ ≤ _ := by norm_num [radius, Nat.factorial]

/-- Use externally proposed complex coefficients only after each coefficient's
    distance from its actual moment has been proved. Errors accumulate with the
    actual displacement from the common center. -/
theorem head_error_of_coefficients (c delta u : ℝ) (terms : Finset ℕ) (K : ℕ)
    (values : ℕ → ℂ) (errors : ℕ → ℝ)
    (positive : ∀ n ∈ terms, 0 < n)
    (width : ∀ n ∈ terms, |delta| * Real.log n ≤ u) (small : u < K+1)
    (coefficients : ∀ k < K, ‖moment c terms k - values k‖ ≤ errors k) :
    ‖(∑ n ∈ terms, (n:ℂ)^(-(1/2 + I*(c+delta)))) -
      ∑ k ∈ range K, values k * (delta:ℂ)^k / k.factorial‖ ≤
      terms.card * radius u K + ∑ k ∈ range K, errors k * |delta|^k / k.factorial := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (polynomial c delta terms K) _).trans
  apply add_le_add (head_error c delta u terms K positive width small)
  rw [polynomial, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  rw [← sub_div, ← sub_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  gcongr
  exact coefficients k (mem_range.mp hk)

end Buthe.StageTwo.DirichletInterpolation
