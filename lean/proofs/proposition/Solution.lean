import Target

open Matrix
open scoped ComplexOrder MatrixOrder

lemma wp_real_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ (a : ℂ) :=
  Complex.nonneg_iff.mpr ⟨ha, rfl⟩

lemma wp_projection_psd {m : Type} [Fintype m] {P : Matrix m m ℂ}
    (h : Pᴴ = P) (hp : P * P = P) : P.PosSemidef := by
  simpa only [h, hp] using posSemidef_conjTranspose_mul_self P

lemma wp_complement {m : Type} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hp : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero]

-- Projection onto the span of the all-ones vector.
noncomputable def wpMean (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun _ _ => (n : ℂ)⁻¹

lemma wp_mean_herm (n : ℕ) : (wpMean n)ᴴ = wpMean n := by
  apply Matrix.ext
  intro i j
  simp [wpMean]

lemma wp_mean_sq (n : ℕ) (hn : 1 ≤ n) : wpMean n * wpMean n = wpMean n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, wpMean, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]

noncomputable def wpBlock {m : Type} [DecidableEq m] (P : Matrix m m ℂ)
    (u v : ℝ) : Matrix m m ℂ :=
  (u : ℂ) • P + (v : ℂ) • (1 - P)

lemma wp_blocks_mul {m : Type} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hp : P * P = P) (u v x y : ℝ) :
    wpBlock P u v * wpBlock P x y = wpBlock P (u * x) (v * y) := by
  have h₁ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hp, sub_self]
  have h₂ : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hp, sub_self]
  simp only [wpBlock, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hp, h₁, h₂, wp_complement hp, smul_zero, add_zero, zero_add, smul_smul, Complex.ofReal_mul, mul_comm]

lemma wp_blocks_psd {m : Type} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hh : Pᴴ = P) (hp : P * P = P) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (wpBlock P u v).PosSemidef := by
  have hq : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hh]
  exact ((wp_projection_psd hh hp).smul (wp_real_nonneg hu)).add
    ((wp_projection_psd hq (wp_complement hp)).smul (wp_real_nonneg hv))

-- A negative coefficient can occur on a zero subspace, as for 1 - c when n = 1.
lemma wp_sqrt_piece {m : Type} [Fintype m] {P : Matrix m m ℂ}
    (hp : P.PosSemidef) (u : ℝ) (hu : ((u : ℂ) • P).PosSemidef) :
    ((Real.sqrt u * Real.sqrt u : ℝ) : ℂ) • P = (u : ℂ) • P := by
  rcases le_total 0 u with h | h
  · rw [Real.mul_self_sqrt h]
  · have hneg := (hp.smul (wp_real_nonneg (neg_nonneg.mpr h))).nonneg
    rw [Complex.ofReal_neg, neg_smul, neg_nonneg] at hneg
    rw [Real.sqrt_eq_zero_of_nonpos h, zero_mul, Complex.ofReal_zero, zero_smul]
    exact le_antisymm hu.nonneg hneg

lemma wp_blocks_sqrt {m : Type} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hh : Pᴴ = P) (hp : P * P = P) {u v : ℝ} (h : (wpBlock P u v).PosSemidef) :
    wpBlock P (Real.sqrt u) (Real.sqrt v) * wpBlock P (Real.sqrt u) (Real.sqrt v) =
      wpBlock P u v := by
  have hq : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hh]
  have h₁ := h.conjTranspose_mul_mul_same P
  have h₂ := h.conjTranspose_mul_mul_same (1 - P)
  have hpq : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hp, sub_self]
  have hqp : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hp, sub_self]
  simp only [hh, hq, wpBlock, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    hp, hpq, hqp, wp_complement hp, smul_zero, zero_add, add_zero] at h₁ h₂
  rw [wp_blocks_mul hp]
  exact congrArg₂ (· + ·) (wp_sqrt_piece (wp_projection_psd hh hp) u h₁)
    (wp_sqrt_piece (wp_projection_psd hq (wp_complement hp)) v h₂)

lemma wp_gram {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {d : Type} [Fintype d]
    (X : Matrix d (Fin n) ℂ) (hg : ∀ i j, (Xᴴ * X) i j = if i = j then 1 else (c : ℂ)) :
    Xᴴ * X = wpBlock (wpMean n) (1 + ((n : ℝ) - 1) * c) (1 - c) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Matrix.ext
  intro i j
  rw [hg]
  simp only [wpBlock, wpMean, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  push_cast
  split <;> field_simp <;> ring

lemma wp_diag {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) (i : Fin n) :
    wpBlock (wpMean n) x y i i = (((x + ((n : ℝ) - 1) * y) / n : ℝ) : ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [wpBlock, wpMean, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul]
  push_cast
  field_simp

lemma wp_inverse_block {m : Type} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hp : P * P = P) (x y : ℝ) :
    wpBlock P x⁻¹ y⁻¹ * (wpBlock P x y * wpBlock P x y) = wpBlock P x y := by
  have hid (t : ℝ) : t⁻¹ * (t * t) = t := by
    by_cases ht : t = 0
    · simp [ht]
    · rw [inv_mul_cancel_left₀ ht]
  rw [wp_blocks_mul hp, wp_blocks_mul hp, hid, hid]

-- With C the pseudoinverse of B, W = X C carries the columns of B to the states.
lemma wp_transfer {m d : Type} [Fintype m] [Fintype d]
    (X : Matrix d m ℂ) (B C : Matrix m m ℂ)
    (hb : Bᴴ = B) (hc : Cᴴ = C) (hg : Xᴴ * X = B * B) (hi : C * (B * B) = B) :
    ∃ W : Matrix d m ℂ, Wᴴ * X = B ∧ W * B = X ∧ W * Wᴴ * W = W := by
  let W := X * C
  have hw : Wᴴ * X = B := by
    unfold W
    rw [conjTranspose_mul, hc, Matrix.mul_assoc, hg, hi]
  have hw' : Xᴴ * W = B := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hb] using congrArg
      Matrix.conjTranspose hw
  have hx : Xᴴ * (X - W * B) = 0 := by
    rw [Matrix.mul_sub, hg, ← Matrix.mul_assoc, hw', sub_self]
  have hwx : Wᴴ * (X - W * B) = 0 := by
    rw [show Wᴴ = C * Xᴴ by simp only [W, conjTranspose_mul, hc], Matrix.mul_assoc, hx,
      Matrix.mul_zero]
  have heq : W * B = X := by
    have hz : (X - W * B)ᴴ * (X - W * B) = 0 := by
      rw [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, hx, Matrix.mul_assoc, hwx,
        Matrix.mul_zero, sub_zero]
    exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)).symm
  refine ⟨W, hw, heq, ?_⟩
  rw [show W * Wᴴ * W = W * Wᴴ * (X * C) from rfl, ← Matrix.mul_assoc, Matrix.mul_assoc W Wᴴ X,
    hw, heq]

-- For E the i-th coordinate projection, R = aI - EB satisfies Rᴴ B R = a(aB - BEB).
lemma wp_dual_psd {m : Type} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hb : B.PosSemidef) {a : ℝ} (ha : 0 < a)
    (i : m) (hi : B i i = (a : ℂ)) :
    ((a : ℂ) • B - B * single i i 1 * B).PosSemidef := by
  let E : Matrix m m ℂ := single i i 1
  let D := (a : ℂ) • B - B * E * B
  let R : Matrix m m ℂ := (a : ℂ) • 1 - E * B
  have he : E * B * E = (a : ℂ) • E := by
    simp only [E, single_mul_mul_single, hi, one_mul, mul_one, smul_single, smul_eq_mul]
  have hzero : E * D = 0 := by
    unfold D
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc E (B * E) B,
      ← Matrix.mul_assoc E B E, he, Matrix.smul_mul, sub_self]
  have hr : B * R = D := by
    unfold R D
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc]
  have heh : Eᴴ = E := by simp [E]
  have hrh : Rᴴ = (a : ℂ) • (1 : Matrix m m ℂ) - B * E := by
    simp [R, heh, hb.isHermitian.eq]
  have h := hb.conjTranspose_mul_mul_same R
  rw [Matrix.mul_assoc, hr, hrh, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc, hzero, Matrix.mul_zero, sub_zero] at h
  have hh := h.smul (wp_real_nonneg (inv_nonneg.mpr ha.le))
  rw [Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')] at hh
  exact hh

lemma wp_trace_pos {m : Type} [Fintype m] [DecidableEq m]
    {D Z : Matrix m m ℂ} (hd : D.PosSemidef) (hz : Z.PosSemidef) :
    0 ≤ (D * Z).trace := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz.nonneg
  rw [hA, star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (hd.mul_mul_conjTranspose_same A).trace_nonneg

lemma wp_dual_bound {m : Type} [Fintype m] [DecidableEq m]
    {B Z : Matrix m m ℂ} (hb : B.PosSemidef) (hz : Z.PosSemidef)
    {a : ℝ} (ha : 0 < a) (i : m) (hi : B i i = (a : ℂ)) :
    ((B * Z * B) i i).re ≤ a * (B * Z).trace.re := by
  have ht := wp_trace_pos (wp_dual_psd hb ha i hi) hz
  have he : (B * single i i 1 * B * Z).trace = (B * Z * B) i i := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm B, Matrix.mul_assoc, Matrix.trace_single_mul, one_smul,
      Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, he] at ht
  have h := (Complex.nonneg_iff.mp ht).1
  simpa only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sub_nonneg] using h

lemma wp_trace_sum {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (W : Matrix d (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (hd : ∀ i, B i i = (a : ℂ)) (hw : Wᴴ * (W * B) = B)
    (M : Fin n → Matrix d d ℂ) (hm : IsPOVM M) :
    ∑ i, (B * (Wᴴ * M i * W)).trace.re = n * a := by
  have he : (∑ i, Wᴴ * M i * W) = Wᴴ * W := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hm.2, Matrix.mul_one]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, he, Matrix.trace_mul_comm,
    Matrix.mul_assoc, hw]
  simp [Matrix.trace, Matrix.diag, hd, nsmul_eq_mul]

lemma wp_expect {n : ℕ} {d : Type} [Fintype d] (X : Matrix d (Fin n) ℂ)
    (i : Fin n) (M : Matrix d d ℂ) :
    expect (fun k => X k i) M = ((Xᴴ * (M * X)) i i).re := by
  rfl

lemma wp_upper {n : ℕ} (hn : 1 ≤ n) {d : Type} [Fintype d] [DecidableEq d]
    (X W : Matrix d (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (hb : B.PosSemidef) (ha : 0 < a) (hd : ∀ i, B i i = (a : ℂ))
    (hw : Wᴴ * X = B) (hx : W * B = X) (M : Fin n → Matrix d d ℂ) (hm : IsPOVM M) :
    succProb (fun _ => (1 : ℝ) / n) (fun i k => X k i) M ≤ a ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := wp_trace_sum W B a hd (by rw [hx, hw]) M hm
  unfold succProb
  calc
    _ ≤ ∑ i, (1 : ℝ) / n * (a * (B * (Wᴴ * M i * W)).trace.re) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [wp_expect, ← hx, conjTranspose_mul, hb.isHermitian.eq]
      simpa only [Matrix.mul_assoc] using wp_dual_bound hb
        ((hm.1 i).conjTranspose_mul_mul_same W) ha i (hd i)
    _ = a ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
      field_simp

-- Assign the orthogonal complement of the state span to outcome k.
noncomputable def wpMeasurement {n : ℕ} {d : Type} [DecidableEq d]
    (W : Matrix d (Fin n) ℂ) (k i : Fin n) : Matrix d d ℂ :=
  W * single i i (1 : ℂ) * Wᴴ + if i = k then 1 - W * Wᴴ else 0

lemma wp_povm {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (W : Matrix d (Fin n) ℂ) (k : Fin n) (hw : W * Wᴴ * W = W) :
    IsPOVM (wpMeasurement W k) := by
  have hp : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by rw [← Matrix.mul_assoc, hw]
  have hq : (1 - W * Wᴴ).PosSemidef :=
    wp_projection_psd (by simp) (wp_complement hp)
  constructor
  · intro i
    have he : (single i i (1 : ℂ)).PosSemidef :=
      wp_projection_psd (by simp) (by rw [single_mul_single_same, one_mul])
    unfold wpMeasurement
    apply (he.mul_mul_conjTranspose_same W).add
    split
    · exact hq
    · exact PosSemidef.zero
  · unfold wpMeasurement
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one,
      Matrix.mul_one, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
    abel

lemma wp_attain_entry {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (X W : Matrix d (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (hb : Bᴴ = B) (hw : Wᴴ * X = B) (hx : W * B = X)
    (k i : Fin n) (hi : B i i = (a : ℂ)) :
    expect (fun j => X j i) (wpMeasurement W k i) = a ^ 2 := by
  have hzero : (1 - W * Wᴴ) * X = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hw, hx, sub_self]
  have hrest : (if i = k then (1 : Matrix d d ℂ) - W * Wᴴ else 0) * X = 0 := by
    split
    · exact hzero
    · exact Matrix.zero_mul _
  have hw' : Xᴴ * W = B := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hb] using
      congrArg Matrix.conjTranspose hw
  have he : (B * single i i (1 : ℂ) * B) i i = (a : ℂ) * a := by
    rw [Matrix.mul_apply]
    have h0 (j : Fin n) (hj : j ≠ i) : (B * single i i (1 : ℂ)) i j * B j i = 0 := by
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => h0 j hj),
      Matrix.mul_single_apply_same, mul_one, hi]
  rw [wp_expect, wpMeasurement, Matrix.add_mul, hrest, add_zero, Matrix.mul_assoc _ Wᴴ X,
    hw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw', he]
  simp [pow_two]

lemma wp_attain {n : ℕ} (hn : 1 ≤ n) {d : Type} [Fintype d] [DecidableEq d]
    (X W : Matrix d (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (hb : Bᴴ = B) (hd : ∀ i, B i i = (a : ℂ)) (hw : Wᴴ * X = B) (hx : W * B = X)
    (k : Fin n) :
    succProb (fun _ => (1 : ℝ) / n) (fun i j => X j i) (wpMeasurement W k) = a ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he := fun i => wp_attain_entry X W B a hb hw hx k i (hd i)
  simp only [succProb, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma wp_optimal {n : ℕ} (hn : 1 ≤ n) {d : Type} [Fintype d] [DecidableEq d]
    (X : Matrix d (Fin n) ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (hb : B.PosSemidef) (hc : Cᴴ = C) (hg : Xᴴ * X = B * B)
    (hi : C * (B * B) = B) (ha : 0 < a) (hd : ∀ i, B i i = (a : ℂ)) :
    optSucc (fun _ => (1 : ℝ) / n) (fun i j => X j i) = a ^ 2 := by
  obtain ⟨W, hw, hx, hp⟩ := wp_transfer X B C hb.isHermitian.eq hc hg hi
  let k : Fin n := ⟨0, hn⟩
  unfold optSucc
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨wpMeasurement W k, wp_povm W k hp,
      (wp_attain hn X W B a hb.isHermitian.eq hd hw hx k).symm⟩
  · rintro s ⟨M, hm, rfl⟩
    exact wp_upper hn X W B a hb ha hd hw hx M hm

lemma wp_diag_pos {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    0 < (Real.sqrt (1 + ((n : ℝ) - 1) * c) + ((n : ℝ) - 1) * Real.sqrt (1 - c)) / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply div_pos _ (zero_lt_one.trans_le hn')
  rcases hn'.eq_or_lt with h | h
  · simp [← h]
  have hh : 0 < (n : ℝ) - 1 := sub_pos.mpr h
  rcases le_total 0 c with hc | hc
  · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (by positivity)
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (mul_pos hh (Real.sqrt_pos.2 (by linarith)))

lemma wp_symmetric {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {d : Type} [Fintype d] [DecidableEq d]
    (φ : Fin n → d → ℂ) (hg : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else (c : ℂ)) :
    optSucc (fun _ => (1 : ℝ) / n) φ = Fn n c := by
  let X : Matrix d (Fin n) ℂ := Matrix.of fun j i => φ i j
  let x := Real.sqrt (1 + ((n : ℝ) - 1) * c)
  let y := Real.sqrt (1 - c)
  let B := wpBlock (wpMean n) x y
  let C := wpBlock (wpMean n) x⁻¹ y⁻¹
  have hp := wp_mean_sq n hn
  have hh := wp_mean_herm n
  have hG := wp_gram hn c X hg
  have hpsd := posSemidef_conjTranspose_mul_self X
  rw [hG] at hpsd
  have hb : B.PosSemidef := wp_blocks_psd hh hp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc : C.PosSemidef := wp_blocks_psd hh hp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hsq : Xᴴ * X = B * B := hG.trans (wp_blocks_sqrt hh hp hpsd).symm
  unfold Fn
  rw [← div_pow]
  exact wp_optimal hn X B C _ hb hc.isHermitian.eq hsq (wp_inverse_block hp x y)
    (wp_diag_pos hn c) (wp_diag hn x y)

-- The difference of the two roots is nonnegative and increasing on [0,1].
lemma wp_fn_gap {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Fn n c = ((n : ℝ) ^ 2 - ((n : ℝ) - 1) *
      (Real.sqrt (1 + ((n : ℝ) - 1) * c) - Real.sqrt (1 - c)) ^ 2) / (n : ℝ) ^ 2 := by
  have hk : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hu : 0 ≤ 1 + ((n : ℝ) - 1) * c := add_nonneg zero_le_one (mul_nonneg hk hc.1)
  have hid (x y k : ℝ) :
      (x + k * y) ^ 2 = (k + 1) * (x ^ 2 + k * y ^ 2) - k * (x - y) ^ 2 := by ring
  unfold Fn
  rw [hid, Real.sq_sqrt hu, Real.sq_sqrt (sub_nonneg.mpr hc.2)]
  ring

lemma wp_antitone (n : ℕ) (hn : 1 ≤ n) : AntitoneOn (Fn n) (Set.Icc 0 1) := by
  intro c hc b hb hcb
  have hk : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have h0 : 0 ≤ Real.sqrt (1 + ((n : ℝ) - 1) * c) - Real.sqrt (1 - c) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt ((sub_le_self _ hc.1).trans
      (le_add_of_nonneg_right (mul_nonneg hk hc.1))))
  have h1 : Real.sqrt (1 + ((n : ℝ) - 1) * c) - Real.sqrt (1 - c) ≤
      Real.sqrt (1 + ((n : ℝ) - 1) * b) - Real.sqrt (1 - b) :=
    sub_le_sub (Real.sqrt_le_sqrt (by gcongr)) (Real.sqrt_le_sqrt (by gcongr))
  rw [wp_fn_gap hn hb, wp_fn_gap hn hc]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) hk) _) (sq_nonneg _)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, wp_antitone⟩
  intro n hn c d _ _ φ hg
  exact wp_symmetric hn c φ hg
