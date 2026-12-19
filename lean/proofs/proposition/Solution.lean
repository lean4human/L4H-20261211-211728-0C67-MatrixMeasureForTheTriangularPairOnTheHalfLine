import Mathlib
import Target

private noncomputable def c67Left : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 3 : ℝ) • !![1, 1, 1, 1;
                    0, 1, 0, 1;
                    0, 0, 1, 1;
                    0, 0, 0, 1]

private noncomputable def c67Right : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 3 : ℝ) • !![1, 0, 0, 0;
                    -1, 1, 0, 0;
                    -1, 0, 1, 0;
                    1, -1, -1, 1]

private def c67R3 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    -1, 1, 0, 0;
    -1, 0, 1, 0;
     1, -1, -1, 1]

private def c67R3sq : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    -2, 1, 0, 0;
    -2, 0, 1, 0;
     4, -2, -2, 1]

private lemma c67_r3sq : c67R3 ^ 2 = c67R3sq := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, c67R3, c67R3sq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma c67_inv : (9 : ℝ) • c67Right * c67Left.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c67Right, c67Left, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma c67_inv2 : ((9 : ℝ) • c67Right) ^ 2 * c67Left.transpose ^ 2 = 1 := by
  calc ((9 : ℝ) • c67Right) ^ 2 * c67Left.transpose ^ 2
      = (9 : ℝ) • c67Right * ((9 : ℝ) • c67Right * c67Left.transpose) * c67Left.transpose := by
          simp [pow_two, Matrix.mul_assoc]
    _ = (9 : ℝ) • c67Right * 1 * c67Left.transpose := by rw [c67_inv]
    _ = 1 := by rw [Matrix.mul_one, c67_inv]

private lemma c67_right_eq : c67Right = (1 / 3 : ℝ) • c67R3 := rfl

private lemma c67_sym_conj1 (M M1 : Matrix (Fin 4) (Fin 4) ℝ)
    (hM1 : M1.transpose = M1)
    (heq : c67Left.transpose * M1 = M * c67Right) :
    (c67R3 * M * c67R3).transpose = c67R3 * M * c67R3 := by
  have hmul : M1 = (9 : ℝ) • c67Right * M * c67Right := by
    calc M1 = 1 * M1 := (Matrix.one_mul M1).symm
      _ = ((9 : ℝ) • c67Right * c67Left.transpose) * M1 := by rw [c67_inv]
      _ = (9 : ℝ) • c67Right * (c67Left.transpose * M1) := by rw [Matrix.mul_assoc]
      _ = (9 : ℝ) • c67Right * (M * c67Right) := by rw [heq]
      _ = (9 : ℝ) • c67Right * M * c67Right := by rw [Matrix.mul_assoc]
  have hscale : (9 : ℝ) • c67Right * M * c67Right = c67R3 * M * c67R3 := by
    rw [c67_right_eq]
    simp only [smul_smul, Matrix.smul_mul, Matrix.mul_smul]
    norm_num
  rw [← hscale, ← hmul, hM1]

private lemma c67_sym_conj2 (M M2 : Matrix (Fin 4) (Fin 4) ℝ)
    (hM2 : M2.transpose = M2)
    (heq : c67Left.transpose ^ 2 * M2 = M * c67Right ^ 2) :
    (c67R3sq * M * c67R3sq).transpose = c67R3sq * M * c67R3sq := by
  have hmul : M2 = ((9 : ℝ) • c67Right) ^ 2 * M * c67Right ^ 2 := by
    calc M2 = 1 * M2 := (Matrix.one_mul M2).symm
      _ = (((9 : ℝ) • c67Right) ^ 2 * c67Left.transpose ^ 2) * M2 := by rw [c67_inv2]
      _ = ((9 : ℝ) • c67Right) ^ 2 * (c67Left.transpose ^ 2 * M2) := by rw [Matrix.mul_assoc]
      _ = ((9 : ℝ) • c67Right) ^ 2 * (M * c67Right ^ 2) := by rw [heq]
      _ = ((9 : ℝ) • c67Right) ^ 2 * M * c67Right ^ 2 := by rw [Matrix.mul_assoc]
  have hscale : ((9 : ℝ) • c67Right) ^ 2 * M * c67Right ^ 2 = c67R3sq * M * c67R3sq := by
    rw [← c67_r3sq, c67_right_eq]
    simp only [pow_two, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
    norm_num
  rw [← hscale, ← hmul, hM2]

private lemma c67_quadratic_zero (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hMsym : M.transpose = M)
    (h1 : (c67R3 * M * c67R3).transpose = c67R3 * M * c67R3)
    (h2 : (c67R3sq * M * c67R3sq).transpose = c67R3sq * M * c67R3sq) :
    2 * M 0 0 + M 1 1 + 2 * M 1 2 + M 2 2 = 0 := by
  have s01 : M 1 0 = M 0 1 := by simpa using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 1) hMsym
  have s02 : M 2 0 = M 0 2 := by simpa using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 2) hMsym
  have s03 : M 3 0 = M 0 3 := by simpa using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 3) hMsym
  have s12 : M 2 1 = M 1 2 := by simpa using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 1 2) hMsym
  have s13 : M 3 1 = M 1 3 := by simpa using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 1 3) hMsym
  have s23 : M 3 2 = M 2 3 := by simpa using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 2 3) hMsym
  have e1_01 : (c67R3 * M * c67R3) 1 0 - (c67R3 * M * c67R3) 0 1 = 0 := by
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 1) h1
    simp only [Matrix.transpose_apply] at this; linarith
  have e1_02 : (c67R3 * M * c67R3) 2 0 - (c67R3 * M * c67R3) 0 2 = 0 := by
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 2) h1
    simp only [Matrix.transpose_apply] at this; linarith
  have e1_03 : (c67R3 * M * c67R3) 3 0 - (c67R3 * M * c67R3) 0 3 = 0 := by
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 3) h1
    simp only [Matrix.transpose_apply] at this; linarith
  have e1_12 : (c67R3 * M * c67R3) 2 1 - (c67R3 * M * c67R3) 1 2 = 0 := by
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 1 2) h1
    simp only [Matrix.transpose_apply] at this; linarith
  have e1_13 : (c67R3 * M * c67R3) 3 1 - (c67R3 * M * c67R3) 1 3 = 0 := by
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 1 3) h1
    simp only [Matrix.transpose_apply] at this; linarith
  have e2_01 : (c67R3sq * M * c67R3sq) 1 0 - (c67R3sq * M * c67R3sq) 0 1 = 0 := by
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 1) h2
    simp only [Matrix.transpose_apply] at this; linarith
  have e2_02 : (c67R3sq * M * c67R3sq) 2 0 - (c67R3sq * M * c67R3sq) 0 2 = 0 := by
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 2) h2
    simp only [Matrix.transpose_apply] at this; linarith
  have e2_03 : (c67R3sq * M * c67R3sq) 3 0 - (c67R3sq * M * c67R3sq) 0 3 = 0 := by
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 3) h2
    simp only [Matrix.transpose_apply] at this; linarith
  have hcomb :
      (-2) * ((c67R3 * M * c67R3) 1 0 - (c67R3 * M * c67R3) 0 1) +
      (-5) * ((c67R3 * M * c67R3) 2 0 - (c67R3 * M * c67R3) 0 2) +
      (-6) * ((c67R3 * M * c67R3) 3 0 - (c67R3 * M * c67R3) 0 3) +
      (-3 / 2) * ((c67R3 * M * c67R3) 2 1 - (c67R3 * M * c67R3) 1 2) +
      (-3) * ((c67R3 * M * c67R3) 3 1 - (c67R3 * M * c67R3) 1 3) +
      (1 / 2) * ((c67R3sq * M * c67R3sq) 1 0 - (c67R3sq * M * c67R3sq) 0 1) +
      (1 / 2) * ((c67R3sq * M * c67R3sq) 2 0 - (c67R3sq * M * c67R3sq) 0 2) +
      (3 / 4) * ((c67R3sq * M * c67R3sq) 3 0 - (c67R3sq * M * c67R3sq) 0 3) = 0 := by
    rw [e1_01, e1_02, e1_03, e1_12, e1_13, e2_01, e2_02, e2_03]
    norm_num
  have hident :
      (-2) * ((c67R3 * M * c67R3) 1 0 - (c67R3 * M * c67R3) 0 1) +
      (-5) * ((c67R3 * M * c67R3) 2 0 - (c67R3 * M * c67R3) 0 2) +
      (-6) * ((c67R3 * M * c67R3) 3 0 - (c67R3 * M * c67R3) 0 3) +
      (-3 / 2) * ((c67R3 * M * c67R3) 2 1 - (c67R3 * M * c67R3) 1 2) +
      (-3) * ((c67R3 * M * c67R3) 3 1 - (c67R3 * M * c67R3) 1 3) +
      (1 / 2) * ((c67R3sq * M * c67R3sq) 1 0 - (c67R3sq * M * c67R3sq) 0 1) +
      (1 / 2) * ((c67R3sq * M * c67R3sq) 2 0 - (c67R3sq * M * c67R3sq) 0 2) +
      (3 / 4) * ((c67R3sq * M * c67R3sq) 3 0 - (c67R3sq * M * c67R3sq) 0 3) =
      2 * M 0 0 + M 1 1 + 2 * M 1 2 + M 2 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, c67R3, c67R3sq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    rw [s01, s02, s03, s12, s13, s23]
    ring
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  rcases h with ⟨_, _, S, hdet, hrec⟩
  have hrec0 : c67Left.transpose * ((S 1).transpose * S 1) =
      ((S 0).transpose * S 0) * c67Right := by
    simpa [c67Left, c67Right] using hrec 0
  have hrec1 : c67Left.transpose ^ 2 * ((S 2).transpose * S 2) =
      ((S 0).transpose * S 0) * c67Right ^ 2 := by
    simpa [c67Left, c67Right] using hrec 1
  have hsym0 : ((S 0).transpose * S 0).transpose = (S 0).transpose * S 0 := by
    simp [Matrix.transpose_mul]
  have hsym1 : ((S 1).transpose * S 1).transpose = (S 1).transpose * S 1 := by
    simp [Matrix.transpose_mul]
  have hsym2 : ((S 2).transpose * S 2).transpose = (S 2).transpose * S 2 := by
    simp [Matrix.transpose_mul]
  have hc1 := c67_sym_conj1 _ _ hsym1 hrec0
  have hc2 := c67_sym_conj2 _ _ hsym2 hrec1
  have hq := c67_quadratic_zero _ hsym0 hc1 hc2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at hq
  have hsq : 2 * (S 0 0 0) ^ 2 + 2 * (S 0 1 0) ^ 2 + 2 * (S 0 2 0) ^ 2 + 2 * (S 0 3 0) ^ 2 +
      (S 0 0 1 + S 0 0 2) ^ 2 + (S 0 1 1 + S 0 1 2) ^ 2 +
      (S 0 2 1 + S 0 2 2) ^ 2 + (S 0 3 1 + S 0 3 2) ^ 2 = 0 := by
    linear_combination hq
  have h00 : S 0 0 0 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (S 0 0 0), sq_nonneg (S 0 1 0), sq_nonneg (S 0 2 0), sq_nonneg (S 0 3 0),
      sq_nonneg (S 0 0 1 + S 0 0 2), sq_nonneg (S 0 1 1 + S 0 1 2),
      sq_nonneg (S 0 2 1 + S 0 2 2), sq_nonneg (S 0 3 1 + S 0 3 2)])
  have h10 : S 0 1 0 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (S 0 0 0), sq_nonneg (S 0 1 0), sq_nonneg (S 0 2 0), sq_nonneg (S 0 3 0),
      sq_nonneg (S 0 0 1 + S 0 0 2), sq_nonneg (S 0 1 1 + S 0 1 2),
      sq_nonneg (S 0 2 1 + S 0 2 2), sq_nonneg (S 0 3 1 + S 0 3 2)])
  have h20 : S 0 2 0 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (S 0 0 0), sq_nonneg (S 0 1 0), sq_nonneg (S 0 2 0), sq_nonneg (S 0 3 0),
      sq_nonneg (S 0 0 1 + S 0 0 2), sq_nonneg (S 0 1 1 + S 0 1 2),
      sq_nonneg (S 0 2 1 + S 0 2 2), sq_nonneg (S 0 3 1 + S 0 3 2)])
  have h30 : S 0 3 0 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (S 0 0 0), sq_nonneg (S 0 1 0), sq_nonneg (S 0 2 0), sq_nonneg (S 0 3 0),
      sq_nonneg (S 0 0 1 + S 0 0 2), sq_nonneg (S 0 1 1 + S 0 1 2),
      sq_nonneg (S 0 2 1 + S 0 2 2), sq_nonneg (S 0 3 1 + S 0 3 2)])
  have hcol0 : ∀ k : Fin 4, S 0 k 0 = 0 := by
    intro k
    fin_cases k
    · exact h00
    · exact h10
    · exact h20
    · exact h30
  have hdet0 : (S 0).det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
  exact hdet 0 hdet0
