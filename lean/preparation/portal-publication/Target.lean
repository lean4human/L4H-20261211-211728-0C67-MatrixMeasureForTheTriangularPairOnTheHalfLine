import Mathlib

def wishpool_target_prop : Prop :=
  let left : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 / 3 : ℝ) • !![1, 1, 1, 1;
                      0, 1, 0, 1;
                      0, 0, 1, 1;
                      0, 0, 0, 1]
  let right : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 / 3 : ℝ) • !![1, 0, 0, 0;
                      -1, 1, 0, 0;
                      -1, 0, 1, 0;
                      1, -1, -1, 1]
  let lowerTranspose := left.transpose
  right.det ≠ 0 ∧ lowerTranspose.det ≠ 0 ∧
    ∃ S : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ n : ℕ, (S n).det ≠ 0) ∧
      ∀ n : ℕ,
        lowerTranspose ^ (n + 1) * ((S (n + 1)).transpose * S (n + 1)) =
          ((S 0).transpose * S 0) * right ^ (n + 1)
