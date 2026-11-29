import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R1
-- Credit: @ijohanne
-- H1 := ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n p i hi
  cases p with
  | zero => simp
  | succ p =>
    have h := Nat.mod_add_div n (p + 1)
    rw [hi] at h
    have hsub : n - i = (p + 1) * (n / (p + 1)) := by omega
    rw [hsub, Nat.mul_div_cancel_left _ (Nat.succ_pos p)]

