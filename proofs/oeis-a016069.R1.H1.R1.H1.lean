import OMAReductions.R_oeis_a016069_R1_H1_R1

private instance (k : ℕ) : Decidable (OMA.S_oeis_a016069.P k) := by
  unfold OMA.S_oeis_a016069.P
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a016069_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a016069_R1_H1_R1.H1
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
