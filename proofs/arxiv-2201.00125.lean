import OMAStatements.S_arxiv_2201_00125

-- On ℝ with n = d = 1 and a = b = 1, c = 2, every vector family is balanced,
-- but ‖f v‖ ≤ ‖f‖ * ‖v‖ = 1 < 2.
open OMA.S_arxiv_2201_00125 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_00125.main) := fun h => by
  obtain ⟨f, v, -, -, -, e⟩ := (h ℝ ℝ 1 1 (by simp) one_pos le_rfl 1 1 2 (by norm_num)).2
    ⟨1, 1, 1, one_pos, one_pos, one_pos, by simp [balanced], by simp [balanced], by simp [balanced]⟩
  obtain ⟨a, b, c⟩ := e 0
  have := (f 0).le_opNorm (v 0)
  rw [a, b, c] at this
  norm_num at this
