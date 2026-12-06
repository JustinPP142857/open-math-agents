import OMAStatements.S_mo_266451

open OMA.S_mo_266451

-- Alternative to AndrewG179's proof in f84d4e7.
-- Both the zero bundle and O(-1) have zero cohomology.
-- Tensoring with O(1) separates their Euler characteristics.
theorem OMA.solution : type_of% @OMA.S_mo_266451.main := by
  rintro ⟨f, h⟩
  have e : cohom [-1] = cohom [] := by decide
  have a := h [-1] [1]
  rw [e, h] at a
  exact absurd a (by decide)
