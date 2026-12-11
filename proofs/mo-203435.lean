import OMAStatements.S_mo_203435

-- Shorter proof by @MMexicann.
-- Multiplication by the norm-one unit 55 + 12√21 preserves x² - 21y².
theorem OMA.solution : type_of% @OMA.S_mo_203435.main := by
  intro h
  obtain ⟨⟨x,y,z⟩,⟨a,b,c,e⟩,m⟩ :=
    Set.exists_max_image _ Prod.fst h ⟨(5,1,1), by decide⟩
  dsimp at a b c e
  subst z
  have := m (55*x+252*y, 12*x+55*y, 12*x+55*y)
    ⟨by dsimp; omega, by dsimp; omega, rfl, by dsimp; nlinarith only [e]⟩
  dsimp at this
  omega
