import OMAStatements.S_oeis_a053922

open List Nat OMA.S_oeis_a053922
-- Harvey P. Dale's conjecture on OEIS A053922, using Zhao Hui Du's square pattern.
theorem OMA.solution : type_of% @OMA.S_oeis_a053922.main := by
  intro n d hd
  let R := ofDigits 10 (replicate n 1)
  have geom (k : ℕ) : 10 ^ k = 9 * ofDigits 10 (replicate k 1) + 1 := by
    induction k <;> simp [replicate_succ, ofDigits_cons, pow_succ, *]; ring
  have scale (k d : ℕ) : ofDigits 10 (replicate k d) = d * ofDigits 10 (replicate k 1) := by
    induction k <;> simp [replicate_succ, ofDigits_cons, *]; ring
  have ok : ∀ x ∈ 4 :: (replicate n 2 ++ 6 :: replicate n 4),
      x = 2 ∨ x = 4 ∨ x = 6 := by
    intro x hx; simp at hx; omega
  have sq : sixesEight n ^ 2 = ofDigits 10 (4 :: (replicate n 2 ++ 6 :: replicate n 4)) := by
    simp only [sixesEight, ofDigits_cons, ofDigits_append, length_replicate, scale n 2, scale n 4]
    rw [geom, show (9 * R + 1 - 1) / 9 = R by omega]
    ring
  rw [sq, digits_ofDigits 10 (by decide)] at hd
  · exact ok d hd
  · intro x hx; have := ok x hx; omega
  · intro h; have := ok _ (getLast_mem h); omega
