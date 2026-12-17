import OMAStatements.S_oeis_a326251

open OMA.S_oeis_a326251 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a326251.main) := by
  classical
  intro h
  let g : Digraph 4 := {(0, 3), (1, 2)}
  have hg : Noncrossing g := by
    simp [Noncrossing, g, Crosses]
  have hn : ¬ Nonnesting g := fun hn =>
    hn (0, 3) (by simp [g]) (1, 2) (by simp [g]) (by unfold Nests; decide)
  have hsub : (noncrossingGraphs 4).filter Nonnesting ⊂ noncrossingGraphs 4 :=
    Finset.filter_ssubset.mpr ⟨g, by simpa [noncrossingGraphs] using hg, hn⟩
  apply (Finset.card_lt_card hsub).ne
  simpa [noncrossingGraphs, noncrossingNonnestingGraphs, Finset.filter_filter] using (h 4).symm
