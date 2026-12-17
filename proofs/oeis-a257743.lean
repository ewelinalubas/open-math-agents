import OMAStatements.S_oeis_a257743

namespace OMA.A257743
open OMA.S_oeis_a257743

lemma op_mul {f y : ℕ} (hy : y % 2 = 1) : oddPart (2 ^ f * y) = y := by
  unfold oddPart
  rw [Nat.factorization_mul (pow_ne_zero f (by decide)) (by omega), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by omega),
    add_zero, Nat.mul_div_cancel_left y (by positivity)]

lemma pre (y : ℕ) (hy2 : y % 2 = 1) (hy3 : y % 3 ≠ 0) :
    ∃ x, x % 2 = 1 ∧ x % 3 ≠ 0 ∧ x ≠ 1 ∧ ¬ x.Prime ∧ T x = y := by
  obtain ⟨e, he1, he⟩ : ∃ e, 1 ≤ e ∧ 2 ^ e * y % 9 = 7 := by
    have residues : ∀ r : Fin 9, r.val % 3 ≠ 0 →
        ∃ e : Fin 7, 1 ≤ e.val ∧ 2 ^ e.val * r.val % 9 = 7 := by decide
    obtain ⟨e, he, h⟩ := residues ⟨y % 9, Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.mod_mod_of_dvd y (by decide : 3 ∣ 9)] using hy3)
    exact ⟨e.val, he, (Nat.mul_mod_mod _ _ _).symm.trans h⟩

  have hP2 : 2 ∣ 2 ^ e * y := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) y
  let m := 2 ^ e * y / 3
  have hm : 3 * m + 1 = 2 ^ e * y := by dsimp [m]; omega
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.2 (by omega)
  have hgcd : Nat.gcd m 3 = 1 := (Nat.prime_three.coprime_iff_not_dvd.2 (by omega)).symm
  have hWm : Nat.ModEq m (2 ^ (m.totient * 6)) 1 := by
    have h := (Nat.ModEq.pow_totient hcop).pow 6; rwa [one_pow, ← pow_mul] at h
  have hW9 : Nat.ModEq 9 (2 ^ (m.totient * 6)) 1 := by
    have h := (show Nat.ModEq 9 (2 ^ 6) 1 by decide).pow m.totient
    rwa [one_pow, ← pow_mul, mul_comm] at h
  have htot : 0 < m.totient := Nat.totient_pos.2 (by omega)
  have hW2 : 2 ≤ 2 ^ (m.totient * 6) := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ m.totient * 6 by omega)
  have hQ9 : (2 ^ e * y) * 2 ^ (m.totient * 6) % 9 = 7 := (show Nat.ModEq 9 (2 ^ e * y) 7 from he).mul hW9
  have hQ2 := hP2.mul_right (2 ^ (m.totient * 6))
  obtain ⟨x, hx⟩ : ∃ x, 3 * x + 1 = (2 ^ e * y) * 2 ^ (m.totient * 6) :=
    ⟨(2 ^ e * y) * 2 ^ (m.totient * 6) / 3, by omega⟩
  have hxm : m < x := by have := Nat.mul_le_mul_left (2 ^ e * y) hW2; omega
  have hdvd : m ∣ x := by
    have h := hWm.mul_left (2 ^ e * y)
    rw [← hx, mul_one, ← hm] at h
    exact ((h.add_right_cancel' 1).cancel_left_of_coprime hgcd).dvd_iff dvd_rfl |>.mpr dvd_rfl
  refine ⟨x, by omega, by omega, by omega, fun hp => by rcases hp.eq_one_or_self_of_dvd m hdvd with h | h <;> omega, ?_⟩
  unfold T; rw [hx, show (2 ^ e * y) * 2 ^ (m.totient * 6) = 2 ^ (e + m.totient * 6) * y by rw [pow_add]; ring]
  exact op_mul hy2

lemma chain (N : ℕ) : ∃ n, n % 2 = 1 ∧ n % 3 ≠ 0 ∧
    (∀ k < N, T^[k] n ≠ 1 ∧ ¬ (T^[k] n).Prime) ∧ T^[N] n = 5 := by
  induction N with
  | zero => exact ⟨5, by decide, by decide, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | succ N ih =>
    obtain ⟨n, hn2, hn3, hk, hN⟩ := ih
    obtain ⟨x, hx2, hx3, hx1, hxp, hTx⟩ := pre n hn2 hn3
    refine ⟨x, hx2, hx3, fun k hk' => ?_, by show T^[N] (T x) = 5; rwa [hTx]⟩
    cases k with
    | zero => exact ⟨hx1, hxp⟩
    | succ j => show T^[j] (T x) ≠ 1 ∧ ¬ (T^[j] (T x)).Prime; rw [hTx]; exact hk j (by omega)

end OMA.A257743

open OMA.S_oeis_a257743 OMA.A257743 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257743.main := by
  intro N _
  obtain ⟨n, hn2, _, hk, hN5⟩ := chain N
  refine ⟨n, by omega, ?_⟩
  unfold a; rw [show oddPart n = n by simpa using op_mul (f := 0) hn2]
  have h := le_csInf (s := {k | T^[k] n = 1 ∨ (T^[k] n).Prime})
    ⟨N, Or.inr (by rw [hN5]; norm_num)⟩ fun b hb => by
      by_contra! h
      exact hb.elim (hk b h).1 (hk b h).2
  omega
