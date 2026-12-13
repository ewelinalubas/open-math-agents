import OMAStatements.S_oeis_a124000
import Mathlib.Tactic.Simproc.Factors

namespace OMA.A124000

abbrev Ω (m : ℕ) : ℕ := m.primeFactorsList.length

lemma Ω_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : Ω (a * b) = Ω a + Ω b := by
  simp [Ω, (Nat.perm_primeFactorsList_mul ha hb).length_eq]

lemma one_le_Ω {x : ℕ} (hx : 2 ≤ x) : 1 ≤ Ω x := by
  unfold Ω
  rcases h : x.primeFactorsList with _ | ⟨_, _⟩
  · rw [Nat.primeFactorsList_eq_nil] at h; omega
  · simp

lemma prime_of_Ω {x : ℕ} (hx : Ω x = 1) : x.Prime := by
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp hx
  have h0 : x ≠ 0 := by rintro rfl; simp at hr
  have hp : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hr]; simp)
  have := Nat.prod_primeFactorsList h0
  rw [hr] at this; simp at this; rwa [← this]

lemma le_sq {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (h : Ω (n.choose k) = 2) :
    n.choose k ≤ n ^ 2 := by
  have hz := Nat.choose_ne_zero hkn
  have hp := List.prod_le_pow_card (n.choose k).primeFactorsList n fun p hp => by
    have H := Nat.prime_of_mem_primeFactorsList hp
    have hd := (H.dvd_iff_one_le_factorization hz).1 (Nat.dvd_of_mem_primeFactorsList hp)
    simpa only [pow_one] using (Nat.pow_le_pow_right H.pos hd).trans (Nat.pow_factorization_choose_le hn)
  simpa only [Nat.prod_primeFactorsList hz, show (n.choose k).primeFactorsList.length = 2 from h] using hp

lemma choose3_le {n k : ℕ} (h3 : 3 ≤ k) (hk : k + 3 ≤ n) : n.choose 3 ≤ n.choose k := by
  have lower (j : ℕ) (hj : 3 ≤ j) (hh : j ≤ n / 2) : n.choose 3 ≤ n.choose j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hk2 : k ≤ n / 2
  · exact lower k h3 hk2
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact lower (n - k) (by omega) (by omega)

lemma two_case {n : ℕ} (hn : 4 ≤ n) (h : Ω (n.choose 2) = 2) :
    ∃ r, r.Prime ∧ (n.choose 2 = r * (2 * r + 1) ∨ n.choose 2 = r * (2 * r - 1)) := by
  have prime_left (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Ω (a * b) = 2) : a.Prime := by
    have := one_le_Ω ha
    have := one_le_Ω hb
    rw [Ω_mul (by omega) (by omega)] at h
    exact prime_of_Ω (by omega)
  rw [Nat.choose_two_right] at h ⊢
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * a * (2 * a - 1) = a * (2 * a - 1) * 2 by ring,
      Nat.mul_div_cancel _ two_pos] at h ⊢
    exact ⟨a, prime_left _ _ (by omega) (by omega) h, .inr rfl⟩
  · rw [show 2 * a + 1 - 1 = 2 * a by omega, show (2 * a + 1) * (2 * a) = a * (2 * a + 1) * 2 by ring,
      Nat.mul_div_cancel _ two_pos] at h ⊢
    exact ⟨a, prime_left _ _ (by omega) (by omega) h, .inl rfl⟩

end OMA.A124000

open OMA.A124000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a124000.main := by
  intro n k hk hkn hΩ
  by_cases h2 : k = 2 ∨ k = n - 2
  · have e : n.choose k = n.choose 2 := h2.elim (· ▸ rfl) (· ▸ Nat.choose_symm (by omega))
    rw [e] at hΩ ⊢
    have h := two_case (by omega) hΩ
    refine ⟨fun h6 h10 => ?_, fun _ => h⟩
    obtain ⟨r, hr, hm | hm⟩ := h <;> rcases hr.eq_two_or_odd' with rfl | ho
    · exact absurd hm (by simpa using h10)
    · rw [hm]; exact ho.mul (by obtain ⟨t, rfl⟩ := ho; exact ⟨2 * t + 1, by ring⟩)
    · exact absurd hm (by simpa using h6)
    · rw [hm]; exact ho.mul (by obtain ⟨t, rfl⟩ := ho; exact ⟨2 * t, by omega⟩)
  · have h3 := choose3_le (n := n) (k := k) (by omega) (by omega)
    have hsq := le_sq (by omega) (by omega) hΩ
    have hn : n ≤ 8 := by
      by_contra hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hd := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
      simp [Nat.descFactorial, Nat.factorial] at hd; nlinarith
    have hk8 : k ≤ 8 := by omega
    obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp hΩ
    interval_cases n <;> interval_cases k <;> (try omega) <;>
      simp [Nat.choose, Nat.primeFactorsList_ofNat] at hpq ⊢ <;> decide
