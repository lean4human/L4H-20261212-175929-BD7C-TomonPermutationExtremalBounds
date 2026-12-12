import TomonPadding

open scoped BigOperators

namespace TomonProof

private def orderSize (s : ℕ) : ℕ := ((2 : ℕ) ^ s) ^ (2 * s)

private theorem orderSize_mono : StrictMono orderSize := by
  intro s t hst
  unfold orderSize
  rw [← pow_mul, ← pow_mul]
  apply pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))
  nlinarith [Nat.mul_pos (show 0 < t by omega) (show 0 < t - s by omega),
    Nat.mul_le_mul_left s hst.le]

private theorem find_orderSize {n : ℕ} (hn : orderSize 8 ≤ n) :
    ∃ s, 8 ≤ s ∧ orderSize s ≤ n ∧ n < orderSize (s + 1) := by
  have he : ∃ s, n < orderSize (s + 1) := by
    refine ⟨n, n.lt_two_pow_self.trans_le ?_⟩
    unfold orderSize
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by nlinarith)
  let s := Nat.find he
  have hs : n < orderSize (s + 1) := Nat.find_spec he
  have hs₈ : 8 ≤ s := by
    by_contra! h
    exact hs.not_ge ((orderSize_mono.monotone (by omega : s + 1 ≤ 8)).trans hn)
  refine ⟨s, hs₈, ?_, hs⟩
  by_contra! h
  have h' := Nat.find_min he (m := s - 1) (by omega : s - 1 < s)
  exact h' (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using h)

private theorem sqrt_log_bound {n s : ℕ} (hn : 0 < n) (hs : n < orderSize (s + 1)) :
    Real.sqrt (Real.log n) ≤ 2 * ((s : ℝ) + 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : Real.log n ≤ Real.log (((orderSize (s + 1) : ℕ) : ℝ)) :=
    Real.log_le_log hnR (by exact_mod_cast hs.le)
  have hlog : Real.log 2 ≤ 1 := by
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hb
    exact hb
  unfold orderSize at hx
  push_cast at hx
  rw [Real.log_pow, Real.log_pow] at hx
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · have hmul := mul_le_mul_of_nonneg_left hlog
      (show (0 : ℝ) ≤ (s + 1 : ℝ) from by positivity)
    have hmul' := mul_le_mul_of_nonneg_left hmul
      (show (0 : ℝ) ≤ 2 * (s + 1 : ℝ) from by positivity)
    push_cast at hx
    nlinarith

private theorem large_real_bound {c : ℝ} (hc : c ≤ 1 / 8) {s n : ℕ}
    (hs : 8 ≤ s) (hn : 0 < n) (hupper : n < orderSize (s + 1)) :
    (2 : ℝ) ^ (c * Real.sqrt (Real.log n)) ≤ (2 : ℝ) ^ s / 12 := by
  have s8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hsqrt := sqrt_log_bound hn hupper
  have hce := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (Real.log n))
  have he : c * Real.sqrt (Real.log n) ≤ (s : ℝ) / 2 := by linarith
  have hpow : (12 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) / 2) := by
    calc
      12 ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num) he).trans
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr
  calc
    _ ≤ (2 : ℝ) ^ ((s : ℝ) / 2) * (2 : ℝ) ^ ((s : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 : ℝ) ^ s := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves, Real.rpow_natCast]

private theorem padded_bound {n s : ℕ} (hs : 0 < s) (hn : orderSize s ≤ n) :
    ∃ π : Equiv.Perm (Fin n), ∀ I : Finset (Fin n),
      TomonIsIndependent (TomonHasseAdj false (TomonPermutationPoint π)) I →
      (I.card : ℝ) ≤ (n : ℝ) * 12 / (2 : ℝ) ^ s := by
  let m := (2 : ℕ) ^ s
  let N := orderSize s
  let q := n / N + 1
  have hN : 0 < N := by dsimp [N, orderSize]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hpad : n ≤ q * N := by
    have hlt := (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self (n / N))
    exact hlt.le
  obtain ⟨π, hπ⟩ := exists_small_independent s hs
  obtain ⟨πq, hπq⟩ := repeat_bound (q := q) π (fun I hI => (hπ I hI).le)
  obtain ⟨πn, hπn⟩ := restrict_bound hpad πq hπq
  refine ⟨πn, fun I hI => ?_⟩
  have hcard : (I.card : ℝ) ≤ ((q * (6 * (N / m)) : ℕ) : ℝ) := by
    exact_mod_cast hπn I hI
  have hqm : q * N ≤ n + n := by
    change (n / N + 1) * N ≤ n + n
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self n N) hn
  have hdiv : (N / m) * m = N := Nat.div_mul_cancel (dvd_pow_self _ (by omega))
  have hqR : (q : ℝ) * N ≤ (n : ℝ) + n := by exact_mod_cast hqm
  have hsR : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  apply (le_div_iff₀ hsR).mpr
  have hmR : (m : ℝ) = (2 : ℝ) ^ s := by simp [m]
  have hh := mul_le_mul_of_nonneg_right hcard hsR.le
  push_cast at hh
  rw [← hmR] at hh
  have hdivR : ((N / m : ℕ) : ℝ) * m = N := by exact_mod_cast hdiv
  rw [← hmR]
  calc
    _ ≤ (q : ℝ) * (6 * ((N / m : ℕ) : ℝ)) * m := hh
    _ = 6 * ((q : ℝ) * N) := by rw [← hdivR]; ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hqR (by norm_num : (0 : ℝ) ≤ 6)
      linarith

private theorem coloring_bound {n : ℕ} (hn : 0 < n) {adj : Fin n → Fin n → Prop}
    {B : ℝ} (hB : 0 < B) (bound : ∀ I : Finset (Fin n),
      TomonIsIndependent adj I → (I.card : ℝ) ≤ (n : ℝ) / B)
    {q : ℕ} (c : Fin n → Fin q) (hc : TomonIsColoring adj c) :
    B ≤ q := by
  classical
  let C (i : Fin q) := (Finset.univ : Finset (Fin n)).filter (fun v => c v = i)
  have hcard : n = ∑ i, (C i).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := Finset.univ) (f := c) (fun _ _ => Finset.mem_univ _)
  have hi (i : Fin q) : (C i).card ≤ (n : ℝ) / B := by
    apply bound
    intro x hx y hy he
    exact hc x y he ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hsum : (n : ℝ) ≤ q * ((n : ℝ) / B) := calc
    _ = ∑ i, ((C i).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _i : Fin q, ((n : ℝ) / B) := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp
  have hmul := (le_div_iff₀ hB).mp (show (n : ℝ) ≤ ((q : ℝ) * n) / B by
    simpa [mul_div_assoc] using hsum)
  rw [mul_comm (q : ℝ) (n : ℝ)] at hmul
  exact le_of_mul_le_mul_left hmul (by exact_mod_cast hn)


private theorem identity_card {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin n))
    (h : TomonIsIndependent (TomonHasseAdj false (TomonPermutationPoint (Equiv.refl _))) I) :
    I.card ≤ n - 1 := by
  by_contra! hlt
  have hI : I = Finset.univ := Finset.eq_univ_of_card I (by
    have hb : I.card ≤ n := by simpa using Finset.card_le_univ I
    simpa using (show I.card = n by omega))
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have edge : TomonPermutationCover (fun i : Fin n => i.val) a b := by
    refine ⟨by show (0 : ℕ) < 1; decide, by show (0 : ℕ) < 1; decide, ?_⟩
    intro x hx hy
    change 0 < x.val at hx
    change x.val < 1 at hy
    omega
  exact h a (hI ▸ Finset.mem_univ _) b (hI ▸ Finset.mem_univ _)
    (Or.inl ((permutationCover_iff _ a b).mpr edge))

private theorem small_real_bound {K : ℕ} (hK : 2 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧
      ∀ n : ℕ, 2 ≤ n → n ≤ K →
        (2 : ℝ) ^ (c * Real.sqrt (Real.log n)) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
  have hK₂ : (2 : ℝ) ≤ K := by exact_mod_cast hK
  let L := Real.sqrt (Real.log K)
  let R : ℝ := (K : ℝ) / ((K : ℝ) - 1)
  have hR : 1 < R := (lt_div_iff₀ (by linarith : (0 : ℝ) < (K : ℝ) - 1)).mpr (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : 0 < Real.log 2 * (L + 1) := mul_pos hlog2 (by dsimp [L]; positivity)
  let c := min (1 / 8 : ℝ) (Real.log R / (Real.log 2 * (L + 1)))
  have hc : 0 < c := lt_min (by norm_num) (div_pos (Real.log_pos hR) hdiv)
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  intro n hn hnK
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnK_R : (n : ℝ) ≤ K := by exact_mod_cast hnK
  have hL : Real.sqrt (Real.log n) ≤ L :=
    Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hnK_R)
  have hcap : c * (Real.log 2 * (L + 1)) ≤ Real.log R :=
    (le_div_iff₀ hdiv).mp (min_le_right _ _)
  have hmul := mul_le_mul_of_nonneg_left hL (mul_nonneg hlog2.le hc.le)
  have hinc : 0 ≤ Real.log 2 * c := mul_nonneg hlog2.le hc.le
  calc
    _ = Real.exp (Real.log 2 * (c * Real.sqrt (Real.log n))) :=
      Real.rpow_def_of_pos (by norm_num) _
    _ ≤ Real.exp (Real.log R) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = R := Real.exp_log (by linarith)
    _ ≤ _ := by
      change (K : ℝ) / ((K : ℝ) - 1) ≤ (n : ℝ) / ((n : ℝ) - 1)
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith

theorem extremal : TomonPermutationExtremalBounds := by
  obtain ⟨c, hc, hc', hsmall⟩ := small_real_bound (K := orderSize 8) (by decide)
  refine ⟨c, hc, ?_⟩
  intro n hn
  let B := (2 : ℝ) ^ (c * Real.sqrt (Real.log n))
  have hB : 0 < B := by dsimp [B]; positivity
  suffices h : ∃ π : Equiv.Perm (Fin n), ∀ I : Finset (Fin n),
      TomonIsIndependent (TomonHasseAdj false (TomonPermutationPoint π)) I →
      (I.card : ℝ) ≤ (n : ℝ) / B by
    obtain ⟨π, hπ⟩ := h
    exact ⟨π, hπ, fun _ c' hc'' => coloring_bound hn hB hπ c' hc''⟩
  by_cases hlarge : orderSize 8 ≤ n
  · obtain ⟨s, hs, hsN, hNs⟩ := find_orderSize hlarge
    obtain ⟨π, hπ⟩ := padded_bound (by omega : 0 < s) hsN
    have hBR : B ≤ (2 : ℝ) ^ s / 12 := large_real_bound hc' hs hn hNs
    refine ⟨π, fun I hI => (hπ I hI).trans ?_⟩
    calc
      (n : ℝ) * 12 / (2 : ℝ) ^ s = (n : ℝ) / ((2 : ℝ) ^ s / 12) := by ring
      _ ≤ (n : ℝ) / B := div_le_div_of_nonneg_left (by positivity) hB hBR
  · refine ⟨Equiv.refl _, ?_⟩
    intro I hI
    by_cases hone : n = 1
    · have hcard : I.card ≤ n := by simpa using Finset.card_le_univ I
      have hb : B = 1 := by simp [B, hone]
      rw [hb, div_one]
      exact_mod_cast hcard
    · have hn₂ : 2 ≤ n := by omega
      have hn₂R : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      have hBR := hsmall n hn₂ (by omega)
      calc
        (I.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast identity_card hn₂ I hI
        _ = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        _ ≤ (n : ℝ) / B := by
          apply (le_div_iff₀ hB).mpr
          rw [mul_comm]
          exact (le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)).mp hBR

end TomonProof
