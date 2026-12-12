import Probability

open scoped BigOperators

namespace TomonProof

private theorem choose_mul_inverse_lt_one {m n d t : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hn : d * m = n) (ht : t = 6 * d) :
    (n.choose t : ℝ) * ((m : ℝ) ^ t)⁻¹ < 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (n : ℝ) = (d : ℝ) * m := by exact_mod_cast hn.symm
  have hchoose := Nat.choose_le_pow_div (α := ℝ) t n
  have hfact : (t.factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp 2 < (2 : ℝ) ^ 6 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_lt_mul_of_pos_left Real.exp_one_lt_three (Real.exp_pos 1)]
  have hexpt : Real.exp ((d : ℝ) * 2) < (2 : ℝ) ^ t := by
    rw [Real.exp_nat_mul, ht, pow_mul]
    exact pow_lt_pow_left₀ hexp (Real.exp_pos _).le hd.ne'
  have hdexp := Real.pow_div_factorial_le_exp (x := (d : ℝ) * 2) (by positivity) t
  calc
    _ ≤ ((n : ℝ) ^ t / t.factorial) * ((m : ℝ) ^ t)⁻¹ :=
      mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = (((d : ℝ) * 2) ^ t / t.factorial) / (2 : ℝ) ^ t := by
      rw [hnR, mul_pow, mul_pow]
      field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr (hdexp.trans_lt hexpt)

private theorem exists_avoiding {Ω J : Type} [Fintype Ω] [Nonempty Ω]
    (u : Finset J) (P : J → Ω → Prop) {b : ℝ}
    (bound : ∀ j ∈ u, TomonUniformProbability (P j) ≤ b)
    (h : (u.card : ℝ) * b < 1) :
    ∃ ω : Ω, ∀ j ∈ u, ¬ P j ω := by
  classical
  by_contra! hn
  let A (j : J) := Finset.univ.filter (P j)
  have hall : u.biUnion A = (Finset.univ : Finset Ω) := by
    ext ω
    simpa [A] using hn ω
  have hcard : Fintype.card Ω ≤ ∑ j ∈ u, (A j).card := by
    simpa only [hall, Finset.card_univ] using Finset.card_biUnion_le (s := u) (t := A)
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 : (1 : ℝ) ≤ ∑ j ∈ u, TomonUniformProbability (P j) := by
    simp only [TomonUniformProbability, ← Finset.sum_div]
    rw [le_div_iff₀ hΩ, one_mul]
    exact_mod_cast hcard
  have h2 : (∑ j ∈ u, TomonUniformProbability (P j)) ≤ (u.card : ℝ) * b := by
    simpa using Finset.sum_le_sum bound
  exact (not_lt_of_ge (h1.trans h2)) h

private theorem independent_mono {n : ℕ} {adj : Fin n → Fin n → Prop}
    {I J : Finset (Fin n)} (h : I ⊆ J) (hJ : TomonIsIndependent adj J) :
    TomonIsIndependent adj I :=
  fun x hx y hy => hJ x (h hx) y (h hy)

private theorem prob_at_threshold (s : ℕ) (hs : 0 < s)
    (I : Finset (Fin (((2 : ℕ) ^ s) ^ (2 * s)))) :
    I.card = 6 * (((2 : ℕ) ^ s) ^ (2 * s) / (2 : ℕ) ^ s) →
      TomonUniformProbability (fun seed : TomonSample (2 ^ s) (2 * s) =>
        TomonIsIndependent (TomonPermutationAdjacent (TomonSlicePermutation _ _ seed (2 * s))) I) ≤
      ((((2 : ℕ) ^ s : ℕ) : ℝ) ^ I.card)⁻¹ := by
  intro ht
  have h := multiSlice (2 * s) (by omega) (by exact ⟨s, by omega⟩)
  have hhalf : 2 * s / 2 = s := by omega
  dsimp only at h
  rw [hhalf] at h
  apply (h I).trans
  let m := (2 : ℕ) ^ s
  let n := m ^ (2 * s)
  let d := n / m
  have hdm : d * m = n := Nat.div_mul_cancel (dvd_pow_self m (by omega))
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hratio : ((I.card * m : ℕ) : ℝ) / n + 1 = 7 := by
    have he : I.card * m = 6 * n := by
      change I.card = 6 * d at ht
      rw [ht, Nat.mul_assoc, hdm]
    rw [he]
    push_cast
    field_simp
    norm_num
  change (2 : ℝ) ^ (-((I.card * (2 * s) : ℕ) : ℝ)) *
      (((I.card * m : ℕ) : ℝ) / n + 1) ^ (2 * s * d) ≤ ((m : ℝ) ^ I.card)⁻¹
  rw [hratio, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hexp : I.card * (2 * s) = s * I.card + 3 * (2 * s * d) := by
    change I.card = 6 * d at ht
    rw [ht]
    ring
  have h7 : (7 : ℝ) ^ (2 * s * d) ≤ (2 : ℝ) ^ (3 * (2 * s * d)) := by
    rw [pow_mul (2 : ℝ) 3 (2 * s * d)]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) ≤ 2 ^ 3) _
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
  dsimp [m]
  push_cast
  rw [hexp, pow_add, pow_mul (2 : ℝ) s I.card]
  field_simp

private noncomputable def asPermutation {m k : ℕ} (hm : 0 < m) (seed : TomonSample m k) :
    Equiv.Perm (Fin (m ^ k)) := by
  classical
  have hg := rankGood seed hm k le_rfl
  refine Equiv.ofBijective (fun x => ⟨_, hg.1 x⟩) (Function.Injective.bijective_of_finite ?_)
  intro x y he
  apply hg.2 x y _ (congrArg Fin.val he)
  exact (Nat.div_eq_of_lt x.isLt).trans (Nat.div_eq_of_lt y.isLt).symm

theorem permutationCover_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    TomonIsCover false (TomonPermutationPoint π) x y ↔
      TomonPermutationCover (fun i => (π i).val) x y := by
  have comp {a b : Fin n} (hne : a ≠ b) :
      TomonComparable false (TomonPermutationPoint π a) (TomonPermutationPoint π b) ↔
        a < b ∧ (π a).val < (π b).val := by
    simp only [TomonComparable, TomonPermutationPoint, Bool.false_eq_true, ite_false,
      Nat.cast_le]
    exact and_congr (⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩)
      (⟨fun h => lt_of_le_of_ne h (fun he => hne (π.injective (Fin.ext he))), le_of_lt⟩)
  constructor
  · rintro ⟨hne, hcmp, hgap⟩
    obtain ⟨hlt, hr⟩ := (comp hne).mp hcmp
    refine ⟨hlt, hr, ?_⟩
    rintro a hxa hay ⟨h1, h2⟩
    exact hgap a hxa.ne.symm hay.ne ⟨(comp hxa.ne).mpr ⟨hxa, h1⟩,
      (comp hay.ne).mpr ⟨hay, h2⟩⟩
  · rintro ⟨hlt, hr, hgap⟩
    refine ⟨hlt.ne, (comp hlt.ne).mpr ⟨hlt, hr⟩, ?_⟩
    rintro a hax hay ⟨h1, h2⟩
    obtain ⟨hxa, hr₁⟩ := (comp hax.symm).mp h1
    obtain ⟨hay', hr₂⟩ := (comp hay).mp h2
    exact hgap a hxa hay' ⟨hr₁, hr₂⟩

theorem exists_small_independent (s : ℕ) (hs : 0 < s) :
    let m := (2 : ℕ) ^ s
    let n := m ^ (2 * s)
    ∃ π : Equiv.Perm (Fin n), ∀ I : Finset (Fin n),
      TomonIsIndependent (TomonHasseAdj false (TomonPermutationPoint π)) I →
      I.card < 6 * (n / m) := by
  classical
  dsimp only
  let m := (2 : ℕ) ^ s
  let n := m ^ (2 * s)
  let d := n / m
  let t := 6 * d
  let Ω := TomonSample m (2 * s)
  let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard t
  let P (I : Finset (Fin n)) (seed : Ω) :=
    TomonIsIndependent (TomonPermutationAdjacent (TomonSlicePermutation m (2 * s) seed (2 * s))) I
  let b : ℝ := ((m : ℝ) ^ t)⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  have hdm : d * m = n := Nat.div_mul_cancel (dvd_pow_self _ (by omega))
  have hd : 0 < d := by
    have hn : n ≠ 0 := by dsimp [n]; positivity
    by_contra! hz
    have he : d = 0 := Nat.eq_zero_of_le_zero hz
    exact hn (by simpa [he] using hdm.symm)
  have hsmall : (A.card : ℝ) * b < 1 := by
    simpa [A, b] using choose_mul_inverse_lt_one hm hd hdm (rfl : t = 6 * d)
  obtain ⟨seed, hseed⟩ := exists_avoiding A P (b := b) (fun I hI => by
    have hcard := (Finset.mem_powersetCard.mp hI).2
    simpa only [P, b, m, Nat.cast_pow, Nat.cast_ofNat, ← hcard] using prob_at_threshold s hs I hcard) hsmall
  refine ⟨asPermutation hm seed, ?_⟩
  intro I hI
  by_contra! hlarge
  obtain ⟨J, hJI, hJt⟩ := Finset.exists_subset_card_eq (n := t) hlarge
  have hmemb : J ∈ A := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJt⟩
  apply hseed J hmemb
  apply independent_mono hJI
  intro x hx y hy hxy
  exact hI x hx y hy ((or_congr (permutationCover_iff _ x y) (permutationCover_iff _ y x)).mpr hxy)

end TomonProof
