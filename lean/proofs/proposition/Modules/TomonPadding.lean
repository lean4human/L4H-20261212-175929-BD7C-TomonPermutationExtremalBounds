import TomonExistence

open scoped BigOperators

namespace TomonProof

private def rankOn {n N : ℕ} (h : n ≤ N) (π : Equiv.Perm (Fin N)) : Fin n → Fin N :=
  fun x => π (Fin.castLE h x)

private theorem rankOn_injective {n N : ℕ} (h : n ≤ N) (π : Equiv.Perm (Fin N)) :
    Function.Injective (rankOn h π) :=
  fun _ _ he => Fin.ext (congrArg (Fin.val : Fin N → ℕ) (π.injective he))

private noncomputable def restrictPermutation {n N : ℕ} (h : n ≤ N)
    (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin n) := by
  classical
  let f := rankOn h π
  let S := Finset.univ.image f
  have hc : S.card = n := by
    rw [Finset.card_image_of_injective _ (rankOn_injective h π), Finset.card_univ, Fintype.card_fin]
  exact (Equiv.ofBijective (fun i => (⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : S))
    ⟨fun _ _ he => rankOn_injective h π (congrArg Subtype.val he), by
      intro y
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i, Subtype.ext hi⟩⟩).trans (S.orderIsoOfFin hc).symm.toEquiv

private theorem restrictPermutation_order {n N : ℕ} (h : n ≤ N)
    (π : Equiv.Perm (Fin N)) (i j : Fin n) :
    restrictPermutation h π i < restrictPermutation h π j ↔ rankOn h π i < rankOn h π j := by
  unfold restrictPermutation
  simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.lt_iff_lt]
  rfl

private theorem restrict_cover {n N : ℕ} (h : n ≤ N)
    (π : Equiv.Perm (Fin N)) (i j : Fin n)
    (hc : TomonPermutationCover (fun x => (π x).val) (Fin.castLE h i) (Fin.castLE h j)) :
    TomonPermutationCover (fun x => (restrictPermutation h π x).val) i j := by
  refine ⟨hc.1, (restrictPermutation_order h π i j).mpr hc.2.1, ?_⟩
  rintro a hia haj ⟨hr, hs⟩
  exact hc.2.2 (Fin.castLE h a) hia haj
    ⟨(restrictPermutation_order h π i a).mp hr, (restrictPermutation_order h π a j).mp hs⟩

theorem restrict_bound {n N t : ℕ} (h : n ≤ N) (π : Equiv.Perm (Fin N))
    (bound : ∀ I : Finset (Fin N), TomonIsIndependent
      (TomonHasseAdj false (TomonPermutationPoint π)) I → I.card ≤ t) :
    ∃ π' : Equiv.Perm (Fin n), ∀ I : Finset (Fin n), TomonIsIndependent
      (TomonHasseAdj false (TomonPermutationPoint π')) I → I.card ≤ t := by
  classical
  refine ⟨restrictPermutation h π, ?_⟩
  intro I hi
  let e : Fin n ↪ Fin N := ⟨Fin.castLE h, fun _ _ he => Fin.ext (congrArg (Fin.val : Fin N → ℕ) he)⟩
  rw [← Finset.card_map (f := e) (s := I)]
  apply bound
  intro x hx y hy hadj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  have forward (i j : Fin n) :
      TomonIsCover false (TomonPermutationPoint π) (e i) (e j) →
      TomonIsCover false (TomonPermutationPoint (restrictPermutation h π)) i j := by
    intro hc
    exact (permutationCover_iff _ i j).mpr
      (restrict_cover h π i j ((permutationCover_iff _ _ _).mp hc))
  rcases hadj with hab | hba
  · exact hi a ha b hb (Or.inl (forward a b hab))
  · exact hi a ha b hb (Or.inr (forward b a hba))

private def copyAt {q N : ℕ} (b : Fin q) (x : Fin N) : Fin (q * N) :=
  finProdFinEquiv (b, x)

private def repeatPermutation {q N : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (q * N)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin q)) π).trans finProdFinEquiv)

private theorem repeat_apply {q N : ℕ} (π : Equiv.Perm (Fin N)) (b : Fin q) (x : Fin N) :
    repeatPermutation π (copyAt b x) = copyAt b (π x) := by
  simp [repeatPermutation, copyAt]

private theorem copy_lt {q N : ℕ} (b : Fin q) (x y : Fin N) :
    copyAt b x < copyAt b y ↔ x < y := by
  change x.val + N * b.val < y.val + N * b.val ↔ x.val < y.val
  exact Nat.add_lt_add_iff_right

private theorem copy_convex {q N : ℕ} (b : Fin q) {x y : Fin N}
    {z : Fin (q * N)} (hx : copyAt b x < z) (hy : z < copyAt b y) :
    ∃ a : Fin N, copyAt b a = z := by
  let p := (finProdFinEquiv (m := q) (n := N)).symm z
  have hp : finProdFinEquiv p = z := Equiv.apply_symm_apply _ _
  have hpos : 0 < N := Nat.zero_lt_of_lt x.isLt
  have hdiv (r : Fin q × Fin N) : (finProdFinEquiv r : Fin (q * N)).val / N = r.1.val := by
    change (r.2.val + N * r.1.val) / N = r.1.val
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt r.2.isLt, Nat.zero_add]
  have hl := Nat.div_le_div_right (c := N) (show (copyAt b x).val ≤ z.val from hx.le)
  have hr := Nat.div_le_div_right (c := N) (show z.val ≤ (copyAt b y).val from hy.le)
  change (finProdFinEquiv (b, x)).val / N ≤ z.val / N at hl
  change z.val / N ≤ (finProdFinEquiv (b, y)).val / N at hr
  rw [← hp, hdiv, hdiv] at hl hr
  have hb : p.1 = b := Fin.ext (le_antisymm hr hl)
  refine ⟨p.2, ?_⟩
  rw [← hp, ← hb]
  rfl

private theorem repeat_cover {q N : ℕ} (π : Equiv.Perm (Fin N))
    (b : Fin q) {x y : Fin N} (h : TomonPermutationCover (fun x => (π x).val) x y) :
    TomonPermutationCover (fun x => (repeatPermutation (q := q) π x).val)
      (copyAt b x) (copyAt b y) := by
  refine ⟨(copy_lt b x y).mpr h.1, ?_, ?_⟩
  · change repeatPermutation π (copyAt b x) < repeatPermutation π (copyAt b y)
    rw [repeat_apply, repeat_apply, copy_lt]
    exact h.2.1
  · rintro z hx hy ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := copy_convex b hx hy
    refine h.2.2 a ((copy_lt b x a).mp hx) ((copy_lt b a y).mp hy) ?_
    change repeatPermutation π (copyAt b x) < repeatPermutation π (copyAt b a) at h1
    change repeatPermutation π (copyAt b a) < repeatPermutation π (copyAt b y) at h2
    rw [repeat_apply, repeat_apply, copy_lt] at h1 h2
    exact ⟨h1, h2⟩

theorem repeat_bound {q N t : ℕ} (π : Equiv.Perm (Fin N))
    (bound : ∀ I : Finset (Fin N), TomonIsIndependent
      (TomonHasseAdj false (TomonPermutationPoint π)) I → I.card ≤ t) :
    ∃ π' : Equiv.Perm (Fin (q * N)), ∀ I : Finset (Fin (q * N)), TomonIsIndependent
      (TomonHasseAdj false (TomonPermutationPoint π')) I → I.card ≤ q * t := by
  classical
  refine ⟨repeatPermutation π, ?_⟩
  intro I hi
  let e := finProdFinEquiv (m := q) (n := N)
  let S := I.map e.symm.toEmbedding
  have hcard : S.card = I.card := Finset.card_map _
  have hs := Finset.card_eq_sum_card_fiberwise (s := S) (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [← hcard, hs]
  have hb (b : Fin q) : (S.filter (fun z => z.1 = b)).card ≤ t := by
    have hinj : Set.InjOn Prod.snd (S.filter (fun z => z.1 = b) : Set (Fin q × Fin N)) := by
      intro x hx y hy he
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
    rw [← Finset.card_image_of_injOn hinj]
    apply bound
    intro x hx y hy hadj
    have hmem (a : Fin N) (ha : a ∈ (S.filter (fun z => z.1 = b)).image Prod.snd) :
        copyAt b a ∈ I := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hS, hfirst⟩ := Finset.mem_filter.mp hz
      obtain ⟨v, hv, hvz⟩ := Finset.mem_map.mp hS
      change e.symm v = z at hvz
      have hval : e z = v := (congrArg e hvz.symm).trans (e.apply_symm_apply v)
      change e (b, z.2) ∈ I
      rw [← hfirst, Prod.eta, hval]
      exact hv
    apply hi _ (hmem x hx) _ (hmem y hy)
    rcases hadj with hxy | hyx
    · exact Or.inl ((permutationCover_iff _ _ _).mpr
        (repeat_cover π b ((permutationCover_iff _ _ _).mp hxy)))
    · exact Or.inr ((permutationCover_iff _ _ _).mpr
        (repeat_cover π b ((permutationCover_iff _ _ _).mp hyx)))
  calc
    _ ≤ ∑ _b : Fin q, t := Finset.sum_le_sum (fun b _ => hb b)
    _ = q * t := by simp

end TomonProof
