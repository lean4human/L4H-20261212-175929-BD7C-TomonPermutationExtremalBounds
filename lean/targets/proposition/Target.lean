import Mathlib

abbrev TomonPoint := ℝ × ℝ

def TomonComparable (flipped : Bool) (a b : TomonPoint) : Prop :=
  a.1 ≤ b.1 ∧ if flipped then b.2 ≤ a.2 else a.2 ≤ b.2

def TomonIsCover {n : ℕ} (flipped : Bool) (p : Fin n → TomonPoint) (i j : Fin n) : Prop :=
  i ≠ j ∧ TomonComparable flipped (p i) (p j) ∧
    ∀ a, a ≠ i → a ≠ j → ¬ (TomonComparable flipped (p i) (p a) ∧ TomonComparable flipped (p a) (p j))

def TomonHasseAdj {n : ℕ} (flipped : Bool) (p : Fin n → TomonPoint) (i j : Fin n) : Prop :=
  TomonIsCover flipped p i j ∨ TomonIsCover flipped p j i

def TomonPermutationPoint {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : TomonPoint :=
  (i.val, (π i).val)

def TomonIsIndependent {n : ℕ} (adj : Fin n → Fin n → Prop) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬ adj i j

def TomonIsColoring {n q : ℕ} (adj : Fin n → Fin n → Prop) (c : Fin n → Fin q) : Prop :=
  ∀ i j, adj i j → c i ≠ c j

def TomonLargeChromaticSmallIndependent {n : ℕ} (adj : Fin n → Fin n → Prop) (bound : ℝ) : Prop :=
  (∀ s : Finset (Fin n), TomonIsIndependent adj s → (s.card : ℝ) ≤ (n : ℝ) / bound) ∧
    ∀ (q : ℕ) (c : Fin n → Fin q), TomonIsColoring adj c → bound ≤ (q : ℝ)

def TomonPermutationExtremalBounds : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∃ π : Equiv.Perm (Fin n),
    TomonLargeChromaticSmallIndependent (TomonHasseAdj false (TomonPermutationPoint π))
      ((2 : ℝ) ^ (c * Real.sqrt (Real.log n)))

def wishpool_target_prop : Prop := TomonPermutationExtremalBounds
