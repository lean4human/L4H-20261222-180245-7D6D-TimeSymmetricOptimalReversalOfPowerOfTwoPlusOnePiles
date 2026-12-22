import Mathlib

/-- A position of the card puzzle with `n` piles: pile `i` holds a multiset of cards, and each
card is named by the pile where it starts. -/
abbrev PilePosition (n : ℕ) := Fin n → Multiset (Fin n)

/-- The starting position: pile `i` holds two copies of card `i`. -/
def pileStart (n : ℕ) : PilePosition n := fun i => {i, i}

/-- The target position with the order of the piles reversed: pile `i` holds two copies of
card `Fin.rev i`, the card that starts in the mirror pile. -/
def pileGoal (n : ℕ) : PilePosition n := fun i => {Fin.rev i, Fin.rev i}

/-- One move transposes a card `x` of pile `i` with a different card `y` of the adjacent
pile `j`, the pile just right of `i`. -/
def pileMove (n : ℕ) (p q : PilePosition n) : Prop :=
  ∃ i j : Fin n, j.val = i.val + 1 ∧ ∃ x ∈ p i, ∃ y ∈ p j, x ≠ y ∧
    q = Function.update (Function.update p i (y ::ₘ (p i).erase x)) j (x ::ₘ (p j).erase y)

/-- `pileRun n k p`: the positions `p 0, p 1, ..., p k` start at the starting position, finish
at the reversed position, and consecutive positions differ by one move. -/
def pileRun (n k : ℕ) (p : ℕ → PilePosition n) : Prop :=
  p 0 = pileStart n ∧ p k = pileGoal n ∧ ∀ t < k, pileMove n (p t) (p (t + 1))

/-- `pileSolvable n k`: some sequence of exactly `k` moves reverses the order of the piles. -/
def pileSolvable (n k : ℕ) : Prop :=
  ∃ p : ℕ → PilePosition n, pileRun n k p

/-- Winkler's bound, the least integer at least `n * (2 * n - 1) / 3`. -/
def winklerBound (n : ℕ) : ℕ :=
  (n * (2 * n - 1) + 2) / 3

/-- Renaming every card `v` of a position to its mirror card `Fin.rev v`. -/
def pileRename {n : ℕ} (p : PilePosition n) : PilePosition n :=
  fun i => (p i).map Fin.rev

/-- For `n = 2 ^ m + 1` with `m ≥ 1` some solution with `winklerBound n` moves is invariant
under reversing time and renaming every card to its mirror card. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∃ p : ℕ → PilePosition (2 ^ m + 1),
      pileRun (2 ^ m + 1) (winklerBound (2 ^ m + 1)) p ∧
      ∀ t ≤ winklerBound (2 ^ m + 1),
        p (winklerBound (2 ^ m + 1) - t) = pileRename (p t)
