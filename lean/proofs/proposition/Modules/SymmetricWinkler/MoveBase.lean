import Target

namespace Winkler

/-- A labeled pair viewed as the frozen multiset representation. -/
def pile {n : ℕ} (cards : Fin n × Fin n) : Multiset (Fin n) :=
  cards.1 ::ₘ cards.2 ::ₘ 0

/-- The two-card move decomposition is shared with the companion proof of
the finite Winkler values, Lean4Human topic 7D6E. -/

theorem pile_card_two {n : ℕ} (x y : Fin n) : (pile (x,y)).card = 2 := by
  simp [pile]

theorem companion_exists {n : ℕ} {s : Multiset (Fin n)} {x : Fin n}
    (hcard : s.card = 2) (hx : x ∈ s) : ∃ z, s = pile (x,z) ∧ s.erase x = z ::ₘ 0 := by
  have hc : (s.erase x).card = 1 := by
    simp [Multiset.card_erase_of_mem hx, hcard]
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hc
  have hz' : s.erase x = z ::ₘ 0 := hz
  exact ⟨z, by rw [pile, ← hz', Multiset.cons_erase hx], hz'⟩

/-- Local description of a move with its two stationary cards. -/
structure MoveData {n : ℕ} (p q : PilePosition n) where
  i : Fin n
  j : Fin n
  adj : j.val = i.val + 1
  x : Fin n
  y : Fin n
  z : Fin n
  w : Fin n
  different : x ≠ y
  left_before : p i = pile (x,z)
  right_before : p j = pile (y,w)
  left_after : q i = pile (y,z)
  right_after : q j = pile (x,w)
  away : ∀ a, a ≠ i → a ≠ j → q a = p a

theorem moveData {n : ℕ} {p q : PilePosition n} (moves : pileMove n p q)
    (card : ∀ a, (p a).card = 2) : Nonempty (MoveData p q) := by
  rcases moves with ⟨i,j,hij,x,hx,y,hy,hxy,rfl⟩
  obtain ⟨z,hz,ez⟩ := companion_exists (card i) hx
  obtain ⟨w,hw,ew⟩ := companion_exists (card j) hy
  have ij : i ≠ j := fun eq => by have := congrArg Fin.val eq; omega
  refine ⟨⟨i,j,hij,x,y,z,w,hxy,hz,hw,?_,?_,?_⟩⟩
  · simp [Function.update_of_ne ij, ez, pile]
  · simp [ew, pile]
  · intro a ai aj
    rw [Function.update_of_ne aj, Function.update_of_ne ai]

theorem MoveData.card_after {n : ℕ} {p q : PilePosition n} (m : MoveData p q)
    (card : ∀ a, (p a).card = 2) (a : Fin n) : (q a).card = 2 := by
  by_cases ai : a = m.i
  · subst a
    rw [m.left_after, pile_card_two]
  by_cases aj : a = m.j
  · subst a
    rw [m.right_after, pile_card_two]
  rw [m.away a ai aj]
  exact card a

end Winkler
