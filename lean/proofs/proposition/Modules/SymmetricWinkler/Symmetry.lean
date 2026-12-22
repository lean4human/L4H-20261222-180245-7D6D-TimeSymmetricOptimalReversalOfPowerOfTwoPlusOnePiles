import SymmetricWinkler.MoveBase

namespace Winkler

theorem rename_involutive {n : ℕ} (p : PilePosition n) :
    pileRename (pileRename p) = p := by
  funext i
  simp [pileRename, Multiset.map_map, Fin.rev_rev]

theorem rename_start (n : ℕ) : pileRename (pileStart n) = pileGoal n := by
  funext i
  rfl

theorem rename_pair {n : ℕ} (p : PilePosition n) {i a b : Fin n} (h : p i = pile (a,b)) :
    pileRename p i = pile (a.rev,b.rev) := by
  simp [pileRename, h, pile]

theorem move_between_pairs {n : ℕ} {p q : PilePosition n}
    {i j x y z w : Fin n} (adj : j.val = i.val + 1) (different : x ≠ y)
    (left₀ : p i = pile (x,z)) (right₀ : p j = pile (y,w))
    (left₁ : q i = pile (y,z)) (right₁ : q j = pile (x,w))
    (away : ∀ a, a ≠ i → a ≠ j → q a = p a) :
    pileMove n p q := by
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  refine ⟨i,j,adj,x,by simp [left₀,pile],y,by simp [right₀,pile],different,?_⟩
  simp only [left₀, right₀, pile, Multiset.erase_cons_head]
  funext a
  by_cases ha : a = i
  · subst a
    simpa [Function.update_of_ne hij, pile] using left₁
  by_cases hb : a = j
  · subst a
    simpa [pile] using right₁
  rw [Function.update_of_ne hb, Function.update_of_ne ha]
  exact away a ha hb

theorem MoveData.reverse_rename {n : ℕ} {p q : PilePosition n} (m : MoveData p q) :
    pileMove n (pileRename q) (pileRename p) := by
  apply move_between_pairs m.adj
  · exact fun e => m.different ((Fin.rev_involutive.injective e).symm)
  · exact rename_pair q m.left_after
  · exact rename_pair q m.right_after
  · exact rename_pair p m.left_before
  · exact rename_pair p m.right_before
  · intro a ai aj
    simp [pileRename, m.away a ai aj]

theorem half_card_two {n h : ℕ} {p : ℕ → PilePosition n}
    (h0 : p 0 = pileStart n) (step : ∀ t < h, pileMove n (p t) (p (t+1))) :
    ∀ t ≤ h, ∀ i, (p t i).card = 2 := by
  intro t
  induction t with
  | zero =>
    intro _ i
    rw [h0]
    exact pile_card_two i i
  | succ t ih =>
    intro ht
    have hlt := Nat.lt_of_succ_le ht
    have hc := ih (Nat.le_of_lt hlt)
    obtain ⟨m⟩ := moveData (step t hlt) hc
    exact m.card_after hc

theorem symmetric_run_of_half {n h : ℕ} {p : ℕ → PilePosition n}
    (h0 : p 0 = pileStart n) (step : ∀ t < h, pileMove n (p t) (p (t+1)))
    (middle : pileMove n (p h) (pileRename (p h))) :
    ∃ full : ℕ → PilePosition n, pileRun n (2*h+1) full ∧
      ∀ t ≤ 2*h+1, full (2*h+1-t) = pileRename (full t) := by
  let k := 2*h+1
  let full := fun t => if t ≤ h then p t else pileRename (p (k-t))
  have flip (t : ℕ) (ht : t ≤ k) : k - (k - t) = t := by omega
  refine ⟨full, ⟨?_,?_,?_⟩,?_⟩
  · simp [full, h0]
  · have hk : ¬ k ≤ h := by dsimp [k]; omega
    simp [full, k, hk, h0, rename_start]
  · intro t ht
    by_cases h₁ : t < h
    · have ht₁ : t ≤ h := Nat.le_of_lt h₁
      have ht₂ : t+1 ≤ h := by omega
      simpa [full, ht₁, ht₂] using step t h₁
    by_cases h₂ : t = h
    · subst t
      have ht₂ : ¬ h+1 ≤ h := by omega
      have eq : k-(h+1) = h := by dsimp [k]; omega
      simpa [full, ht₂, eq] using middle
    · have ht₁ : ¬ t ≤ h := by omega
      have ht₂ : ¬ t+1 ≤ h := by omega
      have hidx : k-(t+1) < h := by dsimp [k] at *; omega
      have heq : k-(t+1)+1 = k-t := by omega
      obtain ⟨m⟩ := moveData (step (k-(t+1)) hidx)
        (half_card_two h0 step _ (Nat.le_of_lt hidx))
      have hr := m.reverse_rename
      rw [heq] at hr
      simpa [full, ht₁, ht₂] using hr
  · intro t ht
    change full (k-t) = pileRename (full t)
    by_cases h₁ : t ≤ h
    · have h₂ : ¬ k-t ≤ h := by dsimp [k]; omega
      simp only [full, ite_eq_left h₁, ite_eq_right h₂, flip t ht]
    · have h₂ : k-t ≤ h := by dsimp [k]; omega
      simp only [full, ite_eq_right h₁, ite_eq_left h₂, rename_involutive]

end Winkler
