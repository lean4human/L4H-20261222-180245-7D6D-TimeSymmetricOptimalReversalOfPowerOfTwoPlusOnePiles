import SymmetricWinkler.Symmetry

namespace Winkler

abbrev RawBoard := ℕ → ℕ × ℕ

def rawStart (n : ℕ) : RawBoard := fun j => (n+1-j,n+1-j)

def rawRename (n : ℕ) (p : RawBoard) : RawBoard := fun i =>
  (n+1-(p i).2, n+1-(p i).1)

def validCards (n : ℕ) (p : RawBoard) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → 1 ≤ (p i).1 ∧ (p i).1 ≤ n ∧ 1 ≤ (p i).2 ∧ (p i).2 ≤ n

theorem rawStart_valid (n : ℕ) : validCards n (rawStart n) := by
  intro i hi hni
  simp [rawStart]
  omega

structure RawSwap (n : ℕ) (p q : RawBoard) where
  i : ℕ
  inBounds : 1 ≤ i ∧ i < n
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  different : x ≠ y
  left_before : p i = (z,x)
  right_before : p (i+1) = (y,w)
  left_after : q i = (y,z)
  right_after : q (i+1) = (w,x)
  away : ∀ j, 1 ≤ j → j ≤ n → j ≠ i → j ≠ i+1 → q j = p j

theorem RawSwap.valid {n : ℕ} {p q : RawBoard} (m : RawSwap n p q)
    (h : validCards n p) : validCards n q := by
  intro j hj hnj
  have hleft := h m.i m.inBounds.1 (Nat.le_of_lt m.inBounds.2)
  have hright := h (m.i+1) (by omega) (Nat.succ_le_of_lt m.inBounds.2)
  rw [m.left_before] at hleft
  rw [m.right_before] at hright
  by_cases hij : j = m.i
  · subst j
    rw [m.left_after]
    exact ⟨hright.1, hright.2.1, hleft.1, hleft.2.1⟩
  by_cases hij' : j = m.i+1
  · subst j
    rw [m.right_after]
    exact ⟨hright.2.2.1, hright.2.2.2, hleft.2.2.1, hleft.2.2.2⟩
  rw [m.away j hj hnj hij hij']
  exact h j hj hnj

def decode (n : ℕ) (hn : 0 < n) (v : ℕ) : Fin n :=
  ⟨min (n-v) (n-1), by have := Nat.min_le_right (n-v) (n-1); omega⟩

theorem decode_val {n v : ℕ} (hn : 0 < n) (hv : 1 ≤ v) :
    (decode n hn v).val = n-v := by
  change min (n-v) (n-1) = n-v
  exact min_eq_left (by omega)

theorem decode_mirror {n v : ℕ} (hn : 0 < n) (hv : 1 ≤ v) (hvn : v ≤ n) :
    decode n hn (n+1-v) = (decode n hn v).rev := by
  apply Fin.ext
  rw [decode_val hn (by omega), Fin.val_rev, decode_val hn hv]
  omega

def physical {n : ℕ} (hn : 0 < n) (p : RawBoard) : PilePosition n := fun i =>
  pile (decode n hn (p (i.val+1)).1, decode n hn (p (i.val+1)).2)

theorem physical_start {n : ℕ} (hn : 0 < n) : physical hn (rawStart n) = pileStart n := by
  funext i
  have h : decode n hn (n+1-(i.val+1)) = i := by
    apply Fin.ext
    rw [decode_val hn (by have := i.isLt; omega)]
    have := i.isLt
    omega
  change pile (decode n hn (n+1-(i.val+1)),decode n hn (n+1-(i.val+1))) = _
  rw [h]
  rfl

theorem physical_rename {n : ℕ} {p : RawBoard} (hn : 0 < n) (h : validCards n p) :
    physical hn (rawRename n p) = pileRename (physical hn p) := by
  funext i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h (i.val+1) (by omega) i.isLt
  rw [rename_pair (physical hn p) rfl]
  simp only [physical, rawRename, decode_mirror hn h₁ h₂, decode_mirror hn h₃ h₄]
  exact Multiset.cons_swap _ _ _

theorem RawSwap.sound {n : ℕ} {p q : RawBoard} (m : RawSwap n p q)
    (hn : 0 < n) (h : validCards n p) : pileMove n (physical hn p) (physical hn q) := by
  let i : Fin n := ⟨m.i-1, by have := m.inBounds; omega⟩
  let j : Fin n := ⟨m.i, m.inBounds.2⟩
  have hi : i.val+1 = m.i := by have := m.inBounds; dsimp [i]; omega
  have hj : j.val+1 = m.i+1 := rfl
  have adj : j.val = i.val+1 := hi.symm
  have hleft := h m.i m.inBounds.1 (Nat.le_of_lt m.inBounds.2)
  have hright := h (m.i+1) (by omega) (Nat.succ_le_of_lt m.inBounds.2)
  rw [m.left_before] at hleft
  rw [m.right_before] at hright
  obtain ⟨_,_,hx₁,hx₂⟩ := hleft
  obtain ⟨hy₁,hy₂,_,_⟩ := hright
  refine move_between_pairs adj (x := decode n hn m.x) (y := decode n hn m.y)
    (z := decode n hn m.z) (w := decode n hn m.w) ?_ ?_ ?_ ?_ ?_ ?_
  · intro e
    have hv := congrArg Fin.val e
    rw [decode_val hn hx₁, decode_val hn hy₁] at hv
    exact m.different (by omega)
  · simp only [physical, hi, m.left_before]
    exact Multiset.cons_swap _ _ _
  · simp [physical, hj, m.right_before]
  · simp [physical, hi, m.left_after]
  · simp only [physical, hj, m.right_after]
    exact Multiset.cons_swap _ _ _
  · intro a ai aj
    have e₁ : a.val+1 ≠ m.i := fun e => ai (Fin.ext (by omega))
    have e₂ : a.val+1 ≠ m.i+1 := fun e => aj (Fin.ext (by dsimp [j]; omega))
    simp [physical, m.away _ (by omega) a.isLt e₁ e₂]

/-- A finite path with a specified number of steps. -/
inductive Travel {α : Type*} (r : α → α → Prop) : ℕ → α → α → Prop
  | refl (p : α) : Travel r 0 p p
  | step {k : ℕ} {p q f : α} : r p q → Travel r k q f → Travel r (k+1) p f

theorem Travel.trans {α : Type*} {r : α → α → Prop} {k l : ℕ} {p q f : α}
    (a : Travel r k p q) (b : Travel r l q f) : Travel r (k+l) p f := by
  induction a with
  | refl => simpa using b
  | step h a ih =>
    simpa [Nat.succ_add] using Travel.step h (ih b)

theorem Travel.witness {α : Type*} {r : α → α → Prop} {k : ℕ} {p q : α}
    (h : Travel r k p q) :
    ∃ f : ℕ → α, f 0 = p ∧ f k = q ∧ ∀ t < k, r (f t) (f (t+1)) := by
  induction h with
  | refl p => exact ⟨fun _ => p,rfl,rfl,by simp⟩
  | @step k p q f h _ ih =>
    obtain ⟨g,h₀,hₖ,hstep⟩ := ih
    refine ⟨fun t => Nat.casesOn t p g,rfl,hₖ,?_⟩
    intro t ht
    cases t with
    | zero => simpa [h₀] using h
    | succ t => exact hstep t (Nat.lt_of_succ_lt_succ ht)

abbrev RawTravel (n : ℕ) := Travel (fun p q => Nonempty (RawSwap n p q))

theorem RawTravel.valid {n k : ℕ} {p q : RawBoard} (h : RawTravel n k p q)
    (hp : validCards n p) : validCards n q := by
  induction h with
  | refl => exact hp
  | step h _ ih => exact ih (h.some.valid hp)

theorem RawTravel.sound {n k : ℕ} {p q : RawBoard} (h : RawTravel n k p q)
    (hn : 0 < n) (hp : validCards n p) :
    Travel (pileMove n) k (physical hn p) (physical hn q) := by
  induction h with
  | refl => exact Travel.refl _
  | step h _ ih => exact Travel.step (h.some.sound hn hp) (ih (h.some.valid hp))

theorem symmetric_run_of_raw {n h : ℕ} {p : RawBoard} (hn : 0 < n)
    (travel : RawTravel n h (rawStart n) p) (middle : RawSwap n p (rawRename n p)) :
    ∃ full : ℕ → PilePosition n, pileRun n (2*h+1) full ∧
      ∀ t ≤ 2*h+1, full (2*h+1-t) = pileRename (full t) := by
  have hv := travel.valid (rawStart_valid n)
  obtain ⟨f,h₀,h₁,hs⟩ := (travel.sound hn (rawStart_valid n)).witness
  have hm := middle.sound hn hv
  rw [physical_rename hn hv, ← h₁] at hm
  exact symmetric_run_of_half (h₀.trans (physical_start hn)) hs hm

end Winkler
