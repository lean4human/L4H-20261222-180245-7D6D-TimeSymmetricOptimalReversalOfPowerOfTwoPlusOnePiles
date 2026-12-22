import SymmetricWinkler.RawBoard

namespace Winkler

/-- A left wave transports the low card from pile b to pile a. -/
def waveResult (p : RawBoard) (a b : ℕ) : RawBoard := fun j =>
  if a = b then p j
  else if j = a then ((p b).1, (p a).1)
  else if j = b then ((p b).2, (p (b-1)).2)
  else if a < j ∧ j < b then ((p j).1, (p (j-1)).2)
  else p j

def wave_one {n : ℕ} {p : RawBoard} {a b : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ n) (hab : a+1 = b)
    (cross : (p b).1 < (p a).2) :
    RawSwap n p (waveResult p a b) := by
  refine ⟨a, ⟨ha,by omega⟩, (p a).2, (p b).1, (p a).1, (p b).2,
    cross.ne.symm, (Prod.eta _).symm, ?_, ?_, ?_, ?_⟩
  · rw [hab]
  · simp [waveResult, show a ≠ b by omega]
  · have ne : b ≠ a := by omega
    have sub : b-1 = a := by omega
    simp [hab, waveResult, ne, sub, show a ≠ b by omega]
  · intro j _ _ hj₁ hj₂
    have ne : j ≠ b := by omega
    have no : ¬ (a < j ∧ j < b) := by omega
    simp [waveResult, hj₁, ne, no, show a ≠ b by omega]

theorem wave_same (p : RawBoard) (a : ℕ) : waveResult p a a = p := by
  funext j
  unfold waveResult
  exact ite_eq_left rfl

theorem wave_compose {p : RawBoard} {a b : ℕ} (hab : a < b) :
    waveResult (waveResult p (b-1) b) a (b-1) = waveResult p a b := by
  have hbound : b-1 ≠ b := by omega
  by_cases ha : a = b-1
  · rw [ha, wave_same]
  have ne : a ≠ b := hab.ne
  funext j
  by_cases h₁ : j = a
  · subst j
    have hno : ¬ (b-1 < a ∧ a < b) := by omega
    simp [waveResult, ha, ne, hbound, hno]
  by_cases h₂ : j = b
  · subst j
    have hne : b ≠ a := by omega
    have hm : b ≠ b-1 := by omega
    have hi : ¬ (a < b ∧ b < b-1) := by omega
    simp [waveResult, ha, ne, hne, hbound, hm, hi]
  by_cases h₃ : j = b-1
  · subst j
    have hj : a < b-1 ∧ b-1 < b := by omega
    have hn₁ : b-1-1 ≠ b-1 := by omega
    have hn₂ : b-1-1 ≠ b := by omega
    have hn₃ : ¬ (b-1 < b-1-1 ∧ b-1-1 < b) := by omega
    simp [waveResult, ha, ne, h₁, h₂, hj, hn₁, hn₂, hn₃]
  by_cases h₄ : a < j ∧ j < b
  · have hj : a < j ∧ j < b-1 := by omega
    have hlt : ¬ b-1 < j := by omega
    have hno' : ¬ (b-1 < j-1 ∧ j-1 < b) := by omega
    have ne₁ : j-1 ≠ b-1 := by omega
    have ne₂ : j-1 ≠ b := by omega
    simp [waveResult, ha, ne, h₁, h₂, h₃, h₄, hbound, hj, hlt, hno', ne₁, ne₂]
  · have hj : ¬ (a < j ∧ j < b-1) := by omega
    have hno : ¬ (b-1 < j ∧ j < b) := by omega
    simp [waveResult, ha, ne, h₁, h₂, h₃, h₄, hbound, hj, hno]

theorem wave_sound {n : ℕ} {p : RawBoard} {a b : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ n) (hab : a ≤ b)
    (cross : ∀ j, a ≤ j → j < b → (p b).1 < (p j).2) :
    RawTravel n (b-a) p (waveResult p a b) := by
  induction b, hab using Nat.le_induction generalizing p with
  | base =>
    simpa only [wave_same, Nat.sub_self] using (Travel.refl p : RawTravel n 0 p p)
  | succ b hab ih =>
    have hba : 1 ≤ b := ha.trans hab
    let q := waveResult p b (b+1)
    let ms : RawSwap n p q := wave_one hba hb rfl (cross b hab (Nat.lt_succ_self _))
    have hq : (q b).1 = (p (b+1)).1 := by simp [q, waveResult]
    have step' : ∀ j, a ≤ j → j < b → (q b).1 < (q j).2 := by
      intro j hj hjb
      rw [hq]
      have h₁ : j ≠ b := by omega
      have h₂ : j ≠ b+1 := by omega
      rw [ms.away j (by omega) (by omega) (show j ≠ ms.i from h₁) (show j ≠ ms.i+1 from h₂)]
      exact cross j hj (by omega)
    have result : waveResult q a b = waveResult p a (b+1) := by
      have hlt : a < b+1 := by omega
      simpa [q] using wave_compose (p := p) (a := a) (b := b+1) hlt
    have hh := Travel.step ⟨ms⟩ (ih (by omega) step')
    rw [result] at hh
    have hk : b-a+1 = b+1-a := by omega
    rw [hk] at hh
    exact hh

end Winkler
