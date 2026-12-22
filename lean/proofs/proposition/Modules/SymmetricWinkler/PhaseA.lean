import SymmetricWinkler.Wave

namespace Winkler

def aEven (n p : ℕ) : RawBoard := fun j =>
  if 1 ≤ j ∧ j ≤ p then (n+1-2*j,n+2-2*j)
  else if 1 ≤ j ∧ j ≤ 2*p then (n+1-j,n+j-2*p)
  else rawStart n j

def aOdd (n p : ℕ) : RawBoard := fun j =>
  if 1 ≤ j ∧ j ≤ p then (n+1-2*j,n+2-2*j)
  else if j = p+1 then (n-2*p,n-p)
  else if 1 ≤ j ∧ j ≤ 2*p+1 then (n+1-j,n+j-(2*p+1))
  else rawStart n j

theorem a_even_zero (n : ℕ) : aEven n 0 = rawStart n := by
  funext j
  by_cases h : j = 0
  · subst j
    simp [aEven, rawStart]
  · have hp : ¬ j ≤ 0 := by omega
    simp [aEven, hp]

theorem phaseA_base {n : ℕ} (hn : 2 ≤ n) :
    RawTravel n 1 (rawStart n) (aEven n 1) := by
  have h := wave_sound (p := rawStart n) (a := 1) (b := 2) (by omega) hn (by omega)
    (by
      intro j h₁ h₂
      have h₃ : j = 1 := by omega
      rw [h₃]
      change n+1-2 < n+1-1
      omega)
  have heq : waveResult (rawStart n) 1 2 = aEven n 1 := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp [waveResult,aEven,rawStart]
    have hp : 1 ≤ j := by omega
    unfold waveResult aEven rawStart
    simp only [show (1 : ℕ) ≠ 2 by decide, ite_false, Nat.reduceMul, Nat.reduceSub, hp, true_and]
    split_ifs <;> simp_all only [Prod.mk.injEq, true_and, not_true_eq_false] <;> omega
  rw [heq] at h
  exact h

theorem a_even_to_odd_eq {n p : ℕ} (hp : 1 ≤ p) (hn : 2*p+1 ≤ n) :
    waveResult (aEven n p) (p+1) (2*p+1) = aOdd n p := by
  funext j
  unfold waveResult aEven aOdd rawStart
  split_ifs <;> simp_all only [Prod.mk.injEq, true_and, not_true_eq_false, not_false_eq_true] <;> omega

theorem a_odd_to_even_eq {n p : ℕ} (hp : 1 ≤ p) (hn : 2*(p+1) ≤ n) :
    waveResult (aOdd n p) (p+1) (2*(p+1)) = aEven n (p+1) := by
  have hab : p+1 ≠ 2*(p+1) := by omega
  funext j
  unfold waveResult
  rw [ite_eq_right hab]
  split_ifs with hj h₂ h₃
  · subst j
    unfold aOdd aEven rawStart
    split_ifs <;> simp_all only [Prod.mk.injEq, true_and, not_true_eq_false, not_false_eq_true] <;> omega
  · subst j
    unfold aOdd aEven rawStart
    split_ifs <;> simp_all only [Prod.mk.injEq, true_and] <;> omega
  · unfold aOdd aEven rawStart
    split_ifs <;> simp_all only [Prod.mk.injEq, true_and] <;> omega
  · unfold aOdd aEven rawStart
    split_ifs <;> simp_all only [Prod.mk.injEq, true_and] <;> omega

theorem a_even_to_odd {n p : ℕ} (hp : 1 ≤ p) (hn : 2*p+1 ≤ n) :
    RawTravel n p (aEven n p) (aOdd n p) := by
  have h := wave_sound (p := aEven n p) (a := p+1) (b := 2*p+1) (by omega) hn (by omega)
    (by intro j hj hb
        unfold aEven rawStart
        split_ifs <;> omega)
  rw [a_even_to_odd_eq hp hn] at h
  have hl : 2*p+1-(p+1) = p := by omega
  rw [hl] at h
  exact h

theorem a_odd_to_even {n p : ℕ} (hp : 1 ≤ p) (hn : 2*(p+1) ≤ n) :
    RawTravel n (p+1) (aOdd n p) (aEven n (p+1)) := by
  have h := wave_sound (p := aOdd n p) (a := p+1) (b := 2*(p+1)) (by omega) hn (by omega)
    (by intro j hj hb
        unfold aOdd rawStart
        split_ifs <;> omega)
  rw [a_odd_to_even_eq hp hn] at h
  have hl : 2*(p+1)-(p+1) = p+1 := by omega
  rw [hl] at h
  exact h

theorem phaseA_even {n p : ℕ} (hp : 1 ≤ p) (hn : 2*p ≤ n) :
    RawTravel n (p*p) (rawStart n) (aEven n p) := by
  induction p, hp using Nat.le_induction with
  | base => exact phaseA_base hn
  | succ p hp ih =>
    have h₀ := ih (by omega)
    have h₁ := a_even_to_odd hp (by omega : 2*p+1 ≤ n)
    have h₂ := a_odd_to_even hp hn
    have h := (h₀.trans h₁).trans h₂
    have hl : p*p+p+(p+1) = (p+1)*(p+1) := by ring
    rw [hl] at h
    exact h

theorem phaseA_odd {n p : ℕ} (hp : 1 ≤ p) (hn : 2*p+1 ≤ n) :
    RawTravel n (p*(p+1)) (rawStart n) (aOdd n p) := by
  have hh := (phaseA_even hp (by omega : 2*p ≤ n)).trans (a_even_to_odd hp hn)
  simpa [Nat.mul_add] using hh

end Winkler
