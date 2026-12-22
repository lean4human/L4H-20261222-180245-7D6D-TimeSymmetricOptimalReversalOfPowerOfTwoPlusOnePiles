import SymmetricWinkler.PhaseB

namespace Winkler

def firstClean (N w : ℕ) : RawBoard := fun j =>
  if 1 ≤ j ∧ j ≤ w+1 then (2*j, 2*N+2-2*j)
  else if w+2 ≤ j ∧ j ≤ N-1-w then (2*N+2-2*j, 2*N+5+2*w-2*j)
  else if N-w ≤ j ∧ j ≤ N then (4*(N-j)+3, 4*(N-j)+5)
  else cleanStart N j

theorem firstClean_zero {N : ℕ} (hN : 2 ≤ N) : firstClean N 0 = cleanStart N := by
  funext j
  unfold firstClean cleanStart
  split_ifs <;> (try simp_all only [Prod.mk.injEq, true_and]) <;> omega

theorem firstClean_step_eq {K w : ℕ} (hK : 1 ≤ K) (hw : w+2 ≤ K) :
    waveResult (firstClean (2*K) w) (w+2) (2*K-1-w) =
      firstClean (2*K) (w+1) := by
  have hne : w+2 ≠ 2*K-1-w := by omega
  funext j
  unfold waveResult
  rw [ite_eq_right hne]
  split_ifs with hj hb hc
  · subst j
    unfold firstClean
    simp (disch := omega) only [ite_eq_left, ite_eq_right, Prod.mk.injEq, and_true]
    omega
  · subst j
    unfold firstClean
    simp (disch := omega) only [ite_eq_left, ite_eq_right, Prod.mk.injEq]
    omega
  · unfold firstClean
    simp (disch := omega) only [ite_eq_left, ite_eq_right, Prod.mk.injEq, true_and]
    omega
  · by_cases hleft : j < w+2
    · by_cases h0 : j = 0
      · subst j
        simp (disch := omega) only [firstClean, ite_eq_right]
      · simp (disch := omega) only [firstClean, ite_eq_left]
    · by_cases hright : j ≤ 2*K
      · simp (disch := omega) only [firstClean, ite_eq_left, ite_eq_right]
      · simp (disch := omega) only [firstClean, ite_eq_right]

theorem firstClean_step {K w : ℕ} (hK : 1 ≤ K) (hw : w+2 ≤ K) :
    RawTravel (4*K+1) (2*K-3-2*w) (firstClean (2*K) w) (firstClean (2*K) (w+1)) := by
  have h := wave_sound (p := firstClean (2*K) w) (a := w+2) (b := 2*K-1-w)
    (n := 4*K+1) (by omega) (by omega) (by omega)
    (by intro j hj hb; unfold firstClean; split_ifs <;> omega)
  rw [firstClean_step_eq hK hw] at h
  have hlen : 2*K-1-w-(w+2) = 2*K-3-2*w := by omega
  rw [hlen] at h
  exact h

theorem firstClean_steps {K w : ℕ} (hK : 1 ≤ K) (hw : w ≤ K-1) :
    RawTravel (4*K+1) (w*(2*K-2-w)) (firstClean (2*K) 0) (firstClean (2*K) w) := by
  induction w with
  | zero => simp; exact Travel.refl _
  | succ w ih =>
    have h₁ := ih (by omega)
    have h₂ := firstClean_step hK (by omega : w+2 ≤ K)
    have h := h₁.trans h₂
    have hl : w*(2*K-2-w)+(2*K-3-2*w) = (w+1)*(2*K-2-(w+1)) := by
      zify [show w ≤ 2*K-2 by omega, show 2 ≤ 2*K by omega,
        show 3 ≤ 2*K by omega, show 2*w ≤ 2*K-3 by omega,
        show w+1 ≤ 2*K-2 by omega]
      ring
    rw [hl] at h
    exact h

end Winkler
