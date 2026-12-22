import SymmetricWinkler.PhaseA

namespace Winkler

def cleanStart (N : ℕ) : RawBoard := fun j =>
  if j = 0 then rawStart (2*N+1) 0
  else if j = 1 then (2,2*N)
  else if j < N then (2*N+2-2*j,2*N+5-2*j)
  else if j = N then (3,5)
  else if j = N+1 then (N+1,N+2)
  else if j ≤ 2*N then (2*N+2-j,j+1)
  else rawStart (2*N+1) j

theorem phaseB_eq {N : ℕ} (hN : 2 ≤ N) :
    waveResult (aOdd (2*N+1) (N-1)) 1 (2*N) = cleanStart N := by
  funext j
  unfold waveResult aOdd rawStart cleanStart
  by_cases h0 : j = 0
  · subst j
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, rawStart]
  by_cases h1 : j = 1
  · subst j
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, Prod.mk.injEq]
    omega
  by_cases hlt : j < N
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, Prod.mk.injEq, true_and]
    omega
  by_cases he : j = N
  · subst j
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, Prod.mk.injEq]
    omega
  by_cases hs : j = N+1
  · subst j
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, Prod.mk.injEq]
    omega
  by_cases hlt' : j < 2*N
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, Prod.mk.injEq, true_and]
    omega
  by_cases he' : j = 2*N
  · subst j
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, Prod.mk.injEq, true_and]
    omega
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, rawStart]

theorem phaseB {N : ℕ} (hN : 2 ≤ N) :
    RawTravel (2*N+1) (2*N-1) (aOdd (2*N+1) (N-1)) (cleanStart N) := by
  have h := wave_sound (n := 2*N+1) (p := aOdd (2*N+1) (N-1)) (a := 1) (b := 2*N)
    (by omega) (by omega) (by omega)
    (by intro j hj hb; unfold aOdd rawStart; split_ifs <;> omega)
  rw [phaseB_eq hN] at h
  exact h

end Winkler
