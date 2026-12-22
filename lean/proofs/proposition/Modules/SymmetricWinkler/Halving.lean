import SymmetricWinkler.Wave

namespace Winkler

def encode (g a : ℕ) : ℕ := 1 + g*a

theorem encode_lt {g a b : ℕ} (hg : 0 < g) (hab : a < b) :
    encode g a < encode g b := by
  unfold encode
  exact Nat.add_lt_add_left ((Nat.mul_lt_mul_left hg).mpr hab) _

/-- The block coordinates after the first i nested waves of one halving stage. -/
def stagePair (M r i : ℕ) : ℕ × ℕ :=
  if M-i < r then (2*(M+1-r)-1, 2*r-1)
  else if r ≤ i then (4*r-2, 4*r)
  else (2*r-1, 2*(r+i))

def stageBoard (base : RawBoard) (N M g i : ℕ) : RawBoard := fun j =>
  if N-M < j ∧ j ≤ N then
    let q := stagePair M (N+1-j) i
    (encode g q.1, encode g q.2)
  else base j

theorem stageBoard_in {base : RawBoard} {N M g i j : ℕ} (hj : N-M < j ∧ j ≤ N) :
    stageBoard base N M g i j =
      (encode g (stagePair M (N+1-j) i).1, encode g (stagePair M (N+1-j) i).2) := by
  exact ite_eq_left hj

theorem stageBoard_out {base : RawBoard} {N M g i j : ℕ} (hj : ¬(N-M < j ∧ j ≤ N)) :
    stageBoard base N M g i j = base j := by
  exact ite_eq_right hj

theorem stageBoard_step_eq {base : RawBoard} {N q g i : ℕ}
    (hN : 2*q ≤ N) (hi : i < q) :
    waveResult (stageBoard base N (2*q) g i) (N-2*q+1+i) (N-i) =
      stageBoard base N (2*q) g (i+1) := by
  let a := N-2*q+1+i
  let b := N-i
  have hab : a < b := by dsimp [a,b]; omega
  have hA : N-2*q < a ∧ a ≤ N := by dsimp [a]; omega
  have hB : N-2*q < b ∧ b ≤ N := by dsimp [b]; omega
  have hB' : N-2*q < b-1 ∧ b-1 ≤ N := by dsimp [b]; omega
  have ra : N+1-a = 2*q-i := by dsimp [a]; omega
  have rb : N+1-b = i+1 := by dsimp [b]; omega
  have rb' : N+1-(b-1) = i+2 := by dsimp [b]; omega
  change waveResult _ a b = _
  funext j
  unfold waveResult
  rw [ite_eq_right hab.ne]
  split_ifs with hj hk hint
  · subst j
    simp only [stageBoard_in hA, stageBoard_in hB, ra, rb, stagePair]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, Prod.mk.injEq, and_true]
    congr 1
    omega
  · subst j
    simp only [stageBoard_in hB, stageBoard_in hB', rb, rb', stagePair]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, Prod.mk.injEq]
    constructor <;> congr 1 <;> omega
  · have hj' : N-2*q < j ∧ j ≤ N := by dsimp [a,b] at hint; omega
    have hj'' : N-2*q < j-1 ∧ j-1 ≤ N := by dsimp [a,b] at hint; omega
    simp only [stageBoard_in hj', stageBoard_in hj'', stagePair]
    dsimp [a,b] at hint
    simp (disch := omega) only [ite_eq_right, Prod.mk.injEq, true_and]
    congr 1
    omega
  · by_cases hout : N-2*q < j ∧ j ≤ N
    · simp only [stageBoard_in hout, stagePair]
      dsimp [a,b] at hj hk hint
      by_cases hjb : j < a
      · dsimp [a] at hjb
        simp (disch := omega) only [ite_eq_left]
      · dsimp [a] at hjb
        simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp only [stageBoard_out hout]

theorem stageBoard_step {base : RawBoard} {N q g i : ℕ}
    (hN : 2*q ≤ N) (hg : 0 < g) (hi : i < q) :
    RawTravel (2*N+1) (2*q-1-2*i) (stageBoard base N (2*q) g i)
      (stageBoard base N (2*q) g (i+1)) := by
  have h := wave_sound (n := 2*N+1) (p := stageBoard base N (2*q) g i)
    (a := N-2*q+1+i) (b := N-i) (by omega) (by omega) (by omega)
    (by
      intro j hj hb
      have hB : N-2*q < N-i ∧ N-i ≤ N := by omega
      have hJ : N-2*q < j ∧ j ≤ N := by omega
      simp only [stageBoard_in hB, stageBoard_in hJ, stagePair]
      split_ifs <;> first | omega | (apply encode_lt hg; omega))
  rw [stageBoard_step_eq hN hi] at h
  have hlen : N-i-(N-2*q+1+i) = 2*q-1-2*i := by omega
  rw [hlen] at h
  exact h

theorem stageBoard_steps {base : RawBoard} {N q g i : ℕ}
    (hN : 2*q ≤ N) (hg : 0 < g) (hi : i ≤ q) :
    RawTravel (2*N+1) (i*(2*q-i)) (stageBoard base N (2*q) g 0)
      (stageBoard base N (2*q) g i) := by
  induction i with
  | zero => simpa using (Travel.refl (stageBoard base N (2*q) g 0) :
      RawTravel (2*N+1) 0 _ _)
  | succ i ih =>
    have h := (ih (by omega)).trans (stageBoard_step hN hg (by omega : i < q))
    have hl : i*(2*q-i)+(2*q-1-2*i) = (i+1)*(2*q-(i+1)) := by
      zify [show i ≤ 2*q by omega, show 1 ≤ 2*q by omega,
        show 2*i ≤ 2*q-1 by omega, show i+1 ≤ 2*q by omega]
      ring
    rw [hl] at h
    exact h

end Winkler
