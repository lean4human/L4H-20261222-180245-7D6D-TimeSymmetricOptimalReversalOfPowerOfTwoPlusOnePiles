import Mathlib

namespace Winkler.WaveArithmeticIndependent

/-- Lengths of the nested waves on a segment whose even size is twice k. -/
def nestedWaveLength (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (2 * (k - i) - 1)

theorem nestedWaveLength_eq (k : ℕ) : nestedWaveLength k = k ^ 2 := by
  induction k with
  | zero => simp [nestedWaveLength]
  | succ k ih =>
    rw [nestedWaveLength, Finset.sum_range_succ']
    have shift : ∀ i : ℕ, k + 1 - (i + 1) = k - i := by omega
    simp only [shift, Nat.sub_zero]
    change nestedWaveLength k + (2 * (k + 1) - 1) = (k + 1) ^ 2
    rw [ih]
    have term : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [term]
    ring

/-- The later phases halve the width, and contribute one nested-wave series at each width. -/
def halvingLength : ℕ → ℕ
  | 0 => 0
  | r + 1 => nestedWaveLength (2 ^ r) + halvingLength r

theorem halvingLength_closed (r : ℕ) :
    3 * halvingLength r + 1 = (2 ^ r) ^ 2 := by
  induction r with
  | zero => simp [halvingLength]
  | succ r ih =>
    rw [halvingLength, nestedWaveLength_eq, pow_succ]
    calc
      3 * ((2 ^ r) ^ 2 + halvingLength r) + 1 =
          3 * (2 ^ r) ^ 2 + (3 * halvingLength r + 1) := by ring
      _ = (2 ^ r * 2) ^ 2 := by rw [ih]; ring

/-- Pairing successive phases of the first sweep gives two equal contributions. -/
theorem firstSweepLength_closed (N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ Finset.range (2 * (N - 1)), ((i + 2) / 2)) = N * (N - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 1 := ⟨N-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  clear hN
  induction k with
  | zero => simp
  | succ k ih =>
    have bound : 2 * (k + 1) = (2*k+1)+1 := by omega
    rw [bound, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have lastEven : (2*k+2)/2 = k+1 := by omega
    have lastOdd : (2*k+1+2)/2 = k+1 := by omega
    rw [lastEven,lastOdd]
    ring

/-- Arithmetic of the doubled wave run including the single middle exchange. -/
theorem symmetricRunLength_closed (r : ℕ) :
    let K := 2^r
    let N := 2*K
    let n := 2*N+1
    let half := N*(N-1) + (2*N-1) + nestedWaveLength (K-1) + halvingLength r + N
    3*(2*half+1) = n*(2*n-1) := by
  dsimp
  rw [nestedWaveLength_eq]
  have hk : 0 < (2:ℕ)^r := by positivity
  have h := halvingLength_closed r
  let K := 2^r
  obtain ⟨k, hk'⟩ : ∃ k : ℕ, K = k+1 := ⟨K-1, by dsimp [K]; omega⟩
  change (2:ℕ)^r = k+1 at hk'
  rw [hk'] at h ⊢
  have a : 2*(k+1)-1 = 2*k+1 := by omega
  have b : 2*(2*(k+1))-1 = 4*k+3 := by omega
  have c : k+1-1=k := by omega
  have e : 2*(2*(2*(k+1))+1)-1 = 8*k+9 := by omega
  rw [a,b,c,e]
  nlinarith only [h]


end Winkler.WaveArithmeticIndependent
