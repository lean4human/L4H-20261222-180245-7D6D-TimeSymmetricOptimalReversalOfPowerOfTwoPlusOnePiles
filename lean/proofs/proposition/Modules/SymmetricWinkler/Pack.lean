import SymmetricWinkler.Halving
import SymmetricWinkler.CleanOne
import SymmetricWinkler.WaveArithmeticIndependent

namespace Winkler

structure Packed (N M g : ℕ) (p : RawBoard) : Prop where
  mirrorPrefix : ∀ j, 1 ≤ j → j ≤ N-M → (p j).1 + (p j).2 = 2*N+2
  tail : ∀ j, N-M < j → j ≤ N →
    p j = (encode g (2*(N+1-j)-1), encode g (2*(N+1-j)))
  suffix : ∀ j, N < j → p j = cleanStart N j

theorem pack_firstClean {K : ℕ} (hK : 1 ≤ K) :
    Packed (2*K) K 2 (firstClean (2*K) (K-1)) := by
  constructor
  · intro j hj hj'
    unfold firstClean
    split_ifs <;> omega
  · intro j hj hj'
    unfold firstClean encode
    have he : 2*K-1-(K-1) = K := by omega
    rw [he]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, Prod.mk.injEq]
    omega
  · intro j hj
    unfold firstClean
    have he : 2*K-1-(K-1) = K := by omega
    rw [he]
    simp (disch := omega) only [ite_eq_right]

theorem Packed.stage_zero {N M g : ℕ} {p : RawBoard} (h : Packed N M g p) :
    stageBoard p N M g 0 = p := by
  funext j
  by_cases hj : N-M < j ∧ j ≤ N
  · have hl : ¬ M-0 < N+1-j := by omega
    have hr : ¬ N+1-j ≤ 0 := by omega
    simp only [stageBoard_in hj, stagePair, ite_eq_right hl, ite_eq_right hr,
      Nat.add_zero, h.tail j hj.1 hj.2]
  · exact stageBoard_out hj

theorem encode_double {g a : ℕ} : encode (2*g) a = encode g (2*a) := by
  unfold encode
  ring

theorem Packed.stage_half {N q g : ℕ} {p : RawBoard} (h : Packed N (2*q) g p)
    (hg : g*(2*q) = N) (hN : 2*q ≤ N) :
    Packed N q (2*g) (stageBoard p N (2*q) g q) := by
  constructor
  · intro j hj hj'
    by_cases ho : j ≤ N-2*q
    · rw [stageBoard_out (by omega : ¬ (N-2*q < j ∧ j ≤ N))]
      exact h.mirrorPrefix j hj ho
    have hi : N-2*q < j ∧ j ≤ N := by omega
    have hr : 2*q-q < N+1-j := by omega
    simp only [stageBoard_in hi, stagePair, ite_eq_left hr, encode]
    have he : (2*(2*q+1-(N+1-j))-1)+(2*(N+1-j)-1) = 2*(2*q) := by omega
    calc
      _ = 2 + g * ((2*(2*q+1-(N+1-j))-1)+(2*(N+1-j)-1)) := by ring
      _ = 2*N+2 := by rw [he]; rw [← hg]; ring
  · intro j hj₁ hj₂
    have hi : N-2*q < j ∧ j ≤ N := by omega
    have hr₁ : ¬ 2*q-q < N+1-j := by omega
    have hr₂ : N+1-j ≤ q := by omega
    simp only [stageBoard_in hi, stagePair, ite_eq_right hr₁, ite_eq_left hr₂, encode_double]
    congr 2 <;> omega
  · intro j hj
    rw [stageBoard_out (by omega : ¬(N-2*q < j ∧ j ≤ N))]
    exact h.suffix j hj

theorem Packed.halve_all {N : ℕ} (r g : ℕ) {p : RawBoard}
    (hg : 0 < g) (hn : g * 2^r = N) (h : Packed N (2^r) g p) :
    ∃ f, RawTravel (2*N+1) (WaveArithmeticIndependent.halvingLength r) p f ∧ Packed N 1 N f := by
  induction r generalizing g p with
  | zero =>
    have eq : g = N := by simpa using hn
    exact ⟨p, Travel.refl _, by simpa [eq] using h⟩
  | succ r ih =>
    let q : ℕ := 2^r
    have eq : (2:ℕ)^(r+1) = 2*q := by rw [pow_succ]; dsimp [q]; ring
    rw [eq] at hn h
    have hN : 2*q ≤ N := by
      rw [← hn]
      exact Nat.le_mul_of_pos_left _ hg
    let mid := stageBoard p N (2*q) g q
    have hx : RawTravel (2*N+1) (q*q) p mid := by
      have ht := stageBoard_steps (base := p) hN hg (show q ≤ q from le_rfl)
      rw [h.stage_zero, show 2*q-q = q by omega] at ht
      exact ht
    have hp : Packed N q (2*g) mid := h.stage_half hn hN
    have hn' : (2*g)*q = N := by calc
      _ = g*(2*q) := by ring
      _ = N := hn
    obtain ⟨f, htravel, hf⟩ := ih (2*g) (p := mid) (by omega) hn' hp
    refine ⟨f, ?_, hf⟩
    simpa [WaveArithmeticIndependent.halvingLength,
      WaveArithmeticIndependent.nestedWaveLength_eq, q, pow_two] using hx.trans htravel

end Winkler
