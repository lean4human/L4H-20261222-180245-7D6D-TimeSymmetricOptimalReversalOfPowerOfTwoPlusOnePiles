import SymmetricWinkler.PhaseD

namespace Winkler

/-! The phase formulas follow Martin Strehler, arXiv:2612.11309v1, Definition 10
and Theorem 12. The article is CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). The proof represents
the paper's destination labels in natural coordinates and converts them
to the target's starting labels. Ito, Teruyama and Yoshida previously gave
the optimum count for these orders via a separate construction. -/

theorem order_three :
    ∃ f : ℕ → PilePosition 3, pileRun 3 (winklerBound 3) f ∧
      ∀ t ≤ winklerBound 3, f (winklerBound 3 - t) = pileRename (f t) := by
  let start := rawStart 3
  let s := waveResult start 1 2
  let x := waveResult s 2 3
  have a : RawTravel 3 1 start s :=
    wave_sound (n := 3) (p := start) (a := 1) (b := 2) (by decide) (by decide) (by decide) (by
      intro j hj h
      have eq : j = 1 := by omega
      subst j
      decide)
  have b : RawTravel 3 1 s x :=
    wave_sound (n := 3) (p := s) (a := 2) (b := 3) (by decide) (by decide) (by decide) (by
      intro j hj h
      have eq : j = 2 := by omega
      subst j
      decide)
  have c : RawSwap 3 x (rawRename 3 x) := by
    refine ⟨1,by decide,3,1,2,2,by decide,by decide,by decide,by decide,by decide,?_⟩
    intro j hj₀ hj₁ hj₂ hj₃
    have eq : j = 3 := by omega
    subst j
    decide
  exact symmetric_run_of_raw (by decide) (a.trans b) c

theorem powers_run (r : ℕ) :
    let K : ℕ := 2^r
    let n := 4*K+1
    ∃ f : ℕ → PilePosition n, pileRun n (winklerBound n) f ∧
      ∀ t ≤ winklerBound n, f (winklerBound n - t) = pileRename (f t) := by
  let K := (2:ℕ)^r
  let N := 2*K
  let n := 2*N+1
  have hK : 1 ≤ K := Nat.succ_le_of_lt (by dsimp [K]; positivity)
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hn : 0 < n := by dsimp [n]; omega
  have a : RawTravel n (N*(N-1)) (rawStart n) (aOdd n (N-1)) := by
    have h := phaseA_odd (n := n) (p := N-1) (by omega) (by dsimp [n]; omega)
    rwa [show N-1+1=N by omega, Nat.mul_comm (N-1) N] at h
  have b : RawTravel n (2*N-1) (aOdd n (N-1)) (cleanStart N) := phaseB hN
  have c : RawTravel n (WaveArithmeticIndependent.nestedWaveLength (K-1))
      (cleanStart N) (firstClean N (K-1)) := by
    have hc := firstClean_steps hK (w := K-1) le_rfl
    rw [firstClean_zero hN, show 2*K-2-(K-1)=K-1 by omega] at hc
    have he : n = 4*K+1 := by dsimp [n,N]; omega
    rw [he]
    simpa only [WaveArithmeticIndependent.nestedWaveLength_eq, pow_two, N] using hc
  obtain ⟨p,d,hp⟩ := Packed.halve_all (N := N) r 2 (by decide) rfl (pack_firstClean hK)
  have e : RawTravel n N p (midBoard N p) := phaseD hN hp
  have h := (((a.trans b).trans c).trans d).trans e
  let half := N*(N-1)+(2*N-1)+WaveArithmeticIndependent.nestedWaveLength (K-1)+
    WaveArithmeticIndependent.halvingLength r+N
  have hlen : winklerBound n = 2*half+1 := by
    have hh : 3*(2*half+1)=n*(2*n-1) := WaveArithmeticIndependent.symmetricRunLength_closed r
    unfold winklerBound
    omega
  have he : 4*K+1 = n := by dsimp [n,N]; omega
  dsimp only
  rw [he]
  change ∃ f : ℕ → PilePosition n, pileRun n (winklerBound n) f ∧
    ∀ t ≤ winklerBound n, f (winklerBound n-t) = pileRename (f t)
  rw [hlen]
  exact symmetric_run_of_raw hn h (middleSwap hN hp)

end Winkler
