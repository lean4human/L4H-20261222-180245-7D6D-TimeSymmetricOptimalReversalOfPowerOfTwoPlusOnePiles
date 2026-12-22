import SymmetricWinkler.Pack

namespace Winkler

def midBoard (N : ℕ) (p : RawBoard) : RawBoard := fun j =>
  if j ≤ N then p j
  else if j = N+1 then (1,N+1)
  else if j ≤ 2*N then (2*N+2-j,j)
  else if j = 2*N+1 then (1,2*N+1)
  else p j

theorem phaseD_eq {N : ℕ} {p : RawBoard} (hN : 2 ≤ N) (h : Packed N 1 N p) :
    waveResult p (N+1) (2*N+1) = midBoard N p := by
  have hn : N+1 ≠ 2*N+1 := by omega
  have hb : p (2*N+1) = (1,1) := by
    rw [h.suffix _ (by omega)]
    simp (disch := omega) only [cleanStart, rawStart, ite_eq_right, Prod.mk.injEq]
    omega
  funext j
  unfold waveResult
  rw [ite_eq_right hn]
  split_ifs with hj h₂ h₃
  · subst j
    rw [hb, h.suffix (N+1) (by omega)]
    simp (disch := omega) only [midBoard, cleanStart, ite_eq_left, ite_eq_right, ite_true]
  · subst j
    rw [hb, h.suffix _ (by omega)]
    simp (disch := omega) only [midBoard, cleanStart, ite_eq_left, ite_eq_right, ite_true, Prod.mk.injEq, true_and]
    omega
  · rw [h.suffix j (by omega), h.suffix (j-1) (by omega)]
    by_cases he : j-1 = N+1
    · simp (disch := omega) only [midBoard, cleanStart, ite_eq_left, ite_eq_right, Prod.mk.injEq, true_and]
      omega
    · simp (disch := omega) only [midBoard, cleanStart, ite_eq_left, ite_eq_right, Prod.mk.injEq, true_and]
      omega
  · by_cases hN' : j ≤ N
    · simp only [midBoard, ite_eq_left hN']
    · have hmid : ¬ j ≤ 2*N := by omega
      simp only [midBoard, ite_eq_right hN', ite_eq_right hmid, ite_eq_right hj,
        ite_eq_right h₂]

theorem phaseD {N : ℕ} {p : RawBoard} (hN : 2 ≤ N) (hp : Packed N 1 N p) :
    RawTravel (2*N+1) N p (midBoard N p) := by
  have h := wave_sound (n := 2*N+1) (p := p) (a := N+1) (b := 2*N+1)
    (by omega) (by omega) (by omega)
    (by
      intro j hj hbound
      rw [hp.suffix _ (by omega), hp.suffix _ (by omega)]
      by_cases hcenter : j = N+1
      · simp (disch := omega) only [cleanStart, rawStart, ite_eq_left, ite_eq_right]
        omega
      · simp (disch := omega) only [cleanStart, rawStart, ite_eq_left, ite_eq_right]
        omega)
  rw [phaseD_eq hN hp, show 2*N+1-(N+1)=N by omega] at h
  exact h

def middleSwap {N : ℕ} {p : RawBoard} (hN : 2 ≤ N) (hp : Packed N 1 N p) :
    RawSwap (2*N+1) (midBoard N p) (rawRename (2*N+1) (midBoard N p)) := by
  have hNpair : p N = (N+1,2*N+1) := by
    rw [hp.tail N (by omega) le_rfl]
    simp (disch := omega) only [show N+1-N=1 by omega, encode, Nat.mul_one,
      Nat.reduceSub, Prod.mk.injEq]
    omega
  have hn : midBoard N p N = (N+1,2*N+1) := by
    simpa only [midBoard, ite_eq_left le_rfl] using hNpair
  have hnext : midBoard N p (N+1) = (1,N+1) := by
    simp (disch := omega) only [midBoard, ite_eq_left, ite_eq_right, ite_true]
  refine ⟨N,⟨by omega,by omega⟩,2*N+1,1,N+1,N+1,by omega,hn,hnext,?_,?_,?_⟩
  · simp only [rawRename, hn, Prod.mk.injEq]
    omega
  · simp only [rawRename, hnext, Prod.mk.injEq]
    omega
  · intro j hj₀ hj₁ hj₂ hj₃
    unfold rawRename
    by_cases hleft : j ≤ N
    · simp only [midBoard, ite_eq_left hleft]
      have hs := hp.mirrorPrefix j hj₀ (by omega : j ≤ N-1)
      cases he : p j with
      | mk x y =>
        simp only [Prod.mk.injEq]
        rw [he] at hs
        change x+y = 2*N+2 at hs
        change 2*N+2-y = x ∧ 2*N+2-x = y
        omega
    by_cases hright : j ≤ 2*N
    · simp (disch := omega) only [midBoard, ite_eq_left, ite_eq_right, Prod.mk.injEq, true_and]
      omega
    have hlast : j = 2*N+1 := by omega
    subst j
    simp (disch := omega) only [midBoard, ite_eq_right, ite_true, Prod.mk.injEq]
    omega

end Winkler
