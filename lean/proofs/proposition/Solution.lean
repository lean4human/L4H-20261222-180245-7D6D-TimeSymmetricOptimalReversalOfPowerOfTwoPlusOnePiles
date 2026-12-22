import Target
import SymmetricWinkler.Assemble

/-- Formalizes Strehler's Theorem 12, arXiv:2612.11309v1. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => exact Winkler.order_three
    | succ r =>
      have h : (2:ℕ)^(r+1+1)+1 = 4*2^r+1 := by rw [pow_succ,pow_succ]; ring
      rw [h]
      exact Winkler.powers_run r
