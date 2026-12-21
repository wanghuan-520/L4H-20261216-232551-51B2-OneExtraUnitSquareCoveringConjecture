import Mathlib

theorem SquareCover.largeOrderCutoff {n energy : ℝ}
    (sectionBound : n < 1 + energy / Real.sqrt 2)
    (stripBound : energy ≤ ((22 / 10) * 1621) ^ 2 + 1) :
    n < 8992832 := by
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : (n - 1) * Real.sqrt 2 < energy :=
    (lt_div_iff₀ hpos).mp (by linarith)
  have hconstant : ((22 / 10 : ℝ) * 1621) ^ 2 + 1 < 8992831 * Real.sqrt 2 := by
    by_contra! h
    have hpos' : 0 ≤ 8992831 * Real.sqrt 2 := by positivity
    have hsq' : (8992831 * Real.sqrt 2) ^ 2 ≤ (((22 / 10 : ℝ) * 1621) ^ 2 + 1) ^ 2 := by
      gcongr
    rw [mul_pow, hsq] at hsq'
    norm_num at hsq'
  have hproduct := hmul.trans_le stripBound |>.trans hconstant
  have hn : n - 1 < (8992831 : ℝ) := lt_of_mul_lt_mul_right hproduct hpos.le
  linarith

#print axioms SquareCover.largeOrderCutoff
