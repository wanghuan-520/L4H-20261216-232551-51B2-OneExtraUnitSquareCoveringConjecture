import Mathlib

def insideUnit37327 (a b c s x y : ℝ) : Prop :=
  |c * (x - a) + s * (y - b)| ≤ 1 / 2 ∧
  |c * (y - b) - s * (x - a)| ≤ 1 / 2

theorem SquareCover.horizontalChord_cap {a b c s x₀ x₁ y : ℝ}
    (hl : insideUnit37327 a b c s x₀ y) (hr : insideUnit37327 a b c s x₁ y) :
    c * (x₁ - x₀) ≤ 1 := by
  linarith [(abs_le.mp hl.1).1, (abs_le.mp hr.1).2]

theorem SquareCover.horizontalChord_depth {a b c s x₀ x₁ y : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hnorm : c ^ 2 + s ^ 2 = 1)
    (hl : insideUnit37327 a b c s x₀ y) (hr : insideUnit37327 a b c s x₁ y) :
    c * s * (x₁ - x₀) ≤ y - b + (c + s) / 2 ∧
    c * s * (x₁ - x₀) ≤ b - y + (c + s) / 2 := by
  have hlow := add_le_add
    (mul_le_mul_of_nonneg_left (abs_le.mp hl.1).1 hs)
    (mul_le_mul_of_nonneg_left (abs_le.mp hr.2).1 hc)
  have hhigh := add_le_add
    (mul_le_mul_of_nonneg_left (abs_le.mp hr.1).2 hs)
    (mul_le_mul_of_nonneg_left (abs_le.mp hl.2).2 hc)
  have hy : (c ^ 2 + s ^ 2) * (y - b) = y - b := by rw [hnorm, one_mul]
  constructor <;> nlinarith only [hlow, hhigh, hy]

theorem SquareCover.twoHorizontalChords {a b c s x₀ x₁ x₂ x₃ y₀ y₁ : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hnorm : c ^ 2 + s ^ 2 = 1)
    (h₀ : insideUnit37327 a b c s x₀ y₀) (h₁ : insideUnit37327 a b c s x₁ y₀)
    (h₂ : insideUnit37327 a b c s x₂ y₁) (h₃ : insideUnit37327 a b c s x₃ y₁) :
    c * s * ((x₁ - x₀) + (x₃ - x₂)) ≤ c + s - (y₁ - y₀) := by
  have hl := (SquareCover.horizontalChord_depth hc hs hnorm h₀ h₁).1
  have hu := (SquareCover.horizontalChord_depth hc hs hnorm h₂ h₃).2
  linear_combination hl + hu

theorem SquareCover.twoSeparatedHorizontalChords {a b c s x₀ x₁ x₂ x₃ y₀ y₁ : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hnorm : c ^ 2 + s ^ 2 = 1) (hsep : 1 < y₁ - y₀)
    (h₀ : insideUnit37327 a b c s x₀ y₀) (h₁ : insideUnit37327 a b c s x₁ y₀)
    (h₂ : insideUnit37327 a b c s x₂ y₁) (h₃ : insideUnit37327 a b c s x₃ y₁) :
    (x₁ - x₀) + (x₃ - x₂) < 2 / (1 + c + s) := by
  have h := SquareCover.twoHorizontalChords hc.le hs.le hnorm h₀ h₁ h₂ h₃
  have hfactor : (c + s - 1) * (1 + c + s) = 2 * (c * s) := by
    nlinarith only [hnorm]
  have hden : 0 < 1 + c + s := by positivity
  have hmul := mul_lt_mul_of_pos_right
    (show c * s * ((x₁ - x₀) + (x₃ - x₂)) < c + s - 1 by linarith)
    hden
  rw [hfactor] at hmul
  apply (lt_div_iff₀ hden).mpr
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hc.le hs.le)
  calc
    c * s * (((x₁ - x₀) + (x₃ - x₂)) * (1 + c + s)) =
        c * s * ((x₁ - x₀) + (x₃ - x₂)) * (1 + c + s) := by ring
    _ < c * s * 2 := by linarith

theorem SquareCover.horizontalProjection {a b c s x y : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hnorm : c ^ 2 + s ^ 2 = 1)
    (hp : insideUnit37327 a b c s x y) : |y - b| ≤ (c + s) / 2 := by
  have h := SquareCover.horizontalChord_depth hc hs hnorm hp hp
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem SquareCover.noThreeSeparatedHorizontalContacts
    {a b c s x₀ x₂ y₀ y₁ y₂ : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hnorm : c ^ 2 + s ^ 2 = 1)
    (hsep₀ : 1 < y₁ - y₀) (hsep₁ : 1 < y₂ - y₁)
    (h₀ : insideUnit37327 a b c s x₀ y₀) (h₂ : insideUnit37327 a b c s x₂ y₂) :
    False := by
  have h := SquareCover.twoHorizontalChords hc hs hnorm h₀ h₀ h₂ h₂
  have hw : c + s ≤ 2 := by nlinarith [sq_nonneg (c - 1), sq_nonneg (s - 1)]
  simp at h
  linarith

theorem SquareCover.heightAboveHorizontalChord {a b c s x₀ x₁ x₂ y₀ y₂ : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hnorm : c ^ 2 + s ^ 2 = 1)
    (h₀ : insideUnit37327 a b c s x₀ y₀) (h₁ : insideUnit37327 a b c s x₁ y₀)
    (h₂ : insideUnit37327 a b c s x₂ y₂) :
    y₂ - y₀ ≤ c + s - c * s * (x₁ - x₀) := by
  have h := SquareCover.twoHorizontalChords hc hs hnorm h₀ h₁ h₂ h₂
  simp only [sub_self, add_zero] at h
  linarith

#print axioms SquareCover.twoSeparatedHorizontalChords
#print axioms SquareCover.noThreeSeparatedHorizontalContacts
#print axioms SquareCover.heightAboveHorizontalChord

theorem SquareCover.adjacentGridpoints_exclude_parallel {a b c s left right x y z gap : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hnorm : c ^ 2 + s ^ 2 = 1)
    (hgap : 1 < gap) (hchord : gap ≤ right - left)
    (hl : insideUnit37327 a b c s left y)
    (hr : insideUnit37327 a b c s right y)
    (hz : insideUnit37327 a b c s x z) :
    |z - y| < gap := by
  have hup := SquareCover.heightAboveHorizontalChord hc hs hnorm hl hr hz
  have hd := SquareCover.twoHorizontalChords hc hs hnorm hz hz hl hr
  simp only [sub_self, zero_add] at hd
  have hlength : c * s ≤ c * s * (right - left) := by
    simpa using mul_le_mul_of_nonneg_left
      (show 1 ≤ right - left by linarith) (mul_nonneg hc hs)
  have hwidth : c + s - c * s ≤ 1 := by
    nlinarith only [hnorm, sq_nonneg (c + s - 1)]
  rw [abs_lt]
  constructor <;> linarith

theorem SquareCover.twoGridpointWeight {c s gap parallel transverse : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hcs : s ≤ c)
    (hnorm : c ^ 2 + s ^ 2 = 1) (hgap : 1 ≤ gap)
    (hp : c * parallel ≤ 1) (ht : c * s * transverse ≤ c + s - gap) :
    parallel + transverse ≤ 3 * Real.sqrt 2 - 2 * gap := by
  have hct : 0 < c * s := mul_pos hc hs
  have hct' : c * s ≤ 1 / 2 := by nlinarith only [hnorm, sq_nonneg (c - s)]
  have hden : 0 < 1 + c + s := by positivity
  have hfactor : (c + s - 1) * (1 + c + s) = 2 * (c * s) := by
    nlinarith only [hnorm]
  have hslope : c * s * (2 * (gap - 1)) ≤ gap - 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hct' (sub_nonneg.mpr hgap)]
  have hT : transverse + 2 * (gap - 1) ≤ 2 / (1 + c + s) := by
    have hT' : c * s * (transverse + 2 * (gap - 1)) ≤ c + s - 1 := by
      nlinarith only [ht, hslope]
    apply (le_div_iff₀ hden).mpr
    apply le_of_mul_le_mul_left _ hct
    calc
      c * s * ((transverse + 2 * (gap - 1)) * (1 + c + s)) =
          c * s * (transverse + 2 * (gap - 1)) * (1 + c + s) := by ring
      _ ≤ (c + s - 1) * (1 + c + s) := mul_le_mul_of_nonneg_right hT' hden.le
      _ = c * s * 2 := by rw [hfactor]; ring
  have hroot : 0 < Real.sqrt 2 := by positivity
  have hroot2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc2 : 1 ≤ 2 * c ^ 2 := by
    nlinarith only [hnorm, mul_nonneg (sub_nonneg.mpr hcs) (show 0 ≤ c + s by positivity)]
  have hcroot : 1 ≤ c * Real.sqrt 2 := by
    by_contra! h
    have hpos : 0 ≤ c * Real.sqrt 2 := mul_nonneg hc.le hroot.le
    have hbad : (c * Real.sqrt 2) ^ 2 < 1 ^ 2 := by gcongr
    rw [mul_pow, hroot2] at hbad
    linarith
  have hc_le : c ≤ 1 := by nlinarith only [hnorm, sq_nonneg s, sq_nonneg (c - 1)]
  have hcw : 1 ≤ c * (c + s) := by
    nlinarith only [hnorm, mul_nonneg hs.le (sub_nonneg.mpr hcs)]
  have hinv : 1 / c ≤ Real.sqrt 2 := (div_le_iff₀ hc).mpr (by linarith)
  have hinv1 : 1 ≤ 1 / c := (le_div_iff₀ hc).mpr (by simpa)
  have hw : 1 / c ≤ c + s := (div_le_iff₀ hc).mpr (by linarith)
  have hP : parallel ≤ 1 / c := (le_div_iff₀ hc).mpr (by linarith)
  have hterm : 2 / (1 + c + s) ≤ 2 / (1 + 1 / c) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hmono : 1 / c + 2 / (1 + 1 / c) ≤ Real.sqrt 2 + 2 / (1 + Real.sqrt 2) := by
    have hinvden : 0 < 1 + 1 / c := by linarith
    have hrootden : 0 < 1 + Real.sqrt 2 := by positivity
    have hprod : 2 ≤ (1 + 1 / c) * (1 + Real.sqrt 2) := by
      have hroot1 : 1 ≤ Real.sqrt 2 := hinv1.trans hinv
      nlinarith only [hinv1, hroot1, mul_nonneg
        (show 0 ≤ 1 / c - 1 by linarith) (show 0 ≤ Real.sqrt 2 - 1 by linarith)]
    have hdiff : 0 ≤ ((1 + 1 / c) * (1 + Real.sqrt 2) - 2) *
        (Real.sqrt 2 - 1 / c) := mul_nonneg (sub_nonneg.mpr hprod) (sub_nonneg.mpr hinv)
    apply le_of_mul_le_mul_right _ (mul_pos hinvden hrootden)
    calc
      (1 / c + 2 / (1 + 1 / c)) * ((1 + 1 / c) * (1 + Real.sqrt 2)) =
          1 / c * ((1 + 1 / c) * (1 + Real.sqrt 2)) + 2 * (1 + Real.sqrt 2) := by
            field_simp
      _ ≤ Real.sqrt 2 * ((1 + 1 / c) * (1 + Real.sqrt 2)) + 2 * (1 + 1 / c) := by
          nlinarith only [hdiff]
      _ = (Real.sqrt 2 + 2 / (1 + Real.sqrt 2)) * ((1 + 1 / c) * (1 + Real.sqrt 2)) := by
          field_simp
  have hclosed : 2 / (1 + Real.sqrt 2) = 2 * (Real.sqrt 2 - 1) := by
    apply (div_eq_iff (show 1 + Real.sqrt 2 ≠ 0 by positivity)).mpr
    nlinarith only [hroot2]
  rw [hclosed] at hmono
  linarith only [hT, hP, hterm, hmono]

#print axioms SquareCover.adjacentGridpoints_exclude_parallel
#print axioms SquareCover.twoGridpointWeight

theorem SquareCover.rotateAxes {a b c s x y : ℝ}
    (hp : insideUnit37327 a b c s x y) :
    insideUnit37327 b (-a) c s y (-x) := by
  unfold insideUnit37327 at *
  have h₁ : c * (y - b) + s * (-x - -a) = c * (y - b) - s * (x - a) := by ring
  have h₂ : c * (-x - -a) - s * (y - b) = -(c * (x - a) + s * (y - b)) := by ring
  rw [h₁, h₂, abs_neg]
  exact ⟨hp.2, hp.1⟩

theorem SquareCover.throughTwoAdjacentGridpoints {a b c s left right y h₀ h₁ l₀ l₁ r₀ r₁ : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : s ≤ c)
    (hnorm : c ^ 2 + s ^ 2 = 1) (hgap : 1 < right - left)
    (hl : insideUnit37327 a b c s left y)
    (hr : insideUnit37327 a b c s right y)
    (hh₀ : insideUnit37327 a b c s h₀ y)
    (hh₁ : insideUnit37327 a b c s h₁ y)
    (hl₀ : insideUnit37327 a b c s left l₀)
    (hl₁ : insideUnit37327 a b c s left l₁)
    (hr₀ : insideUnit37327 a b c s right r₀)
    (hr₁ : insideUnit37327 a b c s right r₁) :
    (h₁ - h₀) + ((l₁ - l₀) + (r₁ - r₀)) ≤ 3 * Real.sqrt 2 - 2 * (right - left) := by
  have hc' : 0 < c := by
    by_contra! h
    have hc0 : c = 0 := le_antisymm h hc
    rw [hc0] at hcs
    have hs0' : s = 0 := le_antisymm hcs hs
    norm_num [hc0, hs0'] at hnorm
  have hs' : 0 < s := by
    by_contra! h
    have hs0 : s = 0 := le_antisymm h hs
    have hc1 : c = 1 := by nlinarith only [hnorm, hs0, hc, sq_nonneg (c - 1)]
    have hcap := SquareCover.horizontalChord_cap hl hr
    rw [hc1, one_mul] at hcap
    linarith
  have htrans := SquareCover.twoHorizontalChords hc hs hnorm
    (SquareCover.rotateAxes hr₀) (SquareCover.rotateAxes hr₁)
    (SquareCover.rotateAxes hl₀) (SquareCover.rotateAxes hl₁)
  have htrans' : c * s * ((l₁ - l₀) + (r₁ - r₀)) ≤ c + s - (right - left) := by
    nlinarith only [htrans]
  exact SquareCover.twoGridpointWeight hc' hs' hcs hnorm hgap.le
    (SquareCover.horizontalChord_cap hh₀ hh₁) htrans'

#print axioms SquareCover.throughTwoAdjacentGridpoints
