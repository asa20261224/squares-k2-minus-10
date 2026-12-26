import SqCover.LargeTheorem
/-! The main theorem for all `K ≥ 2 L + 2` once more, with the searches cell by cell, so that they can be spread over many modules. -/
namespace SqCover

theorem checkRow_of_cells {T : Tab} {R : Rule} {n J m : ℕ} (hm : T.K / 2 + 1 = m) (h : ∀ J' < m, checkCell T R n J J' = true) : checkRow T R n J = true := by
  subst hm
  simp only [checkRow, List.all_eq_true, List.mem_range]
  exact h

/-- one module proves the cells `J' ∈ [a, a + k)` -/
theorem cell_of_part {T : Tab} {R : Rule} {n J a k : ℕ} (h : ((List.range' a k).all fun J' => checkCell T R n J J') = true) {J' : ℕ} (h0 : a ≤ J') (h1 : J' < a + k) :
    checkCell T R n J J' = true := by
  rw [List.all_eq_true] at h
  exact h J' (List.mem_range'_1.2 ⟨h0, h1⟩)

theorem isLeast_large_cells {T : Tab} {L c M tP m : ℕ} (hL : 1 ≤ L) (M0 : 0 < M) (tP0 : 1100 * tP ≤ 2 ^ 24) (tP1 : M * tP ≤ 2 ^ 24)
    (h1 : tabOK T = true) (h2 : linOK T = true) (h3 : perOK T L = true) (h4 : midOK T L = true) (h5 : totOK T L c = true)
    (h6 : ∀ j < L, rowOK T M j = true) (h7 : ∀ J < L + 2, ∀ J' < L + 2, checkCell T (ruleP L tP) m J J' = true) {K : ℕ} (hK : 2 * L + 2 ≤ K) :
    IsLeast {S : ℝ | Packs (K ^ 2 - c) S} K := by
  have P := perOK_sound h3
  exact isLeast_large hL M0 tP0 tP1 h1 h2 h3 h4 h5 h6 (fun J hJ => checkRow_of_cells (m := L + 2) (by rw [P.K]; omega) (h7 J hJ)) hK
end SqCover
