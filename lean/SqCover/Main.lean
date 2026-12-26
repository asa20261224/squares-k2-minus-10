import SqCover.Main43

/-! # `s(k² - 10) = k` for every integer `k ≥ 42`

`Packs n L` (in `SqCover.Packing`) says that `n` unit squares, rotated in any way and with disjoint interiors, fit in the square `[0,L]²`. -/
namespace SqCover

/-- **Main theorem.** For every integer `k ≥ 42` the smallest square into which `k² - 10` unit squares can be packed has side `k`. -/
theorem main (k : ℕ) (hk : 42 ≤ k) : IsLeast {L : ℝ | Packs (k ^ 2 - 10) L} k := s_large_10 hk

/-- a packing of `n` squares contains one of `m ≤ n` squares -/
theorem Packs.mono {m n : ℕ} (h : m ≤ n) {L : ℝ} : Packs n L → Packs m L := by
  rintro ⟨c, θ, h1, h2⟩
  exact ⟨fun i => c (Fin.castLE h i), fun i => θ (Fin.castLE h i), fun i => h1 _, fun i j hij => h2 _ _ (fun e => hij (Fin.castLE_injective h e))⟩

/-- the same for all `n` from `k² - 10` to `k²` -/
theorem main_range {k n : ℕ} (hk : 42 ≤ k) (h1 : k ^ 2 - 10 ≤ n) (h2 : n ≤ k ^ 2) : IsLeast {L : ℝ | Packs n L} k :=
  ⟨packs_grid h2, fun _ hL => (main k hk).2 (Packs.mono h1 hL)⟩

/-- `s(n)`: the infimum of the sides of the squares into which `n` unit squares can be packed -/
noncomputable def side (n : ℕ) : ℝ := sInf {L : ℝ | Packs n L}

theorem side_eq {k n : ℕ} (hk : 42 ≤ k) (h1 : k ^ 2 - 10 ≤ n) (h2 : n ≤ k ^ 2) : side n = k := (main_range hk h1 h2).csInf_eq
end SqCover
