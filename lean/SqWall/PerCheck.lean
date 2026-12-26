import SqCheck.Checker
/-! Tests of the pattern that is periodic along the walls. The pattern consists of `L` rows of unit cells next to every wall; behind them the density is 1. `T` is its
table for `K = 2 L + 3`. The shifted cells `24 L + 48, …, 24 L + 59` belong to the three central columns of unit cells. -/
namespace SqCover

/-- density of the pattern in column `i` and row `k`: the columns of the central unit cell, continued with period 24. Its first column is `24 (L + 1) + 48 = 12 K + 36`. -/
def pgN (T : Tab) (k i : Nat) : Nat := at' T.g T.s (12 * T.K + 36 + i % 24) k
/-- the same for the line `y = 24 j` -/
def plN (T : Tab) (j i : Nat) : Nat := at' T.ld T.s j (12 * T.K + 36 + i % 24)
/-- density of the vertical lines -/
def pvN (T : Tab) (k : Nat) : Nat := at' T.ld T.s ((T.K - 1) / 2) k
def sum12 (f : Nat → Nat) : Nat := ((List.range 24).map f).sum
/-- mass of one period of row `k` -/
def prN (T : Tab) (k : Nat) : Nat := sum12 (pgN T k)
/-- twice the first moment of row `k` over the period that begins with cell `u` -/
def muN (T : Tab) (k u : Nat) : Nat := sum12 fun m => (2 * m + 1) * pgN T k (u + m)
/-- contribution of the vertical lines at a grid point -/
def vnodeN (a b u : Nat) : Int := if u % 24 = 0 then -(24 * (a : Int)) else (24 - ((u % 24 : Nat) : Int)) * ((b : Int) - a)
/-- twice the first order term at a grid point -/
def nodeN (T : Tab) (j u : Nat) : Int :=
  (muN T (24 * j + 72) u : Int) - muN T (24 * j + 48) u + 2 * vnodeN (pvN T (24 * j + 48)) (pvN T (24 * j + 72)) u

/-- constants for `rowOK`: twice the smallest first order term, the smallest drop of the horizontal lines, and maxima -/
def rowNum (T : Tab) (j : Nat) : Int × Nat × Nat × Nat × Nat :=
  let us := List.range 24
  let mx (f : Nat → Nat) := us.foldl (fun a u => max a (f u)) 0
  let s (u : Nat) : Int := plN T (j + 1) u
  let κ := us.foldl (fun a u => min a (min (nodeN T j u - 24 * s u) (nodeN T j (u + 1) - max (24 * s u) (max (24 * s (u + 1)) (48 * s u - 24 * s (u + 1)))))) (2 ^ 60)
  let sh := mx (plN T (j + 1))
  let σ := if j = 0 then prN T (24 * j + 71) + pvN T (24 * j + 71) + 12 * sh else us.foldl (fun a u => min a (plN T j u - plN T (j + 1) u)) (2 ^ 60)
  (κ, σ, mx (pgN T (24 * j + 48)), mx (pgN T (24 * j + 72)), sh)

/-- the conditions for the squares close to the line `y = 24 j` with slope at most `1 / M` -/
def rowOK (T : Tab) (M j : Nat) : Bool :=
  let (κ, σ, bh, bh', sh) := rowNum T j
  576 * T.sc ≤ sum12 (fun k => prN T (24 * j + 48 + k)) + sum12 (fun k => pvN T (24 * j + 48 + k)) + sum12 (plN T (j + 1)) &&
  prN T (24 * j + 48) + pvN T (24 * j + 48) ≤ prN T (24 * j + 72) + pvN T (24 * j + 72) &&
  ((List.range 24).all fun u =>
    pgN T (24 * j + 48) u ≤ bh && pgN T (24 * j + 72) u ≤ bh' && plN T (j + 1) u ≤ sh && (j = 0 || plN T (j + 1) u + σ ≤ plN T j u) &&
    κ + 24 * plN T (j + 1) u ≤ nodeN T j u && κ + 24 * plN T (j + 1) u ≤ nodeN T j (u + 1) && κ + 24 * plN T (j + 1) (u + 1) ≤ nodeN T j (u + 1) &&
    κ + 48 * plN T (j + 1) u - 24 * plN T (j + 1) (u + 1) ≤ nodeN T j (u + 1)) &&
  2 * (12 * ((prN T (24 * j + 71) : Int) + pvN T (24 * j + 71)) + 576 * bh + 576 * pvN T (24 * j + 48) + 289 * sh + bh' + pvN T (24 * j + 72)) ≤ M * κ &&
  prN T (24 * j + 71) + pvN T (24 * j + 71) + 12 * sh ≤ M * σ

/-- the pattern as a lower bound of the table, drops across the lines `y = 24 j` -/
def perOK (T : Tab) (L : Nat) : Bool :=
  1 ≤ L && T.K = 2 * L + 3 && T.s = 48 * L + 168 &&
  ((List.range 51).all fun i => (List.range (24 * L + 74)).all fun k => pgN T k (24 * L + 47 + i) ≤ at' T.g T.s (24 * L + 47 + i) k) &&
  ((List.range (L + 1)).all fun j => (List.range 51).all fun i => plN T j (24 * L + 47 + i) ≤ at' T.ld T.s j (24 * L + 47 + i)) &&
  ((List.range 3).all fun I => (List.range (24 * L + 74)).all fun k => pvN T k ≤ at' T.ld T.s (L + I) k) &&
  ((List.range (L + 1)).all fun j => (List.range 24).all fun i => pgN T (24 * j + 48) i ≤ pgN T (24 * j + 47) i) &&
  ((List.range (L + 1)).all fun j => pvN T (24 * j + 48) ≤ pvN T (24 * j + 47))

/-- periodicity and symmetry of the central columns, and density at least 1 in the centre; used for the passage to larger containers -/
def midOK (T : Tab) (L : Nat) : Bool :=
  1 ≤ L &&
  ((List.range (24 * L + 120)).all fun k =>
    ((List.range 72).all fun i => at' T.g T.s (24 * L + 48 + i) k = at' T.g T.s (24 * L + 48 + i % 24) k) &&
    ((List.range 24).all fun u => at' T.g T.s (24 * L + 48 + (23 - u)) k = at' T.g T.s (24 * L + 48 + u) k) &&
    (k < 48 || at' T.g T.s (24 * L + 48) k ≤ at' T.g T.s (24 * L + 47) k) &&
    ((List.range 4).all fun I => at' T.ld T.s (L + I) k = at' T.ld T.s L k)) &&
  ((List.range (L + 1)).all fun I =>
    ((List.range 72).all fun k => at' T.ld T.s I (24 * L + 48 + k) = at' T.ld T.s I (24 * L + 48 + k % 24)) &&
    ((List.range 24).all fun u => at' T.ld T.s I (24 * L + 48 + (23 - u)) = at' T.ld T.s I (24 * L + 48 + u)) && at' T.ld T.s I (24 * L + 48) ≤ at' T.ld T.s I (24 * L + 47)) &&
  ((List.range 25).all fun i => (List.range 25).all fun k => T.sc ≤ at' T.g T.s (24 * L + 47 + i) (24 * L + 47 + k))

/-- the total mass of the container of side `K = 2 L + x` is a polynomial in `x`; it is less than `K² - c` -/
def totOK (T : Tab) (L c : Nat) : Bool :=
  let sum (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum
  let g (i k : Nat) : Nat := at' T.g T.s i k
  let A (J : Nat) : Nat := sum (24 * L) fun q => at' T.ld T.s J (48 + q)
  let B (J : Nat) : Nat := sum 24 fun v => at' T.ld T.s J (24 * L + 48 + v)
  c ≤ 4 * L ^ 2 &&
  4 * sum (24 * L) (fun p => sum (24 * L) fun q => g (48 + p) (48 + q)) + 8 * sum (L - 1) (fun J => A (J + 1)) + 4 * A L < (4 * L ^ 2 - c) * (576 * T.sc) &&
  2 * sum (24 * L) (fun p => sum 24 fun v => g (48 + p) (24 * L + 48 + v)) + 2 * sum 24 (fun u => sum (24 * L) fun q => g (24 * L + 48 + u) (48 + q)) + 4 * sum (L - 1) (fun J => B (J + 1)) + 4 * A L + 2 * B L
    ≤ 4 * L * (576 * T.sc) &&
  sum 24 (fun u => sum 24 fun v => g (24 * L + 48 + u) (24 * L + 48 + v)) + 2 * B L ≤ 576 * T.sc

end SqCover
