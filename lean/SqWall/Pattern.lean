import SqCheck.Tables
/-! The table of a pattern from its certificate file. As in `SqCheck.Tables`, nothing about this file has to be trusted or proved. -/
namespace SqCover

/-- the table for `K` from a certificate file `COVER L 24 sc …`: blocks `B a b` for the classes `b ≤ a ≤ L` with 576 area densities and the densities on
the lines `x = 24 a` and `y = 24 b`. The class of a row or column of unit cells is its distance to the closer wall, at most `L`. -/
def ofPattern (L K : Nat) (s : String) : Tab :=
  let d := digits s
  let sc := d.getD 2 0
  let n := 24 * K
  let base (a b : Nat) := 3 + 626 * (a * (a + 1) / 2 + b) + 2
  let area (a b u v : Nat) := if b ≤ a then d.getD (base a b + 24 * u + v) 0 else d.getD (base b a + 24 * v + u) 0
  let line (a b v : Nat) := if b ≤ a then d.getD (base a b + 576 + v) 0 else d.getD (base b a + 600 + v) 0
  let cl (i : Nat) := min (min (i / 24) (K - 1 - i / 24)) L
  let off (i : Nat) := if i / 24 ≤ K - 1 - i / 24 then i % 24 else 23 - i % 24
  let c (i : Nat) := min (i - OFF) (n - 1)   -- shifted cell to cell, clamped
  let out (i : Nat) := decide (i < OFF ∨ n + OFF ≤ i)
  mkTab K sc (n + 2 * OFF)
    (fun i k => let v := area (cl (c i)) (cl (c k)) (off (c i)) (off (c k)); if out i || out k then max v (2 * sc) else v)
    (fun I k => if I = 0 ∨ K ≤ I then 0 else if out k then 24 * sc else 24 * line (min (min I (K - I)) L) (cl (c k)) (off (c k)))
end SqCover
