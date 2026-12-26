import SqWall.Pattern
/-! The certificate for all `K ≥ 42` with `c = 10`: a pattern for the unit cells of the classes 0, …, 20, and the table that it gives for `K = 43`.
SHA-256 of the file: 5d8715da2370523c9ffd3e182eab8e1056c423e2db677f8c352f823cb1de6794 -/
namespace SqCover
def cert43 : String := include_str ".." / ".." / "certificates" / "cover_c10.txt"
def T43 : Tab := ofPattern 20 43 cert43
end SqCover
