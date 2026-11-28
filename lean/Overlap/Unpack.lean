import Overlap.Tree

namespace Overlap.Tree

/-- Split low-first fixed-width digits in half at each level. Neither this decoder nor its
caller has to be trusted: digit count, largest digit, and repacking are checked by the kernel. -/
def unpack (bits : Nat) : Nat → Nat → Nat → Tree
  | 0, _, x => .leaf x
  | fuel + 1, n, x =>
    if n ≤ 1 then .leaf x else
      let l := n / 2
      let k := bits * l
      .node (unpack bits fuel l (x % (1 <<< k))) (unpack bits fuel (n-l) (x >>> k))

/-- A block of 2^k identical leaves needs just its value and the depth. -/
def fill (x : Nat) : Nat → Tree
  | 0 => .leaf x
  | k+1 => .node (fill x k) (fill x k)

end Overlap.Tree
