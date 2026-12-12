# Boolean reachability in the charged literal graph guard

The `runReflexive` entry reads the original literal graph frame and
uses the supplied binary factor and multiplier. It follows the same
parser, dimension and original-weight tests as the charged quadratic
guard. It retains the original rational distance threshold and uses
addressed Boolean reflexive closure to compute light-graph reachability.
Each Boolean row uses a separate addressed trie. The modeled bank read
and the addressed lookup within the selected row both enter the ledger.
Lean proves the closure result and a polynomial budget in the dimension.
For dimensions at least two, this budget is bounded by the original
flat-trie closure budget.

Lean proves equality of the complete optional decision for every
source bit list. Malformed frames produce `none`; a parsed graph that
fails the guard produces `some false`. The new budget uses the Boolean
closure cost and includes parsing and the other reached checks.

The native fixture exercises both refusal outcomes and accepts the
literal 42-vertex frame with a 41-arc path of original weight one, at
factor one and multiplier 82. It checks the returned charges against
the corresponding allowance. The result is a guard decision at a
supplied factor. The existing constructor agreement applies when the
factor equals the original universal factor. Factor computation,
cut synthesis and complete addressed-machine bit time remain separate.
