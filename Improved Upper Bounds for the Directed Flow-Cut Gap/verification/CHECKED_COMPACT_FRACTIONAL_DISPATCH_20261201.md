# Checked heap compaction for fractional dispatch

The dispatcher keeps a finite array of heap cells. The collector proposes an
array, updated registers and saved frames, and an address map to the previous
heap. The check reads every proposed cell and verifies its tag and pair fields
against that map. It also verifies the four active registers and each saved
frame. A rejected proposal reuses the previous state.

Lean proves preservation of every instruction, literal event, and the unread
source through a checked relocation. The empty-heap proof allows calls and
returns before the first allocation. The canonical theorem starts at the actual
entry instruction, preserves the ordered source requests, and reaches the
reference output within the existing instruction bound. The terminal reader
recovers every field of the plan, including the ordered fractional cover rows.
The compiler uses an indexed vector of the same instructions.

Both public entries start at the original binary graph encoding. They keep the
existing source parser, original edge line preparation, and paired rounding
and price selection. Lean proves equality of the complete optional result,
including the unread random tape, for every source and tape. In particular,
the fair-tape laws transfer on successfully parsed inputs with their original
budgets. Cut validity and the price guarantee continue to use the original
feasibility, tape and exponent hypotheses.

The allowance attached to the fractional phase bounds the canonical instruction
count. Collector and decoder resource bounds and bit time for the full original
solver remain separate obligations. The heap-compaction proof preserves output
even when a proposed layout fails its check.

`CheckedCompactionWiresSmoke` runs a call and return through compaction, checks
the exact source and emission events, and tests a valid and a damaged address
map. It also checks empty original inputs and literal parser rejection for both
formats. The optional `positive-edge` argument runs the original two-vertex
edge fixture and checks its complete mask and four-bit suffix.
