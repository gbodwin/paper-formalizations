# The serialized checked instruction table

The bit codec represents all nine opcodes, registers, recipes and valid
labels. Lean proves that reading a written instruction returns the exact
instruction and unread suffix. On arbitrary bits, including invalid tags,
truncation and overlong addresses, the reader's charge is bounded in the
slot count and binary address width. The table loader preserves that
suffix and has a bound for every source.

The cached dispatcher decodes the canonical 13,384-record table before
running the same opcode semantics. Its complete run agrees with the
existing dispatcher and the recorded fee adds the decoding charge.
Both original-input variants use this dispatcher and preserve the
complete optional cut or witness and unread tape. Their polynomial bounds
measure recorded work in source length plus numerical confidence.

The [table fixture](InstructionRomSmoke.lean) exercises all opcodes,
four refused records, the complete table and a zero-fuel dispatch.
The [original-input fixture](OriginalInstructionRomSmoke.lean) runs both
empty graphs and checks the full unread tape. The cost model starts with
the fixed serialized program. It charges the load and dispatch but leaves
the host construction of that fixed source and the remaining outer
structural bit-time obligations open.
