# Compiled sample descent and readback

The compiled traversal descends through successful samples while tracking the next unused key and the accumulated work. It then reads reached keys in reverse order and restores the selection. Lean proves equality with the earlier traversal's complete optional storage response, including the final heap and recorded work.

The equality covers an exhausted sample and a failed row, save, or load. The existing shared-storage executable fixture checks two completed samples, exact tape and fees, and first- and second-sample exhaustion. Cursor arithmetic and key encoding still run through Lean control, and other callbacks can use their existing control stacks.
