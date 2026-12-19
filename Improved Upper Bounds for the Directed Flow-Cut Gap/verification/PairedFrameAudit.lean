import DirectedFlowCutGap.PairedFrameEmpty
import DirectedFlowCutGap.PairedFrameOriginal
open DirectedFlowCutGap
#print axioms MeasuredPairedOutputCodec.vertex_fields
#print axioms MeasuredPairedOutputCodec.edge_fields
#print axioms PairedFrameMachine.bit_run
#print axioms PairedFrameMachine.step_bound
#print axioms PairedFrameStream.terminal
#print axioms PairedFrameStream.correct
#print axioms PairedFrameCodec.vertex_exact
#print axioms PairedFrameCodec.edge_exact
#check PairedFrameCodec.vertex_exact
#check PairedFrameCodec.edge_exact
#print axioms PairedFrameAddressed.dispatch_spec
#print axioms PairedFrameAddressed.polynomial
#print axioms PairedFrameAddressed.both
#print axioms PairedFrameWrite.both
#check PairedFrameWrite.both
#print axioms PairedFrameEmpty.empty_rejected
#print axioms PairedFrameComposition.both
#print axioms PairedFrameOriginal.paired
#print axioms PairedFrameOriginal.decoded
#check PairedFrameOriginal.paired
