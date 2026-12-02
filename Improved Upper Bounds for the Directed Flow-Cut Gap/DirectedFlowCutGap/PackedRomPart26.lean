import DirectedFlowCutGap.PackedRomSegments

namespace DirectedFlowCutGap.LiteralRomSegments

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def packed13312 : Segment 13312 64 where
  digits :=
    [.d35, .d35, .d35, .d35, .d35, .d35, .d35, .d35, .d35, .d35, .d35, .d35, .d35, .d35, .d58, .d47, .d63, .d63, .d43, .d55,
      .d63, .d21, .d21, .d55, .d46, .d12, .d00, .d00, .d00, .d03, .d42, .d62, .d47, .d46, .d47, .d31, .d55, .d21, .d23, .d30,
      .d58, .d24, .d26, .d47, .d42, .d43, .d47, .d20, .d54, .d61, .d31, .d21, .d23, .d30, .d08, .d43, .d47, .d42, .d43, .d47,
      .d29, .d29, .d23, .d29, .d53, .d59, .d59, .d58, .d42, .d59, .d55, .d06, .d00, .d00, .d00, .d00, .d00, .d00, .d00, .d00,
      .d00, .d00, .d00, .d00, .d00, .d00, .d00, .d01, .d53, .d61, .d53, .d21, .d55, .d46, .d59, .d58, .d43, .d47, .d29, .d21,
      .d29, .d61, .d61, .d21, .d55, .d38, .d61, .d63, .d31, .d21, .d29, .d56, .d30, .d59, .d62, .d42, .d59, .d53, .d23, .d61,
      .d21, .d55, .d42, .d47, .d58, .d43, .d47, .d31, .d53, .d29, .d23, .d30, .d27, .d47, .d23, .d61, .d21, .d55, .d40, .d54,
      .d41, .d61, .d63, .d21, .d29, .d59, .d43, .d62, .d42, .d43, .d47, .d21, .d63, .d53, .d23, .d30, .d49, .d62, .d47, .d58,
      .d43, .d47, .d31, .d53, .d29, .d23, .d30, .d63, .d42, .d58, .d46, .d61, .d55, .d63, .d21, .d29, .d59, .d43, .d58, .d46,
      .d46, .d59, .d23, .d63, .d53, .d23, .d30, .d58, .d03, .d63, .d62, .d42, .d59, .d53, .d28, .d31, .d23, .d61, .d21, .d55]
  crumb := [true, false]
  digitCount := 200
  crumbCount := 2
  digits_size := rfl
  crumb_size := rfl
  verified := by
    intro suffix
    rfl

def packed13376 : Segment 13376 8 where
  digits :=
    [.d00, .d00, .d00, .d00, .d58, .d46, .d62, .d42, .d59, .d55, .d61, .d23, .d21, .d55, .d44]
  crumb := [false, false]
  digitCount := 15
  crumbCount := 2
  digits_size := rfl
  crumb_size := rfl
  verified := by
    intro suffix
    rfl

end DirectedFlowCutGap.LiteralRomSegments
