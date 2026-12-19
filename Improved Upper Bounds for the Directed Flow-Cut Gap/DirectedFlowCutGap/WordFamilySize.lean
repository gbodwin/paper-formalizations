import DirectedFlowCutGap.BinaryArithmetic

/-! A common input size for both the raw field writer and family queries. -/
namespace DirectedFlowCutGap.StoredFamilyPolynomial
open BinaryArithmetic

def size (xs : List Bits) : ℕ := xs.length+(xs.map List.length).sum

end DirectedFlowCutGap.StoredFamilyPolynomial
