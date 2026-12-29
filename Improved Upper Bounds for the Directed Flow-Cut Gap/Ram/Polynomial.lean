import Ram.Total
namespace Directed.Ram
open Serial

def slope (n : ℕ) := 261*n^13 + 2309*n^12 + 9088*n^11 + 20346*n^10 + 29480*n^9 + 28386*n^8 + 17843*n^7 + 7234*n^6 + 2021*n^5 + 710*n^4 + 552*n^3 + 292*n^2 + 146*n + 114
def base (n : ℕ) := 62*n^2 + 91*n + 109

set_option maxHeartbeats 2400000 in
theorem expanded (n C : ℕ) : ceiling n C = base n + (C+1)*slope n := by
  unfold ceiling total front trialFee startFee initFee finalFee winStep diffFee
    stepFee drawFee loopFee markFee contestFee reportFee prepFee voteFee panelFee
    scoreFee distFee layerFee setupFee overhead jobExtra searchFee pathTable probeFee
    editFee sweepFee cellFee squareFee familyRead sortFee stageFee numeric probes
    jobFee stride pathRate pathPrice layerPrice width cost gateCost rate tapeBound slope base
  ring
end Directed.Ram
