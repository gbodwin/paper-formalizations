import LeanChecker
#eval do
  for m in #[`SubsetFT.Validation, `SubsetFT.Sourcewise, `SubsetFT.Layers, `SubsetFT.Remarks, `SubsetFT.Halving, `SubsetFT.Ordered, `SubsetFT] do
    replayFromImports m
    IO.println s!"Replay PASS {m}"
