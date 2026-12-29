#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d "$PWD/.replay.XXXXXXXX")
echo "Independent output directory $tmp"
lean --version
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.0"
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx|ofReduceBool)\b' SubsetFT.lean SubsetFT/*.lean; then
  echo 'Review prohibited token' >&2
  exit 1
fi
echo 'Source placeholder scan PASS'
mkdir -p "$tmp/SubsetFT"
export LEAN_PATH="$tmp"
previous=(Basic Metric Tree Repair Geometry Single Ties Hit Short Landmarks Dag Bound Branch Store Undirected Comb Lower Checks Ends Windows Forced OneLog Rectangle Rate Decide Compute DistanceReview Traffic Service Trim Cohort Partition Balance Cyclic Weighted ArcSearch Outside Distant Level Middle Zone LocalPack SharpBound SinglePair Escape District Outer Confined Neighborhood Sharing Classes Sixth Many MultiTarget)
new=(Segment Spine Tail LocalHub LocalBatch Regional Block LocalClaims InsideLong Reentry Prepaid PathCompletion Codec OrderGrid Grid ForcedGrid DirectedTransfer Arms ArmWalk NoShortcut Padding RectangleInput Allocation Conditional Scope)
previous+=("${new[@]}")
new=(Isolation Consistency Unions Asymptotic Crossing Offshoot Detour ShortBlock Multiplicity Incidence Heavy Decomposition Separator Auxiliary AuxCount Boundary Selected Assembly Exhaustive VertexWindows Reduction)
previous+=("${new[@]}")
new=(Slope SlopePath SlopeForce SlopeBound OrderFree Repair32 Repair33 Signed Repair34 LongEscape Sampling RawBound ExactConnector DagSix)
previous+=("${new[@]}")
new=(Bernoulli Expected SampledUnion Charged LongUnion SampleBank Sampled29 RouteWindows WindowMass ConditionalSize Sandwich Random16 Assembly15 Paper14)
previous+=("${new[@]}")
new=(Uniform Decay Exceptions Spacing RandomSplits Random33 IsolatedEnds ChosenHubs ChosenPairs SampleRate RouteTable RandomRectangle Overlap Disjoint)
previous+=("${new[@]}")
new=(LastMark TerminalFaults SuffixUnion SuffixCore OneEnd FlipSelection SmallSide Oriented Paper23 DenseCore OrientationGap)
previous+=("${new[@]}")
new=(BlockPrice OneCut CutGroups FaultBands ChargeSum TwoBills FitBands UnitRanks EndRecord ListedEnds RecordedBlock PaperBlock ChosenTree ProjectionOrder GroupBoundary ExactGroups PrintedBands)
previous+=("${new[@]}")
new=(OutModel OutBypass BypassCost OutDraw OutFailure LastOutside TreeConnector)
previous+=("${new[@]}")
new=(ArmInput ArmTie ArmExtraction)
previous+=("${new[@]}")
new=(OmittedLeaf EmptySuffix BranchFault CoreFailure CoreRepair LeafParameters MissingTrees)
previous+=("${new[@]}")
new=(SpokeModel SpokeBudget SpokePath SpokeTree SpokeCount OrdinarySpokes)
previous+=("${new[@]}")
new=(IntactUnion BypassGraph LiteralBypass OffPathLoss IntactPatch OmittedIntact)
previous+=("${new[@]}")
new=(Central CentralCount ListLeftovers BareFailure)
previous+=("${new[@]}")
new=(ArcIdentity HeadCount EntryPrice ForcedEntry SourceCollision ExactExpansion ExactCompression)
previous+=("${new[@]}")
new=(Validation Sourcewise Layers Remarks Halving Ordered)
modules=("${previous[@]}" "${new[@]}")
files=(SubsetFT/*.lean)
test "${#modules[@]}" -eq "${#files[@]}"
sha256sum --quiet -c verification/v19.sha256
echo "PASS 210 previous implementation modules and pin"
if [[ "${1:-}" == "--delta" ]]; then
  from=${2:-.lake/build/lib/lean}
  echo "Using unchanged baseline modules from $from"
  for file in "${previous[@]}"; do
    cp "$from/SubsetFT/$file.olean" "$tmp/SubsetFT/"
  done
  modules=("${new[@]}")
fi
for file in "${modules[@]}"; do
  lean -DwarningAsError=true -DautoImplicit=false -o "$tmp/SubsetFT/$file.olean" "SubsetFT/$file.lean"
  echo "Strict build PASS SubsetFT.$file"
done
lean -DwarningAsError=true -DautoImplicit=false -o "$tmp/SubsetFT.olean" SubsetFT.lean
echo 'Strict build PASS SubsetFT'
lean -DwarningAsError=true verification/Audit.lean
lean -DwarningAsError=true verification/Dependencies.lean
if [[ "${1:-}" == "--delta" ]]; then
  lean -DwarningAsError=true verification/Delta.lean
else
lean -DwarningAsError=true verification/Replay.lean
lean -DwarningAsError=true verification/Run.lean
lean -DwarningAsError=true verification/Cases.lean
python3 verification/compare.py
lean -DwarningAsError=true verification/Cycles.lean
python3 verification/compare_cycles.py
lean -DwarningAsError=true verification/PairCases.lean
python3 verification/compare_pair.py
lean -DwarningAsError=true verification/ManyCases.lean
python3 verification/compare_many.py
sha256sum -c verification/v4.sha256
sha256sum -c verification/v3.sha256
sha256sum -c verification/v2.sha256
fi
if [[ "${1:-}" != "--delta" ]]; then python3 verification/gadgets.py; fi
sha256sum SubsetFT.lean SubsetFT/*.lean lean-toolchain lake* verify.sh verification/*.lean verification/*.py

python3 verification/crosswalk.py
bash verification/approved.sh "$tmp"
