#!/usr/bin/env bash
set -euo pipefail

# Replay each module in a fresh process from the repository root after lake build.
# Local runs default to one worker to limit peak memory.
paper_source_dirs=(
  "A Trivial Yet Optimal Solution to Vertex Fault Tolerant Spanners"
  "New Results on Linear Size Distance Preservers"
  "An Alternate Proof of Near-Optimal Light Spanners"
  "Unconditional Lower Bounds for Degree Fault Tolerant Spanners"
  "Improved Online Reachability Preservers"
)
paper_libraries=(VFTSpanners LinearDistancePreservers LightSpanners DegreeFaultSpanners OnlineReachabilityPreservers)
list_modules() {
  for i in "${!paper_libraries[@]}"; do
    paper_source_dir="${paper_source_dirs[$i]}"
    for source in "$paper_source_dir/${paper_libraries[$i]}"/*.lean; do
      module="${source#"$paper_source_dir"/}"
      module="${module%.lean}"
      module="${module//\//.}"
      printf '%s\0' "$module"
    done
  done
}

list_modules | lake env xargs -0 -P "${KERNEL_CHECK_JOBS:-1}" -n 1 leanchecker -v
