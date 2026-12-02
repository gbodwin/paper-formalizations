#!/usr/bin/env bash
set -euo pipefail

test "$(uname -s)/$(uname -m)" = Linux/x86_64
scratch=$(mktemp -d "${RUNNER_TEMP:-/tmp}/flow-elan.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

asset=elan-x86_64-unknown-linux-gnu.tar.gz
digest=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4
url="https://github.com/leanprover/elan/releases/download/v4.5.0/$asset"
# A unique query avoids reusing an expired signed release redirect.
curl --fail --silent --show-error --location --retry 3 --retry-all-errors \
  --retry-max-time 90 --connect-timeout 10 --max-time 30 --proto '=https' \
  --output "$scratch/$asset" "$url?flow_ci=${scratch##*.}"
printf '%s  %s\n' "$digest" "$scratch/$asset" | sha256sum --check
tar -xzf "$scratch/$asset" -O elan-init > "$scratch/elan-init"
chmod 0700 "$scratch/elan-init"
"$scratch/elan-init" -y --no-modify-path --default-toolchain none

elan_bin="${ELAN_HOME:-$HOME/.elan}/bin"
"$elan_bin/elan" --version
"$elan_bin/lean" --version
"$elan_bin/lake" --version
printf '%s\n' "$elan_bin" >> "$GITHUB_PATH"
