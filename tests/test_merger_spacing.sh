#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../tools/merger_spacing.sh"
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
export GITHUB_WORKSPACE=$fixture OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$fixture/clock"
export OMA_PUSH_GAP=0
fixture_now=1000000000
date() { printf '%s\n' "$fixture_now"; }

echo "$(( $(date +%s) - 92 ))" > "$OMA_WRITER_CLOCK"
writer_transport true
if writer_transport touch "$fixture/push"; then exit 1; fi
[[ ! -e $fixture/push ]]

echo "$(( $(date +%s) - 92 ))" > "$OMA_WRITER_CLOCK"
if writer_transport false; then exit 1; fi
read -r quiet_until < "$OMA_WRITER_CLOCK"
(( quiet_until >= $(date +%s) + 98 ))

echo "$(( $(date +%s) - 92 ))" > "$OMA_WRITER_CLOCK"
touch "$fixture/writer-block-main"
if writer_transport touch "$fixture/push"; then exit 1; fi
[[ ! -e $fixture/push ]]
rm "$fixture/writer-block-main"
echo "$(( $(date +%s) + 15 ))" > "$fixture/writer-next-push"
if writer_transport touch "$fixture/push"; then exit 1; fi
OMA_WRITER_RECONCILING=1 writer_transport touch "$fixture/push"
[[ -e $fixture/push ]]

mkdir -p "$fixture/base/.github"
printf '300\n' > "$fixture/base/.github/merger-push-gap"
rm "$fixture/writer-next-push" "$fixture/push"
echo "$((fixture_now - 299))" > "$OMA_WRITER_CLOCK"
if writer_transport touch "$fixture/push"; then exit 1; fi
[[ ! -e $fixture/push ]]
fixture_now=$((fixture_now + 1))
writer_transport touch "$fixture/push"
[[ -e $fixture/push ]]

fixture_now=$((fixture_now + 300))
if writer_transport false; then exit 1; fi
read -r quiet_until < "$OMA_WRITER_CLOCK"
(( quiet_until == fixture_now + 100 ))
fixture_now=$((quiet_until + 299))
if writer_pacing_ready; then exit 1; fi
fixture_now=$((fixture_now + 1))
writer_pacing_ready

printf '0\n' > "$fixture/base/.github/merger-push-gap"
echo "$((fixture_now - 90))" > "$OMA_WRITER_CLOCK"
if writer_pacing_ready; then exit 1; fi
fixture_now=$((fixture_now + 1))
writer_pacing_ready

# Compare identical 58-second transports. Only a clean ordinary-to-ordinary
# turn can reuse those 58 seconds. The authoritative end is shared by all.
timeout() { shift 3; "$@"; }  # timeout -k 3 90 command...
successful_push() { fixture_now=$((fixture_now + 58)); }
printf '180\n' > "$fixture/base/.github/merger-push-gap"
start=$fixture_now
echo 0 > "$OMA_WRITER_CLOCK"
OMA_ORDINARY_GROUP_TURN=1 writer_transport successful_push
end=$fixture_now
[[ $(cat "$OMA_WRITER_CLOCK") == "$end" && $(cat "$OMA_WRITER_CLOCK.ordinary") == "$start $end" ]]
[[ $(writer_gap_remaining "$end") == 180 ]]
[[ $(OMA_ORDINARY_GROUP_TURN=1 writer_gap_remaining "$end") == 122 ]]
fixture_now=$((start + 179))
if OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready; then exit 1; fi
fixture_now=$((start + 180))
OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready
if writer_pacing_ready; then exit 1; fi

# Dedicated reservations and recovery use the whole interval. A newly
# lowered configuration must still protect 91 seconds after the actual end.
for flag in writer-block-main writer-has-claims writer-next-push writer-publisher-ready; do
  echo 0 > "$fixture/$flag"
  if OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready; then exit 1; fi
  rm "$fixture/$flag"
done
control="$fixture/base/.github/merger-dedicated-writer"
for expiry in "$((fixture_now+1))" pr-188696 invalid; do
  echo "use 16 $expiry 32" > "$control"
  if OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready; then exit 1; fi
done
echo "use unknown $((start-1)) 32" > "$control"
if OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready; then exit 1; fi
echo "use 16 $((start-1)) 32" > "$control"
OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready
printf '100\n' > "$fixture/base/.github/merger-push-gap"
fixture_now=$((end + 90))
if OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready; then exit 1; fi
fixture_now=$((end + 91))
OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready
if OMA_ORDINARY_GROUP_TURN=1 writer_transport false; then exit 1; fi
[[ $(cat "$OMA_WRITER_CLOCK") == "$((fixture_now + 100))" ]]
if OMA_ORDINARY_GROUP_TURN=1 writer_pacing_ready; then exit 1; fi

# Stale, damaged and missing start evidence always give the conservative gap.
echo "$end" > "$OMA_WRITER_CLOCK"
for stamp in "$start $((end-1))" "$((end+1)) $end" "invalid $end" "$((end-91)) $end"; do
  echo "$stamp" > "$OMA_WRITER_CLOCK.ordinary"
  [[ $(OMA_ORDINARY_GROUP_TURN=1 writer_gap_remaining "$end") == 100 ]]
done
rm "$OMA_WRITER_CLOCK.ordinary"
[[ $(OMA_ORDINARY_GROUP_TURN=1 writer_gap_remaining "$end") == 100 ]]
echo 'ordinary clean-start and conservative transport spacing passed'
