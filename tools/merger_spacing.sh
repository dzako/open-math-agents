# The merger's ordinary and dedicated paths share this clock and main lock.
# Record a conservative deadline before transport in case the caller is killed.
# Only a plain ordinary group can use another plain group's start time.
# Dedicated ownership, a pending turn or a live/unknown control keeps the
# full post-transport interval. Other callers always use the shared clock.
ordinary_group_clock_enabled() {
  local now=$1 control="$GITHUB_WORKSPACE/base/.github/merger-dedicated-writer" mode slots expiry width extra
  [[ ${OMA_ORDINARY_GROUP_TURN:-} == 1 && ${OMA_WRITER_RECONCILING:-} != 1 &&
     ! -e $GITHUB_WORKSPACE/writer-block-main && ! -e $GITHUB_WORKSPACE/writer-has-claims &&
     ! -e $GITHUB_WORKSPACE/writer-next-push && ! -e $GITHUB_WORKSPACE/writer-publisher-ready ]] || return 1
  [[ -e $control ]] || return 0
  read -r mode slots expiry width extra < "$control" && [[ $mode == use && -z $extra && $slots =~ ^[1-9][0-9]?$ &&
      ( -z $width || $width == 32 || $width == 48 || $width == 64 ) && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( now >= expiry ))
}

writer_gap_remaining() {
  local now=$1 last gap due started ended extra clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}
  read -r last < "$clock" || return 1
  # Review slots and the publisher may have older private checkouts.
  gap=$(tr -cd '0-9' 2>/dev/null < "$GITHUB_WORKSPACE/base/.github/merger-push-gap") || gap=
  gap=${gap:-${OMA_PUSH_GAP:-60}}
  [[ $last =~ ^[0-9]+$ && $gap =~ ^[0-9]+$ ]] || return 1
  gap=$((10#$gap))
  due=$((last + (gap > 91 ? gap : 91)))
  if [[ -f $clock.ordinary ]] && ordinary_group_clock_enabled "$now" &&
      read -r started ended extra < "$clock.ordinary" &&
      [[ -z $extra && $started =~ ^[1-9][0-9]{9}$ && $ended == "$last" ]] &&
      (( started <= last && last <= now && last - started <= 90 )); then
    due=$((started + gap))
    (( due >= last + 91 )) || due=$((last + 91))
  fi
  echo "$((due - now))"
}

writer_pacing_ready() {
  [[ ${OMA_WRITER_SPACING:-} == 1 ]] || return 0
  local now turn remaining
  [[ ${OMA_WRITER_RECONCILING:-} == 1 || ! -e $GITHUB_WORKSPACE/writer-block-main ]] || return 1
  now=$(date +%s) || return 1
  if [[ ${OMA_WRITER_RECONCILING:-} != 1 && -f $GITHUB_WORKSPACE/writer-next-push ]]; then
    read -r turn < "$GITHUB_WORKSPACE/writer-next-push" || return 1
    [[ $turn =~ ^[0-9]+$ ]] && (( now >= turn )) || return 1
  fi
  remaining=$(writer_gap_remaining "$now") && (( remaining <= 0 ))
}

writer_transport() {
  if [[ ${OMA_WRITER_SPACING:-} != 1 ]]; then "$@"; return; fi
  local rc=0 now ended
  writer_pacing_ready || return 75
  local clock=${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}
  if [[ -e $clock.ordinary ]]; then rm -f "$clock.ordinary" || return 75; fi
  now=$(date +%s) && printf '%s\n' "$((now + 100))" > "$clock" || return 75
  timeout -k 3 90 "$@" || rc=$?
  # API 5xx responses can be ambiguous. Keep the conservative deadline on
  # failure, including if the shell is interrupted while transport is open.
  (( rc == 0 )) || return "$rc"
  ended=$(date +%s) && printf '%s\n' "$ended" > "$clock" || return 75
  if ordinary_group_clock_enabled "$ended"; then
    # The end stamp is still authoritative for old workers and the dedicated
    # publisher. A missing or stale optional record can only delay a turn.
    printf '%s %s\n' "$now" "$ended" > "$clock.ordinary.tmp" &&
      mv -f "$clock.ordinary.tmp" "$clock.ordinary" || :
  fi
  return 0
}

writer_api_merge() (
  if [[ ${OMA_WRITER_SPACING:-} != 1 ]]; then gh "$@"; return; fi
  # No other transport can start while an API merge is outstanding.
  exec 8> /tmp/oma-git-merge-main.lock
  flock -w 2 8 || return 75
  export -f gh 2>/dev/null || true
  writer_transport bash -c 'gh "$@"' _ "$@"
)
