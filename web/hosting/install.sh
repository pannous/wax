#!/usr/bin/env bash
# web/hosting/install.sh --domain <domain> --identity <https address of the login's /me> --users <numbers of GitHub
# accounts, 1,2,3, that may deploy, or anyone> [--owner <number of a GitHub account>] [--port <n>] [--data-size <size>] [--no-certificates]: the hosting of Wax
# programs (wax_lambda.py) set up on this Linux machine, run on it as root from a copy of this folder. Needs systemd 258
# or newer (a disk share for each program), python3, curl, nft and wax's package (/usr/bin/wax). Again with the same options it
# brings an installed one up to date; the programs, their files and the names stay. Run it again when the machine's
# addresses change: each is denied to the programs. The owner's account may remove anybody's program. An account whose
# number stands on a line of /etc/wax-lambda/blocked deploys nothing, and its programs stop.
set -euo pipefail
SYSTEMD_NEEDED=258
FOLDER=/opt/wax-lambda
SETTINGS=/etc/wax-lambda
UNITS=/etc/systemd/system
PROGRAM_SETTINGS=$UNITS/wax-lambda@.service.d
DATA=/var/lib/private/wax-lambda-data
IMAGE=/var/lib/wax-lambda-data.image
PORT=8891
data_size=2G options=() domain="" identity="" users=""
usage() { sed -n '2,9s/^# \{0,1\}//p' "$0" >&2; exit 2; }
fail() { echo "install: $*" >&2; exit 1; }
while [ $# -gt 0 ]; do
	case $1 in
		--no-certificates) options+=("$1"); shift ;;
		--domain) domain=${2:?}; options+=("$1" "$2"); shift 2 ;;
		--identity) identity=${2:?}; options+=("$1" "$2"); shift 2 ;;
		--users) users=${2:?}; options+=("$1" "$2"); shift 2 ;;
		--owner) [[ ${2:?} =~ ^[0-9]+$ ]] || fail "--owner is the number of a GitHub account"; options+=("$1" "$2"); shift 2 ;;
		--port) PORT=${2:?}; options+=("$1" "$2"); shift 2 ;;
		--data-size) data_size=${2:?}; shift 2 ;;
		*) usage ;;
	esac
done
[ -n "$domain" ] && [ -n "$identity" ] && [ -n "$users" ] || usage
[[ $users =~ ^([0-9]+(,[0-9]+)*|anyone)$ ]] || fail "--users is numbers of GitHub accounts, 1,2,3, or anyone"
[ "$(id -u)" = 0 ] || fail "run as root"
[ "$(systemctl --version | awk 'NR == 1 {print $2}')" -ge $SYSTEMD_NEEDED ] || fail "systemd $SYSTEMD_NEEDED or newer is needed"
for needed in /usr/bin/wax python3 curl mkfs.ext4 ip nft; do command -v "$needed" >/dev/null || fail "$needed is missing"; done
cd "$(dirname "$0")"

id wax-lambda >/dev/null 2>&1 || useradd --system --home-dir /nonexistent --shell /usr/sbin/nologin wax-lambda
install -d -m 0755 $FOLDER $SETTINGS $PROGRAM_SETTINGS
install -m 0644 wax_lambda.py wax-programs.nft $FOLDER/
install -m 0644 resolv.conf nsswitch.conf $SETTINGS/
install -m 0644 wax-programs.slice wax-programs-ports.service wax-lambda.service wax-lambda@.service wax-lambda-removal@.service $UNITS/
[ -e $SETTINGS/blocked ] || install -m 0644 /dev/null $SETTINGS/blocked
install -m 0644 wax-lambda.rules /etc/polkit-1/rules.d/50-wax-lambda.rules
echo "OPTIONS=${options[*]}" >$SETTINGS/options
# this machine's own addresses, which reach its services past any firewall
{ echo '[Service]'; ip -o addr show | awk '{split($4, address, "/"); print "IPAddressDeny=" address[1]}' | sort -u; } >$PROGRAM_SETTINGS/addresses.conf

# the programs' files on a filesystem of their own of a fixed size, which counts each program's share
mount_unit=$(systemd-escape --path --suffix=mount $DATA)
if [ ! -e $IMAGE ]; then
	fallocate -l "$data_size" $IMAGE.new && chmod 600 $IMAGE.new
	mkfs.ext4 -q -O quota,project -E quotatype=prjquota $IMAGE.new && mv $IMAGE.new $IMAGE
fi
cat >"$UNITS/$mount_unit" <<UNIT
[Unit]
Description=the files of the hosted Wax programs
Before=wax-lambda.service

[Mount]
What=$IMAGE
Where=$DATA
Type=ext4
Options=loop,prjquota,nodev,nosuid,noexec

[Install]
WantedBy=multi-user.target
UNIT
install -d -m 0700 /var/lib/private
install -d -m 0755 $DATA
printf '[Unit]\nRequiresMountsFor=%s\n' $DATA | tee $PROGRAM_SETTINGS/files.conf >/dev/null
systemctl daemon-reload
systemctl enable --now "$mount_unit"
systemctl enable wax-lambda.service
systemctl restart wax-programs-ports.service
systemctl restart wax-lambda.service
for _ in $(seq 40); do curl -s -o /dev/null "http://127.0.0.1:$PORT/native/ask" && break; sleep 0.25; done
systemctl is-active --quiet wax-lambda.service || fail "the daemon does not run: journalctl -u wax-lambda"
echo "wax-lambda: active on 127.0.0.1:$PORT for *.$domain, $(/usr/bin/wax version | head -1)"
