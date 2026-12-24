#!/bin/bash
# Spawns wax agent roles as Remote Control sessions in detached tmux (tmux name wax-<role>) and prints their URLs.
#   notes/agents/start.sh                         the services (skips ones already running)
#   notes/agents/start.sh <role>                  one of the SERVICES
#   notes/agents/start.sh owner <stage>           the owner of one stage of OWNERS (wax-owner.md "Owners")
#   notes/agents/start.sh worker <branch> "<task>"   a feature worker on that branch
#   notes/agents/start.sh auditor                 the daily architecture audit, at max effort
# The prompt of a role is notes/agents/<role>.md, read from origin/main by the session itself.
REPO=/Users/me/dev/angles/wax
SPAWN="$HOME/dev/bin/claude-remote.sh"
SERVICES=(integrator interviewer fixer)  # simplifier and owners on demand: at most three workers  # the lead and the reviewer are the Supervisor

supervisor_name() { echo "${WARP_SUPERVISOR:-the session that started you (see ListAgents)}"; }

prompt_for() {
	local role=$1
	echo "You are the wax $role. Read notes/agents/$role.md (the fleet rules are AGENTS.md, loaded automatically) (use \`git -C $REPO show origin/main:notes/agents/$role.md\` if the checkout is stale) and act as described there. Your Supervisor is $(supervisor_name)."
}

running() { tmux has-session -t "=wax-$1" 2>/dev/null; }

spawn() {
	local name=$1 prompt=$2
	local worktree_args=()
	if running "$name"; then echo "wax-$name already runs (tmux attach -t wax-$name)"; return; fi
	case "$name" in
		interviewer|supervisor) ;;
		*) worktree_args=(--worktree "$name") ;;
	esac
	"$SPAWN" "${worktree_args[@]}" "$name" "$REPO" "$prompt" | grep -E "Open:|WARNING|busy"
}

case "$1" in
	"") for role in "${SERVICES[@]}"; do spawn "$role" "$(prompt_for "$role")"; done
		;;
	owner)
		[ -n "$2" ] || { echo "usage: $0 owner <stage>" >&2; exit 1; }
		spawn "$2" "$(prompt_for wax-owner) YOU ARE wax-$2, the owner named so in the Owners table." ;;
	auditor)  # once a day, closed when its report is handed off (notes/agents/auditor.md)
		CLAUDE_EFFORT=max spawn auditor "$(prompt_for auditor)" ;;
	worker)
		[ -n "$2" ] && [ -n "$3" ] || { echo "usage: $0 worker <branch> \"<task>\"" >&2; exit 1; }
		spawn "$2" "$(prompt_for worker) YOUR BRANCH: $2. YOUR TASK: $3" ;;
	*) spawn "$1" "$(prompt_for "$1")" ;;
esac
