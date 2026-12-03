#!/bin/bash
# usage: run_arm.sh <arm: plain|guard|check> <name> <trials> <task ids...>
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "${TAU_WORK:?set TAU_WORK to the folder holding tau2-bench and venv}"
source venv/bin/activate
arm=$1; name=$2; trials=$3; shift 3
# LiteLLM wants some key; the bridge ignores it (no OpenAI or Anthropic key is used).
export OPENAI_API_KEY=dummy LOGURU_LEVEL=WARNING
case "$arm" in
  guard) export TAU_GUARD=1 GUARD_LOG=$PWD/guard-$name.jsonl ;;
  check) export TAU_CHECK=1 GUARD_LOG=$PWD/guard-$name.jsonl ;;
esac
cd tau2-bench
python "$HERE/tau.py" run --domain airline \
  --agent-llm openai/bridge --agent-llm-args '{"api_base":"http://127.0.0.1:8765/v1","temperature":0}' \
  --user-llm openai/bridge --user-llm-args '{"api_base":"http://127.0.0.1:8765/v1","temperature":0}' \
  --communicate-scorer substring --num-trials $trials --max-concurrency 5 --save-to $name --log-level WARNING --task-ids "$@"
