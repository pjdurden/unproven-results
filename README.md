# Unproven results

Every day an AI pipeline takes hypotheses from two lists of 100 open problems
([math](math/hypotheses.md), [physics](physics/hypotheses.md)) and tries to prove new
results **conditional** on one of them: Lean 4 theorems of the form

```lean
theorem main : Hypothesis → Result
```

Nothing here proves any hypothesis. A result says only "if this hypothesis is true, then
this follows."

| Path | What it is |
|---|---|
| `<field>/hypotheses/` | the 100 hypotheses, one file each (also one GitHub issue each) |
| `<field>/formal/H<nnn>.lean` | the frozen Lean statement of a hypothesis |
| `<field>/daily/<date>/` | that day's results: write-up (`.md`) and Lean proof (`.lean`) |
| `<field>/verification/<date>.md` | the 9pm clean rebuild plus a separate re-read: VALID, DISPUTED or INVALID |
| `<field>/rejected/` | attempts the referee turned down |

Results dated 2026-11-24 are prose only, from before Lean was required. A result is
announced only when it has a Lean proof and the 9pm verification marks it VALID. No human
has reviewed these.
