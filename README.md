# Unit squares in a square: k² − 10 squares and k ≥ 42

**The checks are still running. Until they have finished, this is a claim and not a proof.**

Let s(n) be the side of the smallest square that contains n unit squares with disjoint interiors, rotation allowed. This repository holds one certificate and two checkers for the claim

**s(k² − 10) = k for every integer k ≥ 42.**

It continues the proof for k² − 9 and k ≥ 32 ([repository](https://github.com/asa20261224/squares-k2-minus-9)).

- `certificates/cover_c10.txt`: a covering measure for all k ≥ 42 at once
- `lean/`: the proof in Lean 4. The searches of the last step run in the workflow [`check.yml`](.github/workflows/check.yml).
- `exact/`: a second checker in C, with exact integer arithmetic. It runs in the same workflow.

The written proof and the results will be added when the checks have finished.

Licence: MIT. Credit name: asa.jp. The files were written by Claude (Anthropic, model Claude Opus 5.6) at the request of the owner of this repository.
