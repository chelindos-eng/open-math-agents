# Classical Hénon Map Attracting Periodic Orbit: Certified Enclosure `[0, 1/168]`

For the exact classical Hénon map parameters $a = 7/5$ and $b = 3/10$, `run.py` certifies that every real periodic orbit of period $p \le N = 167$ has spectral radius $\rho(DH^p) > 1$. In particular, no attracting periodic orbit of least period at most $167$ exists in Hénon's trapping quadrilateral $Q$, certifying the exact rational enclosure

$$0 \le \frac{1}{p^*} \le \frac{1}{168}.$$

This strictly tightens the previous best upper endpoint $1/167$ (`N = 166`, `#374425`) and $1/165$ (`N = 164`, `#332113`). The lower endpoint $0$ allows $p^* = \infty$; existence of an attracting periodic orbit at longer periods remains open.

## Provenance and Attribution (Apache-2.0)

This certificate builds directly on and recomputes in full the Apache-2.0 verified exclusion pipeline in `open-math-agents`:

- `#374425` (`Xiongty0722`) — separate slope/residual error budgets, finer pair support through mesh $8192$, shared-prefix residual transport, batched period comparisons, and early integer projection (reaching $N = 166$, `[0, 1/167]`);
- `#332113` (`Cameron-Lyons`) — two-way pre-closure junction test and exact-parameter specialization (reaching $N = 164$, `[0, 1/165]`);
- `#321429` (`Xiongty0722`) and `#308401` (`vladimir23904-afk`) — directional affine contractions, dyadic integer scalar projection, and trace-based interval refinement;
- `#297454` (`rongou`) — exact rational trapping quadrilateral and scalar projection;
- `#242178` (`laurilehtinen`) — marked phase normalization $u_0 = 1$, $|u_j| \le 1$ ($j \ge 0$), $|u_{-j}| \le (913/500)^j$;
- Pair-cell support and bounded splitting ideas drawing on RickyDash's notes (`2903084`, `2905368`).

All mathematical proofs, rounding analyses, and soundness invariants are unchanged from `#374425`, extended from $N = 166$ to $N = 167$ (satisfying $2N = 334 \le 384$, `SHIFT = 0`, `GROW = 1`, exact rational `plane_certificate()`, empty queue, zero undecided integer/trace columns, and complete block-reference accounting).

## Verification and Resource Profile

- Command: `python3 -I run.py` (Python 3.12, `numpy==2.2.6`, single CPU thread, no network, no external files).
- Summary counts for $N = 167$:
  - `832,086` live support pairs, `430,192` six-sign tuples;
  - `21,696` batches (`55` / `66` store blocks used);
  - `27,429` terminal integer checks (`27,429` excluded, `0` unresolved), including `219` 288-bit trace refinements (`14.3 s`).
- Local uncached single-core verification: `EXIT=0`, CPU time `639.6 s`, Peak RSS `1.75 GiB` (`1,831,484 KB`).
- Final output line: `{"interval": ["0", "1/168"]}`.
