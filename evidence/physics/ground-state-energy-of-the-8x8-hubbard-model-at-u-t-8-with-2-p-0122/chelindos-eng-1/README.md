# Certified two-sided enclosure for the 8x8 Hubbard model at U/t = 8 with 28 + 28 electrons

`run.py` proves **-0.803511 <= epsilon_0 <= -0.71338** per site (width **0.090131**, units t = 1, U = 8, periodic 8x8 torus, N_up = N_dn = 28).

It combines and strictly tightens both endpoints compared with the existing open submissions:

| Submission | Lower | Upper | Width |
| --- | --- | --- | --- |
| `#346726` (detochenko) | -0.8036 (reproduces -0.803511) | -0.6806 | 0.12300 |
| `#357479` (jjoshua2) | -0.803581 | -0.05085 | 0.75273 |
| `#356371` (jjoshua2) | -1.58211 | -0.7131 | 0.86901 |
| **This work** | **-0.803511** | **-0.71338** | **0.090131** |

Even against the union of all open green PRs (`[-0.803581, -0.7131]`, width `0.090481`), this single certified run is strictly narrower by `0.000350`.

## Attribution (Apache-2.0)

- **Lower bound:** adapted from PR `#346726` by `detochenko` (458-operator moment SDP relaxation, 724,441 moment functions, 1,042 linear equalities, exact dual certification, and stored initializer `STATE` at `QUANTUM = 0.0034`; Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0), using the lower-only code layout from PR `#357479` by `jjoshua2`.
- **Upper bound:** adapted from PR `#356371` by `jjoshua2` (two half-turn-symmetric 4x8 periodic strips joined by one layer of 2x2 SU(2)- and number-conserving orthogonal seam gates, with rigorous Frobenius/trace-norm rounding bounds; Apache-2.0).

## Changes and verification

1. **Combined single-run enclosure:** runs the lower bound first, releases all SDP structures via `gc.collect()`, and then evaluates the upper bound so peak memory stays comfortably below the 2 GB sandbox limit.
2. **Tighter upper bound:** extends the strip DMRG schedule to `((200,60,3),(400,120,3),(800,200,2),(1500,500,1),(2400,600,1),(3000,400,1),(3200,200,2))` (reaching 3,400 SU(2) multiplets / 8,249 states on the middle bond, up from 3,200 multiplets / 8,004 states in `#356371`), and refines the four 2x2 seam gates with exact Riemannian Barzilai-Borwein gradient descent on the orthogonal blocks of each `(N, J)` sector directly on the 3,400-multiplet strip density matrices.
3. **Compact exact-string encoding:** stores the seam gate angles as delta-encoded 16-bit integers (`1e-5` step, max error `5e-6`), keeps the exact `int32` effective-Hamiltonian couplings (`strings`), and compresses the small initial seed state (`A`, `C`, 6-bit clipped) with LZMA2 (`UPPER_DATA` reduced from 107,085 B to 36,660 B). Neither the search nor the compressed initializer is trusted: `Proof` and `seam_energy` rigorously certify the energy of the returned state, and `certified_lower` rigorously certifies the dual SDP bound with outward rounding to six decimals.
4. **Packages:** standard library, `numpy==2.2.6`, and `mpmath==1.3.0`, single-threaded (`OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`), no network access.

## Reproduce

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I run.py
```

The final line of stdout is JSON `{"interval": ["-0.803511", "-0.71338"]}` verified against `claim.json` by exact rational comparison.
