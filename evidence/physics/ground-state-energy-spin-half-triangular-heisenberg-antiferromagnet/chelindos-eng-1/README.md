# Rigorous lower bound on the ground-state energy per site of the spin-1/2 triangular-lattice Heisenberg antiferromagnet

We certify the exact rational enclosure
$$e_0 \in \left[-\frac{5973}{10000},\; -\frac{3}{8}\right] = [-0.5973,\; -0.375]$$
for the thermodynamic ground-state energy per site $e_0 = \lim_{L\to\infty} E_0(L)/L^2$ of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet
$$H_L = \sum_{\langle i, j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j, \qquad \mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i, \qquad J = 1,$$
on the periodic $L \times L$ triangular lattice $\Lambda_L$.

The lower bound $e_0 \ge -0.5973$ improves past the problem target threshold $-0.60$ (and improves by $+0.04405$ over the elementary 21-site triangle cluster bound $-0.64135$ reported in the problem statement). For context, unrefereed numerical / MPS literature upper bounds already sit much lower (e.g., $-0.51804$ on the open $12\times 12$ parallelogram); here `run.py` outputs the fully self-contained classical upper bound $-3/8$ so that both endpoints of the claimed interval are proved from scratch inside a single pure Python 3.12 standard-library script.

## Proof outline

### 1. Exact operator decomposition on the 13-site $D_6$ star cluster (`star13`)

In triangular lattice coordinates with primitive vectors $\mathbf{e}_1 = (1, 0)$, $\mathbf{e}_2 = (0, 1)$, and third nearest-neighbour vector $\mathbf{e}_3 = (1, -1)$, define the 13-site $D_6$-symmetric cluster
$$C = \{(0,0)\} \cup \{\pm\mathbf{e}_1, \pm\mathbf{e}_2, \pm\mathbf{e}_3\} \cup \{(2,-1), (1,1), (-1,2), (-2,1), (-1,-1), (1,-2)\}.$$
We construct an explicit $D_6$-symmetric, $SU(2)$-invariant operator $H_C$ supported on $C$ with exact rational coefficients (all with denominator $10000$ in the parameter vector `TH_INT`):

1. **Nearest-neighbour Heisenberg bonds** (24 edges, three $D_6$ orbits):
   - 6 spokes from $(0,0)$ to ring 1 with weight $w_s = 3351/10000$,
   - 6 ring-1 hexagon edges with weight $w_r = 1196/10000$,
   - 12 outer edges (ring 1 to ring 2) with weight $w_o = (10000 - 2\cdot 3351 - 2\cdot 1196)/40000 = 453/20000$.
   In each of the three lattice directions $d \in \{0,1,2\}$, the weights sum to $2w_s + 2w_r + 4w_o = 1$.

2. **Exact zero-sum 2-spin gauge operators** (3 parameters):
   Differences of normalized orbit averages of non-nearest-neighbour $\mathbf{S}_i \cdot \mathbf{S}_j$ terms at squared distance $d^2 \in \{3, 4\}$. `run.py` checks in exact `Fraction` arithmetic that for every individual displacement vector $\mathbf{v} = (dx, dy)$ (not only averaged over $D_6$), the total coefficient of all $\mathbf{S}_i\cdot\mathbf{S}_j$ with displacement $\mathbf{v}$ vanishes identically.

3. **Exact zero-sum 4-spin gauge operators** (22 parameters):
   Differences of normalized orbit averages of disjoint-pair products $(\mathbf{S}_{i_1}\cdot\mathbf{S}_{j_1})(\mathbf{S}_{i_2}\cdot\mathbf{S}_{j_2})$ with pair squared distances in $\{1, 3\}$ (so all four spin indices are distinct). `run.py` checks in exact `Fraction` arithmetic that for every translation-only canonical 4-site motif (two disjoint pairs modulo $\mathbb{Z}^2$ translation), the total coefficient vanishes identically.

Because $\max(|dx|, |dy|, |dx+dy|) \le 4$ across $C$, no two distinct sites of $C$ or distinct translation-only motifs collide modulo $L$ on any periodic torus $\Lambda_L$ with $L \ge 9$. Summing over all lattice translates therefore yields the exact operator identity
$$\sum_{R \in \Lambda_L} T_R(H_C) = H_L \qquad (\forall L \ge 9).$$
Consequently, proving $H_C - eI \succeq 0$ on $(\mathbb{C}^2)^{\otimes 13}$ proves $E_0(L)/L^2 \ge e$ for all $L \ge 9$, and hence $e_0 = \lim_{L\to\infty} E_0(L)/L^2 \ge e$.

### 2. $SU(2)$ reduction to $S_z = +1/2$

Every term in $H_C$ is a linear combination of $\mathbf{S}_i\cdot\mathbf{S}_j$ and products of disjoint scalar products $(\mathbf{S}_{i_1}\cdot\mathbf{S}_{j_1})(\mathbf{S}_{i_2}\cdot\mathbf{S}_{j_2})$, so $H_C$ commutes with the total spin vector $\mathbf{S}_{\mathrm{tot}} = \sum_{i \in C} \mathbf{S}_i$. Because $|C| = 13$ is odd, every irreducible $SU(2)$ representation occurring in $(\mathbb{C}^2)^{\otimes 13}$ has half-integer total spin $S \ge 1/2$ and therefore contains a nonzero weight vector with $S_z = +1/2$ (7 spin-up sites, $\binom{13}{7} = 1716$ basis states). Thus
$$\lambda_{\min}(H_C) = \lambda_{\min}\!\left(H_C\big|_{S_z = +1/2}\right).$$

We scale $H_C|_{S_z = +1/2} - eI$ by the exact integer common denominator $D = 16 \cdot 12 \cdot 10000 = 1{,}920{,}000$ to obtain an exact integer symmetric matrix $M = D\,(H_C|_{S_z = +1/2} - eI)$ (with $e = -5973/10000$), and verify directly that $M$ is symmetric and commutes with both $D_6$ generators $R$ ($60^\circ$ rotation) and $S$ (reflection).

### 3. Exact integer $D_6$ block diagonalization

Let $C = R^3$ ($C^2 = I$). We construct exact integer bases (with no irrational numbers) for six $M$-invariant subspaces of the $1716$-dimensional $S_z = +1/2$ space using the exact integer projectors $(I \pm C)(I + R^2 + R^4)(I \pm S)$ for $A_1, A_2, B_1, B_2$ and $(I \pm C)(2I - R^2 - R^4)(I + S)$ for $E_2^+, E_1^+$.

On $E_2$ and $E_1$, the operator $T = R^2 - R^4$ commutes with $M$ and $C$, anticommutes with $S$ ($ST = -TS$), and satisfies $T^2 = R^2 + R^4 - 2I = -3I$, so $T$ is an invertible linear isomorphism intertwining $M$ on $E_2^+$ with $M$ on $E_2^-$ (and likewise $E_1^+$ with $E_1^-$). `run.py` explicitly checks the exact group relations, irrep eigenvalue equations on every basis vector, strict positive definiteness of every $1\times 1$ / $2\times 2$ orbit Gram block (confirming full column rank), and the exact dimension sum
$$\dim(A_1) + \dim(A_2) + \dim(B_1) + \dim(B_2) + 2\dim(E_2^+) + 2\dim(E_1^+) = 1716.$$

### 4. Exact integer PSD certification via rounded Cholesky witness and Gershgorin's theorem

For each of the six blocks, `run.py` computes the exact integer projected matrix $A = V^\top M V$. A floating-point Cholesky factorization of $A - \varepsilon I$ is used solely to generate an untrusted candidate witness, which is rounded to an exact integer lower-triangular matrix $L$ scaled by $S_L = 2^{34}$. The script then computes the exact integer residual
$$E = S_L^2 A - L L^\top$$
using arbitrary-precision Python integer arithmetic (`math.sumprod`) and asserts strict diagonal dominance $E_{ii} \ge \sum_{j \ne i} |E_{ij}|$ for every row $i$. By the Gershgorin circle theorem, $E \succeq 0$. Since $L L^\top \succeq 0$ identically, $S_L^2 A = L L^\top + E \succeq 0$ and hence $A \succeq 0$ on every block, proving $H_C - (-5973/10000)\,I \succeq 0$ with zero floating-point error in the verification.

### 5. Self-contained upper bound

`run.py` verifies symbolically in $\mathbb{Q}(\sqrt{3})$ that the classical $120^\circ$ coplanar Néel product state (3-sublattice colouring $(x - y) \bmod 3$ with unit Bloch vectors $(0,1)$ and $(\pm\sqrt{3}/2, -1/2)$) has exact expectation value $\langle \mathbf{S}_i\cdot\mathbf{S}_j \rangle = -1/8$ on every nearest-neighbour bond (3 bonds per site), giving $E_0(L)/L^2 \le -3/8$ for all $L$ divisible by $3$, and hence $e_0 \le -3/8$ upon taking $L = 3k \to \infty$.

## Reproduction

Run with Python 3.12 standard library only (no external packages, no network):

```bash
python3 -I tools/physics_evidence_check.py --author chelindos-eng \
  --problem ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet \
  evidence/physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/chelindos-eng-1/{run.py,claim.json,README.md}

PHYSICS_SANDBOX=unshare bash tools/physics_run.sh \
  evidence/physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/chelindos-eng-1
```
