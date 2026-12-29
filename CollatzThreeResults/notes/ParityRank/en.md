# Height Bounds for Finite Recurrences of Even-Step Weights and Nonsingular Consecutive Blocks

**Xinyi Yang**

Collatz · V3 collection · Paper 1 · [Full Lean source, v2](../../Results/ParityRank.lean) · [中文证明](zh.md)

## Statements and notation

Let $X_0=x$. At each step of the Collatz map used here, an even value is halved and an odd value is replaced by $(3X_i+1)/2$. Put $e_i=X_i\bmod 2$ and $S_i=\sum_{j<i}e_j$. Define
$$
 H_i=3^{i-S_i},\qquad U_i=H_iX_i,\qquad (Ez)_i=z_{i+1}.
$$
The exponent in $H_i$ counts even steps. An integer polynomial $C(E)=\sum_{j=0}^p c_j E^j$ annihilates $z$ on $[0,M]$ if $(C(E)z)_i=0$ for every $0\le i\le M-p$. We require $c_p\ne0$ and allow $c_0=0$.

**Theorem 1 (height bound).** Suppose $x\le2^K$, $p\ge1$ and $M>K+8p$. If $H$ satisfies a recurrence of order $p$ on $[0,M]$, then $x\le2^{10p}$. There is no bound on the input coefficients.

**Theorem 2 (consecutive nonsingular block).** Let $p,K,x$ be nonnegative integers with $2^{10p}<x\le2^K$. There is an $n$ with $n+2p\le K+8p+1\le2K$ for which
$$
 A_{ij}=3^{\#\{k:0\le k<j,\ e_{n+i+k}=0\}},\qquad 0\le i,j\le p
$$
has full rank over $\mathbb Q$. More generally, if $2^{10p}<X_i\le2^K$ and $M>K+8p$, such a block exists with $i\le n$ and $n+2p\le i+M$. An earlier local bound used $2^{11p}<X_i$ and $M>K+11p$. The parameter $K$ is an exponent in an upper bound. Only the bit-length corollary specifies it to be the number of binary digits.

## 1. A height estimate for bounded coefficients

Assume first that $|c_j|\le 2^B$ and $M>K+B+2p$. We prove $x\le 2^{B+3p}$. The two branches of the map give
$$
4U_{i+1}=6U_i+3H_i-H_{i+1},\qquad 0\le 3H_i-H_{i+1}\le2\cdot3^i.
$$
We may assume $x\ge1$, so $X_i\ge1$. On an even step $U_{i+1}=3U_i/2$, and on an odd step $U_{i+1}\le2U_i$. Thus $U_i\le2^i x$.

Set $F=CU$. Since $CH=0$, the displayed identity yields $2F_{i+1}=3F_i$ for $0\le i<M-p$. Coprimality gives $2^{M-p}\mid F_0$. On the other hand,
$$
 |F_0|\le2^{B+K}\sum_{j=0}^p2^j<2^{B+K+p+1}\le2^{M-p}.
$$
It follows that $F_0=0$ and then $CU=0$ on every complete row.

Put $\delta_j=2^jU_j-3^jx$. We have $\delta_0=0$ and
$2\delta_{j+1}=6\delta_j+2^j(3H_j-H_{j+1})$. Induction gives $0\le\delta_j\le6^j$. Define
$$
 L_j=\sum_{i=0}^j c_i2^{j-i}\delta_i.
$$
Now $L_0=0$, $L_j=2L_{j-1}+c_j\delta_j$ and $2\cdot8^{j-1}+6^j\le8^j$ for $j\ge1$. Induction and $(CU)_0=0$ therefore give
$$
 |x\,2^pC(3/2)|=|L_p|\le2^{B+3p}.
$$
If the integer $2^pC(3/2)$ is nonzero, the desired bound follows.

Suppose $C(3/2)=0$. We may write $C=(2E-3)Q$ with $Q$ integral. To see this, start with the constant coefficient $a$ of the current polynomial $D$. Clear denominators in $D(3/2)=0$ and reduce modulo 3 to get $3\mid a$. Set $q=-a/3$ and write $D(E)=(2E-3)q+ED_1(E)$. Then $D_1(3/2)=0$. The next constant coefficient is the next original coefficient minus $2q$. Inductively $|a|\le3\cdot2^B$, so $|q|\le2^B$. The final constant remainder is zero. The leading coefficient of $Q$ is half that of $C$ and is nonzero.

Set $G=QH$ and $J=QU$. On each valid pair of adjacent rows we obtain
$$
 2G_{i+1}=3G_i,\qquad 2J_{i+1}=3J_i,\qquad
 4J_{i+1}=6J_i+3G_i-G_{i+1}.
$$
If the current degree is $r>0$, these identities hold for $0\le i\le M-r$. The last two yield $G_{i+1}=3G_i$, which together with the first gives $G_i=G_{i+1}=0$. In particular the last pair supplies $G_{M-r+1}=0$, exactly the extra row needed for the quotient. This argument establishes $QH=0$. In the next round the divisibility estimate is applied afresh to $QU$. The order decreases, the window inequality remains valid and the resulting height bound only improves. A nonzero constant cannot annihilate $H_0=1$. This proves `rec260.bound284`.

## 2. Removing the coefficient bound

Let $S=2^{4p}$. For each vector of $2p+1$ coefficients $a_j\in\{0,\ldots,S\}$ record the $p$ integers
$$
 \left(\sum_{j=0}^{2p}a_j H_{i+j}/H_i\right)_{0\le i<p}.
$$
Each ratio is an integer at most $3^j$. For $p\ge1$ we have $3\cdot 9^p\le2\cdot 16^p$, by checking $p=1$ and comparing growth factors. Thus $\sum_{j=0}^{2p}3^j\le S+1$. Each coordinate has at most $S(S+1)+1\le(S+1)^2$ possible values. There are $(S+1)^{2p+1}$ inputs and at most $(S+1)^{2p}$ outputs. Subtract two different inputs with the same output. The difference defines a nonzero polynomial $A$ of degree $q\le2p$ with coefficients of absolute value at most $2^{4p}$. Multiplying each row by $H_i$ yields $(AH)_i=0$ for $0\le i<p$.

The sequence $AH$ obeys the original recurrence of order $p$ on $[0,M-2p]$. Indeed, for $0\le i\le M-3p$ we have $C(AH)_i=A(CH)_i$ by commutativity, and the last index of $CH$ used on the right is at most $M-p$. Since $c_p\ne0$, the first $p$ zeros propagate through index $M-2p$ inclusive. After trimming trailing zero coefficients, use the endpoint $M'=M-2p+q$. We have $M'>K+4p+2q$ because $q\le2p$. Section 1 gives
$$
 x\le2^{4p+3q}\le2^{10p}.
$$
This proves Theorem 1. The proof only requires annihilation on the finite window and imposes no divisibility relation between $A$ and $C$.

## 3. A criterion for consecutive square blocks

For a sequence $z$ of natural numbers, write $I_q(A,B)$ if the rows $(z_m,\ldots,z_{m+q})$ with $A\le m$ and $m+q<B$ have trivial common integer right kernel. Put $D_q(n)=(z_{n+i+j})_{0\le i,j\le q}$. Nonsingularity is over $\mathbb Q$. A rational relation can be cleared of denominators, so the integer formulation used by `indep250` and `sq259` is equivalent. The linear algebra proof also applies to integer sequences.

**Lemma (`indep250.nestedV2`).** If $I_q(L+t,R-t)$ holds whenever $q,t\ge0$ and $q+t=p$, then some $D_p(n)$ with $L\le n$ and $n+2p<R$ is nonsingular. The intervals here are half-open. The earlier sufficient condition $I_p(L+p,R-p)$ implies all these hypotheses by discarding final columns and enlarging the interval. The condition $I_p(L,R)$ alone fails to suffice. For $p=1$ the sequence $(1,0,0,1)$ has two independent columns, but both consecutive two-by-two blocks are singular.

**Proof.** At $p=0$ the condition guarantees a nonzero sample. Suppose $p>0$. Apply induction at order $p-1$ on $[L+1,R-1)$, using the hypotheses with $t\ge1$. This gives a nonsingular $D_{p-1}(a)$ with
$$
 L+1\le a,\qquad a+2p-2<R-1.
$$
Write $B=R-2p$. Then $L<a\le B$. Suppose every $D_p(j)$ with $L\le j<B$ is singular. Choose a nonzero column relation $c$ of $D_p(a-1)$. If $c_0=0$, its first $p$ rows and last $p$ columns contradict nonsingularity of $D_{p-1}(a)$. The last $p$ rows and first $p$ columns give the same contradiction if $c_p=0$.

Let $v_m=(z_m,\ldots,z_{m+p-1})$ and $w_m=(v_m,z_{m+p})$. Starting at $s=a$, propagate these two properties.

1. The vectors $v_s,\ldots,v_{s+p-1}$ form a basis.
2. We have $w_mc=0$ for $s\le m\le s+p-1$.

If $s<B$, the first $p$ rows of $D_p(s)$ are independent. Its kernel has dimension one by singularity and coincides with that of the first $p$ rows. Thus $w_{s+p}c=0$. Solving for the next coordinate uses $c_p\ne0$. The resulting shift is invertible since $c_0\ne0$, so it takes the basis to the next basis. Going left when $s>L$, use the last $p$ rows of $D_p(s-1)$ to obtain $w_{s-1}c=0$ and apply the inverse shift. Lean implements these steps by integer elimination in `sq259.extend` and `rows259.band`.

Consequently property 2 holds for every $L\le s\le B$. For any complete row $L\le m<R-p$ take $s=\min(m,B)$. Then $s\le m\le s+p-1$, covering even the last row $R-p-1$. This contradicts $I_p(L,R)$ and proves the lemma.

The criterion is sufficient but need not be necessary. The two-by-two block of $(1,0,1)$ is nonsingular although the middle entry is zero.

## 4. Application to weighted parity matrices

Suppose $2^{10p}<x\le2^K$ and $M>K+8p$. We first prove $I_p(0,M+1)$ for $z=H$. A nonzero relation with last nonzero coefficient at $q\le p$ uses the endpoint $M-p+q$. If $q=0$, its first row contradicts $H_0=1$. Otherwise $M-p+q>K+8q$ and Theorem 1 yields $x\le2^{10q}$, again a contradiction. This is `even272.indep286`.

Let $q+t=p$. Both branches satisfy $X_i\le2X_{i+1}$ and $X_{i+1}\le2X_i$, whence
$$
 2^{10q}<X_t\le2^{K+t},\qquad M-2t>(K+t)+8q.
$$
The lower bound uses $t+10q\le10p$ and the length bound uses $3t+8q\le8p$. Start at $X_t$ and use relative endpoint $M-2t$. The new weight at index $j$ is $H_{t+j}/H_t$. Multiplying back by $H_t$ gives $I_q(t,M+1-t)$, including $q=0$. By the lemma some $D_p(n)$ is nonsingular with $n+2p\le M$. Dividing its row $i$ by $H_{n+i}>0$ gives
$$
 A_{ij}=H_{n+i+j}/H_{n+i}=\prod_{k=0}^{j-1}(3-2e_{n+i+k}).
$$
The last input used has index at most $n+2p-1$ whenever a factor occurs. The empty product is 1.

Restarting at $X_i$ and translating by `run_add` gives `full275.localV2`. Set $i=0$ and $M=K+8p+1$ to get `full275.bitsV2`. Since $10p<K$, we have $M\le2K$. This proves Theorem 2. For an actual bit length $K\ge12$, take $p=\lfloor(K-2)/10\rfloor$. Then $10p\le K-2$ and $2^{10p}<2^{K-1}\le x$. The earlier choice $\lfloor(K-2)/11\rfloor$ remains valid. For $p=0$ use the matrix $[1]$.

**Dyadic-window corollary.** The hypotheses of `full275.dyadic286` include $x+1\le2^K$, $2^{11p}<X_N$ and $5(K+11p+3)<2N$. From $2^N(X_N+1)\le3^N(x+1)$ and $3^5\le2^8$ we obtain $X_N\le2^{K+3(\lfloor N/5\rfloor+1)}$. Adding $11p$ to this exponent still gives a number below $N$. The local result with length $N$ yields $N\le n$ and $n+2p\le2N$.

The conclusion concerns even-step weights. It gives no rank bound for the unweighted binary matrix or the matrix of actual orbit values, and does not imply descent.

---

## Formal proof and axiom dependencies

The [complete Lean file](../../Results/ParityRank.lean) contains 80 theorems in 1337 lines, including the definitions, intermediate results and proofs of the main statements. It uses Lean 4.36.0 with its implicit standard prelude. It has no explicit imports and requires no other project file, external package or computational certificate.

Lean reports exactly three axioms for each principal theorem listed below. The file introduces no additional axioms.

| Lean name | Role |
|---|---|
| `propext` | Logically equivalent propositions are equal. |
| `Classical.choice` | A nonempty type admits a chosen element. |
| `Quot.sound` | Related elements have equal images in the quotient. |

### Where to find the proofs

[`rec260.height285`](../../Results/ParityRank.lean#L1166) · [`full275.bits286`](../../Results/ParityRank.lean#L1239) · [`full275.localV2`](../../Results/ParityRank.lean#L1319) · [`full275.bitsV2`](../../Results/ParityRank.lean#L1324) · [`full275.bitLengthV2`](../../Results/ParityRank.lean#L1329)

Short names refer to the namespace `ParityRank.Collatz`. See [Challenge.lean](../../Challenge.lean) for the common statements and [Solution.lean](../../Solution.lean) for the proofs. Compile this module from the repository root.

```text
lake env lean -j2 -DwarningAsError=true Results/ParityRank.lean
```

To display the transitive axiom dependencies, append these commands to a working copy of the file and run Lean again.

```lean
#print axioms ParityRank.Collatz.rec260.height285
#print axioms ParityRank.Collatz.full275.bits286
#print axioms ParityRank.Collatz.full275.localV2
#print axioms ParityRank.Collatz.full275.bitsV2
#print axioms ParityRank.Collatz.full275.bitLengthV2
```

Source file SHA-256　`dcb1348ef8b2580c69b3d1b77e9ec7f76e33c0d1f7fb86c9c2402b320cba5ab2`
