# Finite Hankel Rank in Linear Windows of Collatz Orbits

**Xinyi Yang**

Collatz · V3 collection · Paper 3 · [Full Lean source, v3](../../Results/OrbitRank.lean) · [中文证明](zh.md)

## 1. Results and scope

Let $X_0=x\in\mathbb N$. At an even value set $X_{i+1}=X_i/2$, and at an odd value set $X_{i+1}=(3X_i+1)/2$. The window $[0,M]$ contains $M+1$ samples. Let $E$ denote the forward shift and define
$$
 H_p(M)=(X_{i+j})_{0\le i\le M-p,\ 0\le j\le p},\qquad
 D_p(n)=(X_{n+i+j})_{0\le i,j\le p}.
$$
Both matrices use the actual orbit values. The statement does not concern even-step weights. Ranks are over $\mathbb Q$. For these integer matrices, column independence is equivalent to a trivial integer right kernel, since a rational relation can be cleared of denominators. Lean uses the integer formulation directly.

**Theorem 1 (linear window).** Assume $x\le2^K$ and $K+32p\le M$.

1. Let $p\ge1$ and $c_0,\ldots,c_p\in\mathbb Z$ with $c_p\ne0$. If
$$
 \sum_{j=0}^p c_jX_{i+j}=0\qquad(0\le i\le M-p),
$$
then $x\le2^{64p}$. There is no restriction on $c_0$ or on coefficient size.
2. If $2^{64p}<x$, then the columns of $H_p(M)$ are independent and $D_p(n)$ is nonsingular for some $n$ with $n+2p\le M$. This part allows $p=0$.

For $x>1$ of bit length $K=\lfloor\log_2 x\rfloor+1$, put $p=\lfloor(K-2)/64\rfloor$. Then $2^{64p}<x$. Consequently a nonsingular consecutive block of size $p+1$ occurs by index $K+32p\le K+\lfloor K/2\rfloor$. The guaranteed size grows linearly with the bit length.

**Theorem 2 (lower bound).** Let $1\le p\le K$ and $x=2^K$. Then
$$
 \exists n,\quad n+2p\le M,\quad D_p(n)\text{ nonsingular}
 \quad\Longleftrightarrow\quad K+p\le M.
$$
For $p>0$ and $64p<K$, let $M_*(K,p)$ be the least endpoint sufficient for the conclusion of Theorem 1, part 2, uniformly over all $2^{64p}<x\le2^K$. We then have
$$
 K+p\ \le\ M_*(K,p)\ \le\ K+32p.
$$
Thus the additional length beyond $K$ has order $p$ on this range. Here $K$ is an exponent bounding the input and may be one less than its bit length, as for $x=2^K$.

**Comparison with v2.** Under $M>K+8p$ and $2M\ge p(p+3)$, the earlier result extends the same recurrence to the whole orbit and gives $x\le2^{3p}$. The present proof establishes a finite rank bound directly. It removes the quadratic condition at the cost of raising the threshold to $2^{64p}$. It does not establish the same linear window at the lower threshold, or extension to the entire orbit from a linear window. All orders in the argument are variable.

## 2. Where the quadratic cost arises

The earlier proof predicts a further step from a string of zeros of $A_iB_i$, where $A_i$ and $B_i$ are the prediction errors for two possible branches. Even after most square terms have been eliminated, $\binom p2$ cross terms remain. There is an obstruction when only the order of a common recurrence is available.

**Lemma 3 (a general obstruction for products).** For any positive integer $a$ let
$$
 u_i=\mathbf1_{a\mid i+1},\qquad v_i=\mathbf1_{a+1\mid i+1}.
$$
Both are annihilated by $(E^a-1)(E^{a+1}-1)$, of degree $d=2a+1$. Since $a$ and $a+1$ are coprime, $u_iv_i$ is first nonzero at $i=a(a+1)-1=(d^2-5)/4$. Thus a linear number of initial zeros together with a common recurrence generally does not suffice to predict the next product. The example need not have identical minimal polynomials for the two sequences. It is not realized here as a pair of Collatz prediction errors, so it gives no quadratic lower bound for actual orbits.

We exploit two divisibility properties specific to the orbit. Let $g_i$ count the odd steps with indices $0,\ldots,i-1$. Write $Y_i=2^iX_i$ and $A_i=3^{g_i}$, using $A$ from now on for the odd-step multiplier alone. Later entries of the scaled sequence $Y$ contain large powers of 2, while the row factors of $A$ are odd. We first obtain small coefficients from finite data, then construct a linear combination of shifted heights with the same minimal order as the multiplier sequence, and finally compare their minors.

## 3. Minimal order on a fixed set of rows

For an integer sequence $w$ and $P(Z)=\sum_{j=0}^r c_j Z^j$, say that $P$ annihilates $w$ on $N$ rows if $(P(E)w)_i=0$ for $0\le i<N$. Its order is $r$ when $c_r\ne0$. Minimal order always refers to the same number $T$ of test rows, including for relations of lower degree.

**Lemma 4.** Suppose $Q$ has degree $j$ and annihilates $w$ on $N$ rows, with $j\le T\le N$.

- If a polynomial $P$ of degree $d\le j$ annihilates $w$ on the first $T$ rows, it annihilates $w$ on the first $N$ rows. Indeed, $v=P(E)w$ satisfies $(Q(E)v)_i=0$ whenever $i+d<N$. Propagate the first $T$ zeros forward to $v_{N-1}$. When propagation is needed the last row used is $i=N-1-j$, which satisfies $i+d<N$. For $j=0$ the conclusion holds row by row.
- Let $d\le j$ be the minimal order on $T$ rows. There is a nonzero minor of order $d$ in the first $T$ rows and columns $0,\ldots,d-1$. Otherwise those columns have a nontrivial rational relation, which after clearing denominators contradicts minimality. Lean constructs an integer relation by successive cofactor expansions. The minor of order zero is 1.
- Suppose $T<N$ and $Q(0)\ne0$. Then any such minimal $P$ has $P(0)\ne0$. Otherwise $P=ZR$ and $R(E)w$ vanishes at indices $1,\ldots,N$. The zeroth row of $Q(E)R(E)w$ is zero since $d-1<N$. As $j\le T$ and $Q(0)\ne0$, the zeroth entry of $R(E)w$ must also vanish. This contradicts minimality.

If the original relation has a zero constant coefficient, factor out the largest power $Z^t$ and shift the sequence start to $t$. All $N$ rows remain available and both end coefficients of the remaining relation are nonzero. This step requires no inverse shift.

## 4. Uniform coefficient bounds from shifted minors

**Lemma 5.** Suppose an integer sequence $w$ admits an order-$d$ relation on $N$ rows and no relation of smaller order on the first $T$ rows. Let $h\ge1$, $T+h\le N$, and suppose
$$
 |w_i|\le2^B\ (0\le i\le N+d),\qquad (d+B)d\le qh.
$$
There is an integer relation $P$ of the same order, valid on $N$ rows, with $|c_j|\le2^{d+q}$ for all $0\le j\le d$.

**Proof.** Use the constant 1 if $d=0$. Otherwise divide out the gcd of the coefficients. Write $L=|c_d|>0$. For a list $I$ of $d$ row indices put
$$
 \Delta(I)=\det(w_{i+j})_{i\in I,\ 0\le j<d}.
$$
When the indices are at most $N$, the determinant expansion and $d\le2^d$ give $|\Delta(I)|\le U=2^{(d+B)d}$.

We first prove a one-step shift identity. Suppose all minors with row indices at most $m$ are divisible by a positive integer $D$ and have absolute value at most $V$, where $m\le N$. For a list $I$ with all indices strictly below $m$, there are integers $b_j$ such that
$$
 c_d b_j=\Delta(I)c_j,\qquad D\mid b_j,\qquad |b_j|\le2^d V. \tag{1}
$$
Write $C_j=(w_{i+j})_{i\in I}$. Replace columns $C_0,\ldots,C_{d-1}$ by $C_j-z C_{j+1}$. In the expansion by rows, each row is left in place or shifted by one. Thus each coefficient is a signed sum of at most $2^d$ admissible minors. In the column expansion, shifting a column while leaving its successor unshifted produces duplicate columns. Hence the coefficient of $z^{d-j}$ is $(-1)^{d-j}$ times the determinant obtained by omitting $C_j$ from $C_0,\ldots,C_d$. Multiply by $c_d$ and substitute $c_d C_d=-\sum_{k<d} c_k C_k$ to get (1), including $j=d$. This is `weight294`.

Fix $J=|c_i|>0$. We prove simultaneously for $0\le b\le h$ and all lists with row indices at most $N-b$ that
$$
 L^b\mid\Delta(I),\qquad J^b|\Delta(I)|\le (L\,2^d)^b U. \tag{2}
$$
The assertion at $b=0$ is immediate. For the induction step, apply (1) with $m=N-b$, $D=L^b$ and $V=\lfloor(L\,2^d)^bU/J^b\rfloor$. For every $j$ we obtain $L^{b+1}\mid\Delta(I)c_j$. Primitivity of the coefficients gives $L^{b+1}\mid\Delta(I)$. For $j=i$ we also have
$$
 J^{b+1}|\Delta(I)|=LJ^b|b_i|\le (L\,2^d)^{b+1}U.
$$
Choose a nonzero minor in the first $T$ rows. It is admissible at $b=h$, and its absolute value is at least $L^h$. Cancel this factor to obtain $J^h\le2^{dh}U\le2^{(d+q)h}$. This proves the claim for every nonzero coefficient and hence for all coefficients.

Below we take $T=p$, $d\le p\le n$ and $h=n$. If $B=an$, we may take $q=(a+1)p$, giving the coefficient bound $2^{(a+2)p}$. After $n$ shifts the exponent coming from the initial minor bound is divided by $n$. The estimate works uniformly in the order.

## 5. Separating the odd-step multiplier from a relation on heights

Suppose Theorem 1, part 1, fails. Set
$$
 k=\lfloor\log_2 x\rfloor+1,\quad n=\left\lfloor\frac{k+28p}2\right\rfloor,\quad
 N=2n+2p,\quad R=n+2p.
$$
Since $64p<k\le K+1$ and $p\ge1$, we have
$$
 40p\le n,\qquad k+26p<2n,\qquad n+15p<k-1,\qquad N+p\le k+31p\le M. \tag{3}
$$
Indeed, $2n\ge k+28p-1$ and $2(n+15p)\le k+58p<2k-2$. Thus $2^{n+15p}<x\le2^k$.

Multiply row $i$ of the original recurrence by $2^{i+p}$. The coefficients for $Y$ are $2^{p-j}c_j$ with leading coefficient $c_p$. Use the first $N$ rows, whose last original sample has index at most $N-1+p$. Remove $t$ initial zero coefficients and put
$$
 w_i=Y_{t+i},\qquad z_i=3^{g_{t+i}}.
$$
Here $0\le t\le p$. The sequence $w$ admits a relation of order at most $p$ on $N$ rows with nonzero end coefficients. Lemma 4 at $T=p$ gives minimal order $d\le p$. Since $X_i\le2^i x$,
$$
 |w_i|\le2^{k+2(t+i)}\le2^{7n}\qquad(i\le N+d).
$$
We used $k<2n$, $t+i\le2n+4p$ and $8p\le n$. Lemmas 4 and 5 give a minimal relation $P$ on $N$ rows with
$$
 P(0)\ne0,\quad [Z^d]P\ne0,\quad |[Z^j]P|\le2^{9p}\quad(0\le j\le d).
$$

For $m,j\ge0$ write
$$
 2^j X_{m+j}=\alpha_{m,j}X_m+\beta_{m,j},\qquad \alpha_{m,j}=3^{g_{m+j}-g_m}.
$$
Starting at $(1,0)$, the pair is unchanged at even steps and becomes $(3\alpha,3\beta+2^j)$ at odd steps. Induction gives $0\le\beta_{m,j}\le3^j-2^j\le3^j$. Lean needs only the last bound. Also $x\le2^m X_m$.

For $0\le i<R$ set $m=t+i<n+3p$. Divide $(P(E)w)_i=0$ by $2^m$ to get
$$
 X_m\sum_{j=0}^d P_j\alpha_{m,j}=-\sum_{j=0}^d P_j\beta_{m,j}.
$$
The absolute value of the right side is at most $(p+1)2^{9p}3^p\le2^{12p}$. But $2^{m+12p}<x$ gives $X_m>2^{12p}$. The integer multiplying $X_m$ must vanish. Multiplication by $3^{g_m}$ yields
$$
 (P(E)z)_i=0\qquad(0\le i<R). \tag{4}
$$
This separation is used on the shorter interval of $R$ rows only. We assume no comparable lower bound on heights at later times.

## 6. Removing extra factors while preserving minimal order

Apply Lemmas 4 and 5 to $z$ using (4). Obtain the minimal order $r\le d$ on the first $p$ rows and a relation $C$ on $R$ rows. As $z_0>0$, we have $r>0$. From $P(0)\ne0$ we obtain $C(0)\ne0$, and $C_r\ne0$ by definition. For $i\le R+r$ we have $|z_i|\le2^{2(t+i)}\le2^{3n}$. Thus $|C_j|\le2^{5p}$.

Put $s=d-r$. Perform polynomial pseudo-division over the integers. Multiply the current dividend by $C_r$ and subtract a multiple of $Z^jC$ to eliminate the top coefficient. After at most $s+1$ steps we have
$$
 uP=FC+G,\qquad u\in\mathbb Z\setminus\{0\},\quad \deg F=s,\quad G=0\ \text{or}\ \deg G<r.
$$
On the first $p$ rows of $z$, both $P$ and $FC$ vanish. The latter uses only $p+s\le R$ rows of the relation $C$. Minimality of $r$ implies $G=0$. We now have a polynomial identity that can be applied to $w$ without extending (4).

Let $V=C(E)w$. Then $F(E)V=0$ on $N$ rows. A relation for $V$ on the first $p$ rows of degree less than $s$ would, on multiplication by $C$, contradict minimality of $d$ for $w$. For $i\le N+s$ the last index of $w$ used is at most $N+s+r=N+d$. Hence
$$
 |V_i|\le(p+1)2^{5p+7n}\le2^{8n}.
$$
Apply Lemma 5 again to choose a relation $B$ of order $s$ annihilating $V$ on $N$ rows with $|B_j|\le2^{10p}$. This new choice is essential because pseudo-division by itself gives no such bound on $F$. For $s=0$ use $B=1$.

Set $W=B(E)w$. By commutativity $C(E)W=B(E)V$ vanishes on $N$ rows. If $W$ had a relation of degree below $r$ on the first $p$ rows, multiplication by $B$ would again contradict minimality of $d$. Thus $z$ and $W$ share a relation $C$ with nonzero end coefficients, and both have minimal order $r$ on the first $p$ rows. In addition,
$$
 \begin{aligned}
 |W_i|&\le(p+1)2^{10p}2^{k+8p}\le2^{k+19p} &&(0\le i<2p),\\
 2^{2n}&\mid W_{2n+i} &&(i\ge0).
 \end{aligned} \tag{5}
$$
The first line uses $t+i+j<4p$. The second follows from the factor $2^{t+2n+i+j}$ of every $Y_{t+2n+i+j}$ and the integrality of $B$.

## 7. Comparing shifted minors on different sets of rows

For a list $I$ of $r$ row indices let
$$
 D_f(I,h)=\left|\det(f_{h+i+j})_{i\in I,\ 0\le j<r}\right|.
$$
Suppose $C(E)f$ vanishes on each row $h+i$ in use. Multiply the last column of the shifted determinant by $C_r$ and apply the recurrence. Terms with repeated columns disappear, giving
$$
 |C_r|D_f(I,h+1)=|C_0|D_f(I,h). \tag{6}
$$
The indices in $I$ need not be consecutive. By Lemma 4, choose lists $I,J$ with indices below $p$ such that $D_z(I,0)$ and $D_W(J,0)$ are nonzero. The two lists may differ. Iterate (6) respectively $n$ and $2n$ times. At most $n+p\le R$ and $2n+p\le N$ rows are needed. Both end coefficients are nonzero, so the minors remain nonzero. Cross multiplication gives
$$
 D_W(J,0)\,D_z(I,n)^2=D_W(J,2n)\,D_z(I,0)^2. \tag{7}
$$

In the later minor of $z$, factor $3^{g_{t+n+i}}$ out of row $i$. Each remaining entry is the odd-step multiplier for the first $j$ steps from $X_{t+n+i}$, hence at most $3^j\le2^{2p}$. Using $r!\le p^r\le2^{pr}$ gives
$$
 D_z(I,n)=A\,D,\qquad A\text{ odd},\qquad 0<D\le2^{3pr}.
$$
For $W$, equation (5) yields
$$
 0<D_W(J,0)\le2^{(k+20p)r},\qquad 2^{2nr}\mid D_W(J,2n).
$$
Substitute in (7) and cancel $A^2$, which is coprime to 2. We obtain $2^{2nr}\mid D_W(J,0)D^2$. Since this last product is positive,
$$
 2^{2nr}\le D_W(J,0)D^2\le2^{(k+26p)r}.
$$
This contradicts (3) because $r>0$. Theorem 1, part 1, follows. The comparison eliminates the common ratio of shifted minors without extending a recurrence for a product sequence.

## 8. Rectangular independence and consecutive square blocks

If $H_p(M)$ has a nonzero integer kernel vector, remove its trailing zero coefficients and let $q\le p$ be the last nonzero index. This gives a relation only for $0\le i\le M-p$. The correct new endpoint satisfies
$$
 M'=M-p+q,\qquad M'-q=M-p,\qquad M'\ge K+32q.
$$
For $q=0$ the first row contradicts $x>0$. Otherwise part 1 gives $x\le2^{64q}\le2^{64p}$, again impossible.

Write $I_q(L,R)$ for independence of the $q+1$ columns on all complete rows $L\le i<R-q$ of $[L,R)$. For $q+t=p$ the shifted starting point satisfies
$$
 2^{64q}<X_t\le2^{K+t},\qquad M-2t\ge K+t+32q.
$$
The lower bound follows from $x\le2^tX_t$ and $t+64q\le64p$. Apply rectangular independence to this new start with relative endpoint $M-2t$ to obtain $I_q(t,M+1-t)$.

For completeness, we prove the nested criterion from v2. If $I_q(L+t,R-t)$ holds for every $q+t=p$, there is a nonsingular $D_p(n)$ with $L\le n$ and $n+2p<R$. Induct on $p$. For $p=0$ a nonzero entry exists. At positive order apply induction on $[L+1,R-1)$ to obtain a nonsingular $D_{p-1}(a)$ with $L<a\le b=R-2p$. Suppose every $D_p(j)$ with $L\le j<b$ is singular. Take a nonzero kernel vector $c$ of $D_p(a-1)$. Its lower left and upper right blocks are both $D_{p-1}(a)$, so $c_0c_p\ne0$.

Put $v_i=(X_i,\ldots,X_{i+p-1})$. Initially, on $[a,a+p)$, the vectors $v_i$ form a basis and the longer rows obtained by adjoining the next entry have zero dot product with $c$. If this holds on $[s,s+p)$ with $s<b$, the first $p$ rows of $D_p(s)$ are independent. The whole matrix is singular, so its last row is also annihilated by $c$. Solve for the next coordinate using $c_p$. The shift is invertible because $c_0\ne0$, and the next $p$ vectors again form a basis. To go left, use the last $p$ rows of $D_p(s-1)$ and invert the shift. Thus the property holds for every $L\le s\le b$. Each row $L\le i<R-p$ is covered by taking $s=\min(i,b)$. This yields a common relation in contradiction with $I_p(L,R)$. Take $L=0$ and $R=M+1$ to complete Theorem 1.

## 9. Powers of two give an exact boundary

For $x=2^K$ we have $X_i=2^{K-i}$ for $0\le i\le K$, and $X_{K+1}=2$. If $M<K+p$, every complete row has index below $K$. Hence $(-1,2,0,\ldots,0)$ annihilates every row. Neither the rectangle nor any consecutive square block within it has full column rank.

When $p\le K$ we prove that $D_p(K-p)$ is nonsingular. Set $n=K-p$ and induct on $p$. For $p=0$ the matrix is $(1)$. For $p>0$ let $c$ be a kernel vector. Subtract the first row equation from twice the second. The first $p$ coordinates cancel and the last gives
$$
 (2X_{K+1}-X_K)c_p=3c_p=0.
$$
Hence $c_p=0$. The first $p$ columns of the last $p$ rows form $D_{p-1}(n+1)$, so induction forces every other coefficient to vanish. The last index of the block is $K+p$, proving Theorem 2.

## 10. Correspondence with the Lean source

| Argument | Declarations in the namespace `OrbitRank.Collatz` |
|---|---|
| §1 Main results and bit length | `rec260.startV3`, `run.indepV3`, `run.squareV3`, `run.linearV3`, `run.bitRankV3`, `run.uniformV3` |
| §2 Product obstruction | `pulseV3.barrier` |
| §3 Minimal order, available rows and zero roots | `leastV3.pivot`, `lawV3.transport`, `lawV3.select`, `lawV3.noHead`, `lawV3.strip` |
| §4 One shift and iterated shifts | `weight294`, `primitiveV3.raise`, `primitiveV3.iterate`, `depV3.small`, `depV3.budget` |
| §5 Affine decomposition and separation | `rise262.form287`, `opV3.split`, `lawV3.split` |
| §6 Quotients and transfer of minimal order | `opV3.divide`, `lawV3.quotient`, `leastV3.transfer`, `lawV3.residual` |
| §7 A common recurrence and cancellation of powers of two | `lawV3.steps`, `lawV3.compare`, `oddV3.factor`, `highV3.dvd`, `lawV3.limit`, `lawV3.impossible` |
| §8 Last valid rows and consecutive blocks | `act242.trim249`, `indep250.nestedV2`, `run.indepV3`, `run.squareV3` |
| §9 First attainment of the boundary | `run.lowerWindowV3`, `run.firstSquareV3`, `run.exactWindowV3` |

The source locations of the main theorems are listed below. The finite rank bounds establish neither descent nor the original Collatz conjecture.

---

## Formal proof and axiom dependencies

The [complete Lean file](../../Results/OrbitRank.lean) contains 280 theorems in 5033 lines, including the definitions, intermediate results and proofs of the main statements. It uses Lean 4.36.0 with its implicit standard prelude. It has no explicit imports and requires no other project file, external package or computational certificate.

Lean reports exactly three axioms for each principal theorem listed below. The file introduces no additional axioms.

| Lean name | Role |
|---|---|
| `propext` | Logically equivalent propositions are equal. |
| `Classical.choice` | A nonempty type admits a chosen element. |
| `Quot.sound` | Related elements have equal images in the quotient. |

### Where to find the proofs

[`rec260.startV3`](../../Results/OrbitRank.lean#L4753) · [`run.indepV3`](../../Results/OrbitRank.lean#L4785) · [`run.squareV3`](../../Results/OrbitRank.lean#L4807) · [`run.bitRankV3`](../../Results/OrbitRank.lean#L5006) · [`run.exactWindowV3`](../../Results/OrbitRank.lean#L4992) · [`run.uniformV3`](../../Results/OrbitRank.lean#L5024)

Short names refer to the namespace `OrbitRank.Collatz`. See [Challenge.lean](../../Challenge.lean) for the common statements and [Solution.lean](../../Solution.lean) for the proofs. Compile this module from the repository root.

```text
lake env lean -j2 -DwarningAsError=true Results/OrbitRank.lean
```

To display the transitive axiom dependencies, append these commands to a working copy of the file and run Lean again.

```lean
#print axioms OrbitRank.Collatz.rec260.startV3
#print axioms OrbitRank.Collatz.run.indepV3
#print axioms OrbitRank.Collatz.run.squareV3
#print axioms OrbitRank.Collatz.run.bitRankV3
#print axioms OrbitRank.Collatz.run.exactWindowV3
#print axioms OrbitRank.Collatz.run.uniformV3
```

Source file SHA-256　`c31b98a7b783462b94da33a33450ff11bfda651a840ad94950e6902c174a3bbe`
