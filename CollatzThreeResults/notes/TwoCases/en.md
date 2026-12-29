# Exactly Two Paradoxical Collatz Segments Have No Drop Below One Third of an Earlier Value

**Xinyi Yang**

Collatz · V3 collection · Paper 2 · [Full Lean source, v2](../../Results/TwoCases.lean) · [中文证明](zh.md)

## Theorem

Let $X_0=x>2$ be an integer. Write $T(y)=y/2$ for even $y$ and $T(y)=(3y+1)/2$ for odd $y$, and put $X_i=T^i(x)$. Let $g_i$ count the odd inputs in the first $i$ steps, and set $C_i=3^{g_i}/2^i$. Then
$$
 C_n<1,\quad X_n\ge x,\quad X_i\le3X_j\quad(0\le i\le j\le n)
 \quad\Longleftrightarrow\quad (x,n)\in\{(9,8),(18,8)\}.
$$
The first two conditions define a paradoxical segment here. The third condition bounds drops in the forward direction and places no upper bound on subsequent growth. The statement allows all lengths and permits repeated values.

Both examples appear in Rozier and Terracol, arXiv:2502.00948v5, Appendix C, p. 23. The question addressed here is exhaustiveness under the directional restriction. The trajectories are
$$
 9,14,7,11,17,26,13,20,10,\qquad
 18,9,14,7,11,17,26,13,20.
$$
In both cases $C_8=243/256$. Direct inspection proves the reverse implication. The forward implication is one direction of `complete172`. Sections 1–6 use a shortest counterexample. Sections 7–8 give a short witness to a drop and a classification for different thresholds. Section 2 exploits minimality to simplify the more general first-exit argument in the Lean file. The file includes the finite verifications required for the formal proof.

## 1. A shortest exception and a count of short words

Suppose there is another example and choose one of least length $n$. Every value exceeds 2, since the orbit cannot escape $\{1,2\}$ after entering it. The values $X_0,\ldots,X_{n-1}$ are distinct. Indeed, if $X_i=X_j$ for $i<j<n$, the multiplier of this segment cannot equal 1 by coprimality, and cannot exceed 1 because the additive term is nonnegative and the starting value is positive. The segment would then be a shorter paradoxical segment satisfying the same directional bound. Both listed examples end strictly above their starting values, so neither accounts for this equality. This argument leaves open $X_n=X_0$.

**Short-word lemma.** Consider binary words of length $w$. Suppose that, on any interval of positions common to two words, their numbers of ones differ by at most 1. There are at most $w+1$ distinct words. To prove this, let $P_j,Q_j$ denote prefix sums of two words with $P_0=Q_0=0$. The values $P_j-Q_j$ at any two indices differ by at most 1. They therefore all belong to $\{0,1\}$ or all to $\{-1,0\}$. The prefix vectors are totally ordered coordinatewise. Along the resulting ordering of distinct words, $\sum_{j=1}^wP_j$ strictly increases, and its total range is at most $w$. This proves the lemma, formalized as `Compatible68.population`.

Suppose every segment of length at most $w$ within indices $b,\ldots,b+2w+1$ has multiplier in $(1/3,3]$. Two equal-length multipliers have ratio less than 9 in either direction, so their odd-step counts differ by at most one. Read $w$ parity bits at each of the $w+2$ starting indices from $b$ to $b+w+1$. If the starting values are distinct and below $2^w$, this contradicts the lemma. Indeed, two starts giving the same parity word are congruent modulo $2^w$. The difference of their final values is $3^a/2^w$ times the initial difference, where $a$ is the common odd-step count.

## 2. Transferring the height restriction to all segment multipliers

For a start $y$ let $c_i$ be its prefix multiplier. Whenever $c_j>1/3$ for $0\le j<i$, dividing each step by its cumulative multiplier gives
$$
 \frac{T^i(y)}{c_i}
 =y+\sum_{\substack{0\le j<i\\T^j(y)\ {\rm odd}}}\frac1{3c_j}\le y+i.
 \tag{1}
$$

Suppose a subsegment has multiplier at most $1/3$. Choose a shortest one, of length $t$ and starting value $y$. Equality is impossible since 2 and 3 are coprime. Every nonempty proper prefix has $1/3<c_j<1$. The lower bound follows by minimality, and the upper bound follows since the remaining proper suffix has multiplier greater than $1/3$. Thus every segment in the first $t-1$ steps has multiplier in $(1/3,3)$.

Put $m=\lfloor\log_2 y\rfloor$. Choose $w=m+2$ for $m\ge29$ and $w=31$ otherwise. If $t>2w+1$, all $w+2$ starts in Section 1 precede the last value of the original orbit segment. By (1) and $c_j\le1$, their values are at most $y+w+1<2^w$. The short-word lemma gives a contradiction. Thus $t\le2w+1$.

For $m\ge29$ we have $t\le2m+5$. The appendix gives a $D$ such that
$$
 (D+1)3^{g_t(y)+1}\le D2^t,\qquad Dt<y.
$$
For $29\le m<4096$ take $D=62404$, using $t\le8196$, $3^{8193}>2^{8196}$ and $8196D<2^{29}$. For $m\ge4096$ take $D=(4m)^{164}$, using $t<4m$ and $(4m)^{165}\le2^m$. The latter inequality holds at 4096. It persists since $(1+1/m)^{165}$ decreases with $m$ and $4097^{165}<2\cdot4096^{165}$. Substitution in (1) gives $3T^t(y)\le D(y+t)/(D+1)<y$, contradicting the directional restriction.

For $m<29$ only $1\le t\le63$ is needed. Every nonempty proper prefix must satisfy $3^{g_j}<2^j<3^{g_j+1}$, which forces the interior bits uniquely. Maintain the least representative $r>2$, its current value $z=T^j(r)$, and $h=2^j$, $s=3^{g_j}$. All starts and current values for that word are $r+hd,z+sd$ with $d\ge0$. Initially $(r,z,h,s)=(3,3,1,1)$.

A lower exit can occur only on an even step with $3s<2h$. If $z$ is odd, replace the pair by $(r+h,z+s)$ to test the even step. Otherwise keep the pair. Check $3v/2<u$ for the resulting least pair $(u,v)$. Increasing the start by $2h$ increases the final value by $s$, preserving the inequality. To continue along the interior path, take an odd step when $3s<2h$ and an even step when $3s>2h$. The new multiplier is respectively $3s/(2h)$ or $s/(2h)$. In each case it lies in $(1/3,1)$ and the other choice leaves the interval. Equality $3s=2h$ is impossible. All 39 possible lower exits pass the check in Appendix 4. The Lean theorem `Safe83.lower89` obtains the lower bound in a more general setting through `first89` and `Boundary89.real`.

We have established for every subsegment of the putative exception that
$$
 C_j/C_i>1/3\qquad (0\le i\le j\le n).
 \tag{2}
$$

## 3. Bounds relating the starting value and the length

By (2) and $C_n<1$ every $C_i<3$. Applying (1) and $X_n\ge x$ gives
$$
 X_i<3(x+n),\qquad x(2^n-3^{g_n})\le n3^{g_n}\le n2^n .
 \tag{3}
$$
If $(D+1)3^{g_n}\le D2^n$, then $x\le Dn$. Length zero gives multiplier 1. At length one only an even step can contract, and its final value is below $x$. For length two, contraction permits at most one odd step and the final value is at most $(3x+2)/4<x$. Thus $n\ge3$. The power separation estimate in Appendix 1 now gives $x\le n^{165}$.

We also need $x<2^n$. For $3\le n\le11$, one checks $3^{g_n}+n\le2^n$ for the largest possible $g_n$ with $3^{g_n}<2^n$. The stronger inequality in (3) gives $x\le 3^{g_n}<2^n$. For $12\le n\le40$ and $41\le n\le4096$ use $D=212$ and $62404$, respectively, with $Dn<2^n$. For larger $n$ we have $n^{165}<2^n$. See `Miss120.least`.

## 4. Every short block forces a jump in the multiplier

Choose $w$ with $3(x+n)\le2^w$. Let $D$ satisfy the following implication for $0\le a\le d\le w$.
$$
 2^d<3^a\quad\Longrightarrow\quad (D+1)2^d\le D3^a .
$$
In each block with $b+2w+1<n$, some segment of length at most $w$ has multiplier strictly larger than 3. Otherwise (2), (3) and Section 1 give a contradiction. Apply the displayed implication with the odd-step count of this segment reduced by one. Its multiplier is at least $3(1+1/D)$.

If the preceding chosen endpoint has multiplier $C_j$, the next chosen segment starts at some $i\ge j$ and $C_i>C_j/3$. Its endpoint multiplier exceeds $(1+1/D)C_j$. Starting at $C_0=1$, the gain is at least $1/D$ each time. Use blocks beginning at $b=k(2w+1)$. The selected segment in each block has positive length, and adjacent selections may share an endpoint. If $n>2D(2w+1)$, we can fit $2D$ such blocks. A prefix multiplier would reach 3, a contradiction. Hence
$$
 \boxed{n\le2D(2w+1)} .
 \tag{4}
$$
This is the key argument in `over172` and `count172`.

## 5. Reduction to a finite range of starting values

Suppose $n\ge2^{4096}$. Set $b=\lfloor\log_2 n\rfloor+1$, $t=\lfloor b/256\rfloor$ and $w=165b+3$. This width suffices by the bounds of Section 3. Appendix 1 permits $D=w^{164}$. Since $t\ge16$, induction gives $b<256(t+1)\le2^t$. From $w\le256b$ and (4) we obtain the contradiction
$$
 n\le6w^{165}<2^{3+165(8+t)}\le2^{256t-1}\le2^{b-1}\le n.
$$
Thus $n<2^{4096}$. Use the following choices successively in (4). Each bound supplies the next admissible width.

| $w$ | $D$ | Upper bound for $n$ |
|---:|---:|---:|
|675843|1590293516|4299158143522984|
|8583|62404|2142578936|
|96|1224|472464|
|63|212|53848|

The first two rows use $x\le n^{165}$ with $n<2^{4096}$ and $n<2^{52}$, respectively. After the second row $4n\le9\cdot10^9$. Appendix 3 gives $x\le10^{10}\cdot630138897 n$, whence $3(x+n)<2^{96}$. After the third row $4n\le15000000$. We obtain $x\le16000000\cdot301994 n$ and $3(x+n)<2^{63}$. Finally the bound from below for the gap, with $D=4\cdot190537$, yields
$$
 x\le4\cdot190537\cdot53848=41040145504=:B.
$$
These steps correspond to `Trap172.first` through `Trap172.seed`.

## 6. Exhaustive finite decision

Start with the root state $(r,y,h,s,m)=(0,0,1,1,1)$. At depth $i$ a path representing a real orbit satisfies
$$
 x=r+hd,\quad X_i=y+sd,\quad h=2^i,\quad s=3^{g_i},\quad
 m=\max_{0\le j\le i}2^{i-j}3^{g_j},
$$
where $d\ge0$ and $0\le r<h$. Prune a node if $r>B$, $m\ge3h$ or $m\ge3s$. The starting-value bound rules out the first condition on a counterexample path. The inequalities $C_j<3$ and (2) rule out the other two. At every remaining node check
$$
 r>2,\ y\ge r,\ s<h\quad\Longrightarrow\quad
 (r=9\ \text{or}\ r=18)\ \text{and}\ h=256 .
$$
Split on the low bit of $d$ to take $(a,b)=(r,y)$ or $(r+h,y+s)$. The remaining quotient is multiplied by $2s$ and leaves the parity of $b$ unchanged. Take $s'=s$ for even $b$ and $s'=3s$ for odd $b$. Pass to $(a,T(b),2h,s',\max(2m,s'))$. Together the children exhaust all possible starts.

Use depth 57 as the certificate cutoff. At that depth only nodes already eligible for pruning are allowed. The Lean kernel evaluates the complete tree in `tree171`. The recursion in Appendix 4 counts 36,982 retained nodes and 36,983 pruned nodes. If an exception had length at least 57, its path would survive the first 57 steps, contrary to the certificate. If it ended earlier, the bound $x<2^n$ would force the quotient at its endpoint to be zero. Then $r=x$ and $y=X_n$, so the node check would identify one of the two known examples. Both possibilities are impossible. This proves the theorem.

The depth 57 is a verified cutoff for this search. The argument imposes no initial length bound on general paradoxical segments and does not classify all segments that do contain a drop below one third.

## 7. A short witness for every other paradoxical segment

**Corollary (`lowerExitV2`, `Paradox170.localDropV2`).** Except for the two listed cases, every paradoxical segment contains indices $i,t$ with $i+t\le n$ such that, writing $y=X_i$ and $c_j=3^{g_j(y)}/2^j$, one has
$$
 0<t\le2\lfloor\log_2 y\rfloor+6,\qquad
 1/3<c_j<1\quad(0<j<t),\qquad c_t<1/3,\qquad 3X_{i+t}<y.
$$
The height in the bound belongs to the starting point of the witness. The position $i$ may depend on the segment.

**Proof.** By the classification there is a strict drop below one third of an earlier value. More generally, within any such drop starting above 2 choose a shortest subsegment $Z_0=y,\ldots,Z_t$ with $3Z_t<y$. Positivity gives $y\ge4$. For $0<j<t$ we have $y/3\le Z_j\le y$. A value above $y$ would allow a later start. The first $t$ values are distinct, since a repetition would bring the final value forward by determinism. From $Z_j\ge c_j y$ we obtain $c_t<1/3$ and $c_j<1$ for nonempty proper prefixes, with equality excluded by coprimality.

Let $l$ be the first position with $c_l<1/3$. Put $m=\lfloor\log_2 y\rfloor$ and $w=m+2$. If $l>2w+1$, every segment in the first $2w+1$ steps has multiplier in $(1/3,3)$ since all the prefix multipliers lie in $(1/3,1]$. The first $w+2$ starts are distinct and at most $y<2^w$, contradicting Section 1. Thus $l\le2w+1$. When $m<29$ this is within the 63-step check of Section 2. For $m\ge29$ the power gap argument applies. Either way $3Z_l<y$, whence $l=t$ by minimality. This proves the stated bound.

**The formal proof.** The lemma `first89` finds the first positive exit time from $(1/3,1)$ for the multiplier. By `Boundary89.real` all intermediate positive-time heights lie strictly in $(y/3,y)$, so the exit occurs by the given endpoint. A lower exit is the witness. At an upper exit the new starting value exceeds $y$, the same endpoint still gives a strict drop below one third, and the remaining length is smaller. Strong induction on the length proves `lowerExitV2`. Translate the segment supplied by `drops172` using `run_add`. The two arguments need not choose the same witness.

## 8. Exact thresholds for the directional restriction

Let $a,b$ be nonnegative integers with $b>0$ and $\rho=a/b\le3$. Replace the restriction by $bX_i\le aX_j$ for all $0\le i\le j\le n$. For $R_j=\max_{i\le j}X_i$, the largest directional ratio is $\max_j R_j/X_j$. The two trajectories give the following values.

| Start | Running maxima | Maximizing pair $(i,j)$ | Largest ratio |
|---:|---|---|---:|
| 9 | 9, 14, 14, 14, 17, 26, 26, 26, 26 | $(5,8)$ | $26/10=13/5$ |
| 18 | 18, 18, 18, 18, 18, 18, 26, 26, 26 | $(0,3)$ | $18/7$ |

Since $\rho\le3$, the theorem `complete172` restricts the candidates to those two examples. Comparing the ratios gives `thresholdsV2`.

- For $0\le\rho<18/7$ there are no examples.
- For $18/7\le\rho<13/5$ only $(18,8)$ remains.
- For $13/5\le\rho\le3$ the examples are exactly $(18,8)$ and $(9,8)$.

The lower endpoints are included. Lean verifies rational thresholds by cross multiplication. The table gives the same conclusion for real thresholds, which are not used in the formalization. No maximality claim is made for the constant 3.

## Appendix. Separation of powers and numerical parameters

This appendix gives an integral proof. The Lean theorems `power_separation` and `reverse_separation` use finite rational sums and error estimates in place of the integral limit. Both arguments use the same kernel and the same separation between integers. No external bound for logarithmic forms is required.

### 1. Arbitrarily large exponents

For integers $t\ge2$ and $g\ge0$,
$$
 2^t\le t^{164}|2^t-3^g|.
 \tag{A}
$$
Consequently, for $1\le i\le w$ and $w\ge2$, multiplying the smaller of $2^i,3^g$ by $1+w^{-164}$ gives at most the larger. The case $i=1$ is immediate. For $2\le t\le1640$ one has $2^t\le t^{164}$, as is seen by splitting at $2\le t\le164$, $165\le t<1024$ and $1024\le t\le1640$. Since the powers differ by at least one, (A) follows in this range. If $g>t$ or $2g<t$, the larger power is at least twice the smaller. It remains to take $t\ge1641$ and $g\le t\le2g$. Put $u=2g-t$ and $v=t-g$. Then $u+v=g$ and $2^t=2^u4^v$.

#### The kernel and its denominators

For a positive integer $s$ use the rational function
$$
 P(x)=\frac{(x-2)^2(x-3)^3(x-4)^2(5x-12)}{x^4}.
$$
On $[2,4]$ we have $|P(x)|\le1/300$. For a finite check, take adjacent entries $a,b$ in $16,18,26,29,32$ and substitute $x=(a+bz)/(8+8z)$ for $z\ge0$. Multiply $x^4$ and $300x^4P(x)$ by $(8+8z)^8$. Each coefficient of the first polynomial dominates the absolute value of the corresponding coefficient of the second. The comparison follows by convolution of the integer linear factors. The leading terms or continuity cover the right endpoint.

Let
$$
 H(X,Y)=Y^4+35Y^3+531Y^2+4561Y+24260+6819X+1187X^2+117X^3+5X^4.
$$
Expansion gives $H(-x,-12/x)=P(x)$. If $2^t>3^g$ take $F=(3-x)P^{2s}$, otherwise take $F=(4-12/x)P^{2s}$. The corresponding bivariate polynomials are $(3+X)H^{2s}$ and $(4+Y)H^{2s}$ with nonnegative coefficients. Under the substitution, $XY=12$. Thus the constant Laurent coefficient $A$ is a positive integer. Evaluation of the bivariate polynomials at $(3,4)$ gives
$$
 0<A\le8\cdot88200^{2s}.
$$
After eliminating $XY$, all other terms are integer multiples of $x^j$ or $(12/x)^j$, with $1\le j\le8s+1$. Let $D$ be the least common multiple of $1,\ldots,8s+1$. Since $a,b,12/a,12/b$ are integers for $a,b\in\{2,3,4\}$, termwise integration gives
$$
 D\int_a^b F(x)\frac{dx}{x}-DA\log(b/a)\in\mathbb Z.
$$

We have $D\le4^{8s+1}$. Indeed, write $L_n=\operatorname{lcm}(1,\ldots,n)$ and $k=\lceil n/2\rceil$. Comparing prime powers yields $L_n\mid L_k\binom nk$. If the largest power $\ell^a\le n$ of a prime exceeds $k$, then $\ell^{a-1}\le k$, and the factorial valuation formula contributes 1 at level $\ell^a$ and nonnegative terms elsewhere. For even $n$ use $\binom nk\le2^n$. For odd $n>1$ the two central coefficients are equal, so $\binom nk\le2^{n-1}$. Induction starting at $L_1=1$ gives $L_n\le4^n$.

#### A sign argument for a nonzero integer

Write $I(a,b)=\int_a^b F(x)\,dx/x$, $X=\max(2^t,3^g)$ and $Y=\min(2^t,3^g)$. If $2^t>3^g$, set $J=vI(3,4)-uI(2,3)$. Otherwise set $J=uI(2,3)-vI(3,4)$. The signs of the kernel and the bound $|F|\le2/300^{2s}$ give
$$
 -2g/300^{2s}\le J\le0,\qquad DJ-DA\log(X/Y)\in\mathbb Z_{<0}.
$$
The absolute value of this integer is at least 1, so $1\le DA(X-Y)/Y+2Dg/300^{2s}$.

Set $z=\lfloor\log_2t\rfloor$ and $s=\lceil9(z+5)/4\rceil$. Since $4\cdot256^9\le300^9$, we have $(300/256)^{2s}\ge2^{z+5}$. Using $D\le4\cdot256^{2s}$ and $g\le t<2^{z+1}$ gives $2Dg/300^{2s}\le1/2$. Hence
$$
 Y\le2DA(X-Y),\qquad 2DA\le2^{6+49s},
$$
where we used $(256\cdot88200)^2\le2^{49}$. For $z=11$ one has $s=36$ and $6+49s=1770<1804$. For $z\ge12$, the bound $s\le(9(z+5)+3)/4$ yields $6+49s<164z$. The integer exponent leaves at least one bit to spare, so $1+2DA\le t^{164}$. For $z=10$ and $t\ge1641$ we have $s=34$ and check $1+2^{1672}\le1641^{164}$ directly. Consequently $2^t\le X\le(1+2DA)(X-Y)$, proving (A).

### 2. Stronger bounds on finite ranges

Suppose $0<H<q$, $\gcd(p,q)=1$ and
$$
 4H|2^p-3^q|\le\min(2^p,3^q).
$$
For $0\le a\le H$, $i\ge0$ and $3^a\ne2^i$, the ratio of the larger power to the smaller is at least $1+1/(4q)$. Otherwise $|a\log3-i\log2|<1/(4q)$. Together with $|q\log3-p\log2|\le1/(4H)$ this gives $|(pa-iq)\log2|<1/2$. Since $\log2>1/2$, we obtain $pa=iq$, whence $q\mid a$. This forces $a=i=0$, a contradiction. The Lean proof `gap_by_frame` uses integer comparisons.

| $H$ | $p$ | $q$ | $4q$ |
|---:|---:|---:|---:|
|675843|630138897|397573379|1590293516|
|8192|24727|15601|62404|
|96|485|306|1224|
|40|84|53|212|
|53848|301994|190537|762148|

The same test succeeds at $H=8583$ with the second pair, as used in the second round in Lean. Alternatively, extend that row to the upper estimate at $w=8583$ for $a>8192$ by $3^{8193}>2^{8584}$. For the fourth row and $w=63$ use $212\cdot3^{41}\ge213\cdot2^{63}$ if $a>40$.

### 3. Intervals that reduce the upper bound on the starting value

Suppose $r=3^q/2^p$, $1/U\le1-r\le1/L$, $4n\le L$ and $3^g<2^n$. Then $pg\le nq$. Otherwise
$$
 (3^g/2^n)^p=3^{pg-nq}r^n\ge3(1-n/L)>1,
$$
a contradiction. Thus $(3^g/2^n)^p\le r^n\le r$ since $n>0$. Applying $1-u^p\le p(1-u)$ gives $1-3^g/2^n\ge1/(pU)$. If $x(2^n-3^g)\le n2^n$, it follows that $x\le pUn$. This is `PowerBracket.limit`.

| $q$ | $p$ | $L$ | $U$ |
|---:|---:|---:|---:|
|397573379|630138897|9000000000|10000000000|
|190537|301994|15000000|16000000|

Compare the powers directly for the second row. For the first use
$$
 (q,p)=2065(190537,301994)+37(111202,176251).
$$
After scaling the two smaller ratios by $10^{18}$, respective lower bounds are $999999935492499308$ and $1000003600219653212$. Add 1 to each for upper bounds. Check the intervals by integer cross multiplication and raise the endpoints to the indicated powers before multiplying. Since $L\ge4H+1$, the first row also supplies the first approximating pair of Appendix 2.

### 4. Reproducing the finite checks

The following code implements the 63-step check in Section 2 and the exhaustive tree in Section 6. All variables are integers and `//` denotes integer division. The Lean file proves the required statements independently of this code.

```python
r, z, h, s, checks = 3, 3, 1, 1, 0
for t in range(1, 64):
    if 3*s < 2*h:
        u, v = (r, z) if z % 2 == 0 else (r+h, z+s)
        assert v % 2 == 0 and 3*(v//2) < u
        checks += 1
    bit = int(3*s < 2*h)
    if z % 2 != bit:
        r, z = r+h, z+s
    z = (3*z+1)//2 if bit else z//2
    h, s = 2*h, s*3**bit
    assert s < h < 3*s and 3 <= r < 3+h
assert checks == 39

answers = set()
def visit(i, r, y, h, s, m):
    if r > 41040145504 or m >= 3*h or m >= 3*s:
        return (0, 1)
    assert i < 57
    if r > 2 and y >= r and s < h:
        assert r in (9, 18) and h == 256
        answers.add((r, i))
    kept, pruned = 1, 0
    for a, b in ((r, y), (r+h, y+s)):
        bit = b % 2
        c = s * 3**bit
        u, v = visit(i+1, a, (3**bit*b+bit)//2, 2*h, c, max(2*m, c))
        kept, pruned = kept+u, pruned+v
    return kept, pruned

assert visit(0, 0, 0, 1, 1, 1) == (36982, 36983)
assert answers == {(9, 8), (18, 8)}
```

---

## Formal proof and axiom dependencies

The [complete Lean file](../../Results/TwoCases.lean) contains 315 theorems in 4588 lines, including the definitions, intermediate results and proofs of the main statements. It uses Lean 4.36.0 with its implicit standard prelude. It has no explicit imports and requires no other project file, external package or computational certificate.

Lean reports exactly three axioms for each principal theorem listed below. The file introduces no additional axioms.

| Lean name | Role |
|---|---|
| `propext` | Logically equivalent propositions are equal. |
| `Classical.choice` | A nonempty type admits a chosen element. |
| `Quot.sound` | Related elements have equal images in the quotient. |

### Where to find the proofs

[`complete172`](../../Results/TwoCases.lean#L4474) · [`drops172`](../../Results/TwoCases.lean#L4485) · [`Paradox170.localDropV2`](../../Results/TwoCases.lean#L4531) · [`thresholdsV2`](../../Results/TwoCases.lean#L4560)

Short names refer to the namespace `TwoCases.Collatz`. See [Challenge.lean](../../Challenge.lean) for the common statements and [Solution.lean](../../Solution.lean) for the proofs. Compile this module from the repository root.

```text
lake env lean -j2 -DwarningAsError=true Results/TwoCases.lean
```

To display the transitive axiom dependencies, append these commands to a working copy of the file and run Lean again.

```lean
#print axioms TwoCases.Collatz.complete172
#print axioms TwoCases.Collatz.drops172
#print axioms TwoCases.Collatz.Paradox170.localDropV2
#print axioms TwoCases.Collatz.thresholdsV2
```

Source file SHA-256　`ddb2e43ab11e2be920b782a54af07ccae6fe7adf58124ca86bde778c4b12e26d`
