# 复现图样计数与重复差集的有界间隙

**摘要**　设 $A\subseteq\mathbb N$。在 $k$ 个两两不交的长 $L$ 整数区间的并集上，计数可平移至 $A$ 中任意远处的非空子集。若存在正整数 $L,k$，使任意选取的这类区间上的计数均大于 $k(2^L-1)$，则 $A$ 的重复差集具有有界间隙。

**关键词**　重复差集，复现图样，有界间隙

## 1　记号与主定理

设 $\mathbb N=\{0,1,2,\ldots\}$，$A\subseteq\mathbb N$。定义重复差集

$$
D(A)=\bigl\{d\in\mathbb Z:\#\{(a,b)\in A^2:a-b=d\}=\infty\bigr\}.
$$

称 $D\subseteq\mathbb Z$ 的间隙有界，若存在正整数 $M$，使得对每个 $z\in\mathbb Z$ 均有 $D\cap[z,z+M)\ne\varnothing$。以下区间均取整数点。

对有限集 $T\subseteq\mathbb N$，记 $u+T=\{u+x:x\in T\}$。称 $T$ 在 $A$ 中复现，记作 $T\prec A$，若

$$
\forall C\in\mathbb N\quad \exists u\in\mathbb N,\qquad u\ge C,\quad u+T\subseteq A.
$$

对有限集 $F\subseteq\mathbb N$，定义其上的复现图样族及图样数为

$$
\mathcal P_A(F)=\{T\subseteq F:T\ne\varnothing,\ T\prec A\},
\qquad N_A(F)=|\mathcal P_A(F)|.
$$

给定正整数 $L$，记 $I_L(s)=[s,s+L)$。对有限集 $S\subseteq\mathbb N$，记 $F_L(S)=\bigcup_{s\in S}I_L(s)$。

**定理 1.**　若存在正整数 $L,k$，使得对每个满足 $|S|=k$ 且各 $I_L(s)$ 两两不交的 $S\subseteq\mathbb N$，均有

$$
N_A(F_L(S))>k(2^L-1),
$$

则 $D(A)$ 的间隙有界。

## 2　证明

**引理 1.**　若 $T\in\mathcal P_A(F)$，则 $T-T\subseteq D(A)$。

**证明**　取 $x,y\in T$。由复现性，存在任意大的 $u$ 使 $u+x,u+y\in A$。不同的 $u$ 给出不同的有序对 $(u+x,u+y)$，其差均为 $x-y$。故 $x-y\in D(A)$。$\square$

**引理 2.**　设 $D\subseteq\mathbb Z$，$D=-D$，且 $D$ 的间隙无界。任给正整数 $L,k$，存在 $k$ 元集 $S\subseteq\mathbb N$，使各 $I_L(s)$ 两两不交，且对任意 $s,t\in S$、$s<t$，均有

$$
\bigl(I_L(t)-I_L(s)\bigr)\cap D=\varnothing .
$$

**证明**　先证对每个 $R\in\mathbb N$，存在整数 $b>R$ 使 $[b-R,b+R]\cap D=\varnothing$。取一个与 $D$ 不交、含 $4R+4$ 个连续整数的区间。其中至少有 $2R+1$ 个连续正整数或 $2R+1$ 个连续负整数。后一情形将区间关于原点反射，由 $D=-D$ 可知反射后的区间仍与 $D$ 不交。取所得 $2R+1$ 个连续正整数的中点为 $b$ 即可。

从空集开始归纳。设已选取有限个满足条件的起点，组成 $S$。令

$$
R=\max(S\cup\{0\})+L,
$$

并按上段选取 $b$。所有已选区间均包含于 $[0,R)$，而 $b>R$，故新区间 $I_L(b)$ 与各旧区间不交。对每个 $x\in F_L(S)$ 和 $y\in I_L(b)$，由 $L\le R$ 得

$$
b-R\le y-x\le b+R.
$$

于是 $y-x\notin D$。将 $b$ 加入 $S$ 即完成归纳步骤。$\square$

**定理 1 的证明**　取满足定理假设的 $L,k$。反设 $D(A)$ 的间隙无界。交换有序对的两个分量可得 $D(A)=-D(A)$。对 $D(A)$ 应用引理 2，取相应的起点集 $S$。

若某个 $T\in\mathcal P_A(F_L(S))$ 同时与两个不同的区间相交，从这两个交集中各取一点。由引理 1，二者之差属于 $D(A)$，与引理 2 矛盾。故每个复现图样均包含于唯一一个区间。每个区间有 $2^L-1$ 个非空子集，从而

$$
N_A(F_L(S))
\le\sum_{s\in S}\bigl(2^{|I_L(s)|}-1\bigr)
=k(2^L-1).
$$

这与定理假设矛盾。故 $D(A)$ 的间隙有界。$\square$
