# 真实 Collatz 轨道的有限汉克尔秩与线性窗口

**杨信宜**

Collatz 三项成果 · V3 合集 · 第 3 项 · [完整 Lean 源码 v3](../../Results/OrbitRank.lean) · [English proof](en.md)

## 1　结论及其适用范围

令 $X_0=x\in\mathbb N$，$X_{i+1}=X_i/2$（偶数）或 $(3X_i+1)/2$（奇数）。窗口 $[0,M]$ 有 $M+1$ 个样本，$E$ 为前移算子。记
$$
 H_p(M)=(X_{i+j})_{0\le i\le M-p,\ 0\le j\le p},\qquad
 D_p(n)=(X_{n+i+j})_{0\le i,j\le p}.
$$
矩阵均用真实高度。本文不对偶步权重矩阵作结论。秩取有理数域上的秩。对本题的整数矩阵，整右核为零等价于列无关，因有理关系可清分母。Lean 直接使用整右核。

**定理 1（线性窗口）**　设 $x\le 2^K$ 且 $K+32p\le M$。

1. 若 $p\ge1$，$c_0,\ldots,c_p\in\mathbb Z$，$c_p\ne0$，且
$$
 \sum_{j=0}^p c_j X_{i+j}=0\qquad (0\le i\le M-p),
$$
则 $x\le 2^{64p}$。对 $c_0$ 和系数大小没有限制。
2. 若 $2^{64p}<x$，则 $H_p(M)$ 列无关，并有某个 $n+2p\le M$ 使 $D_p(n)$ 可逆。这里允许 $p=0$。

若 $x>1$ 有 $K=\lfloor\log_2 x\rfloor+1$ 位，取 $p=\lfloor(K-2)/64\rfloor$。此时 $2^{64p}<x$，故在末下标 $K+32p\le K+\lfloor K/2\rfloor$ 以内可取到大小为 $p+1$ 的可逆连续方阵。保证的阶随位长线性增长。

**定理 2（窗口下界）**　若 $1\le p\le K$，取 $x=2^K$，则
$$
 \exists n,\quad n+2p\le M,\quad D_p(n)\text{ 可逆}
 \quad\Longleftrightarrow\quad K+p\le M .
$$
因此在 $p>0,\ 64p<K$ 时，令 $M_*(K,p)$ 是对所有 $2^{64p}<x\le2^K$ 一致保证定理 1 第 2 项的最小末下标，则
$$
 K+p\ \le\ M_*(K,p)\ \le\ K+32p .
$$
特别地，在这个范围内，超过 $K$ 的额外长度在数量级上恰为 $p$。这里的 $K$ 是指数上界，可以比二进制位长小一，例如 $x=2^K$。

**与 v2 的关系**　前版从 $M>K+8p,\ 2M\ge p(p+3)$ 得到同一递推在全程成立及 $x\le2^{3p}$。本版直接证明有限秩，去掉二次长度条件，同时把起点门槛提高至 $2^{64p}$。没有断言较低门槛下有相同的线性窗口，也没有得到线性窗口的全程延拓。下文所有阶数都是变量。

## 2　二次损耗出在哪里

v2 用两种分支的预测残差 $A_i,B_i$，由一段 $A_iB_i=0$ 预测下一项。即使省去大部分平方项，仍要控制 $\binom p2$ 个交叉项。下面给出只利用公共递推阶数时的下界。

**引理 3（一般乘积障碍）**　对每个正整数 $a$，令
$$
 u_i=\mathbf1_{a\mid i+1},\qquad v_i=\mathbf1_{a+1\mid i+1}.
$$
两者都由 $(E^a-1)(E^{a+1}-1)$ 消去，公共递推阶为 $d=2a+1$。因 $a,a+1$ 互素，$u_iv_i$ 首次非零恰在 $i=a(a+1)-1=(d^2-5)/4$。这证明前面有线性多个零加上共用一个递推式，一般不足以预测下一项。该例不要求两者恰有相同的最小多项式，也没有实现为 Collatz 残差，因而不给真实轨道提供二次下界。见 §10 的声明表。

下面利用真实轨道的两种整除性质。记 $g_i$ 为第 $0$ 至 $i-1$ 步中奇步数，$Y_i=2^iX_i$，$A_i=3^{g_i}$。本节以下 $A$ 专指奇步乘子。放大高度 $Y$ 的后段有大量因子 2，$A$ 的每个行首因子都为奇数。证明的关键是先用有限数据取出小系数，再构造与 $A$ 具有同一最小阶的高度线性组合，最后比较两者的子式。

## 3　有限行上的最小阶

对整数序列 $w$ 和 $P(Z)=\sum_{j=0}^r c_j Z^j$，称 $P$ 在 $N$ 行上消去 $w$，指 $(P(E)w)_i=0$ 对 $0\le i<N$ 成立。最高项非零时称阶为 $r$。最小阶一律按固定行数 $T$ 比较，低阶关系也只测试这 $T$ 行。

**引理 4**　设 $Q$ 阶为 $j$，在 $N$ 行上消去 $w$，$j\le T\le N$。

* 任取阶 $d\le j$ 且在前 $T$ 行消去 $w$ 的 $P$，它也在前 $N$ 行消去 $w$。事实上 $v=P(E)w$ 满足 $(Q(E)v)_i=0$ 于 $i+d<N$。从前 $T$ 个零向前推至 $v_{N-1}$，最后所用 $i=N-1-j$ 满足 $i+d<N$。若 $j=0$，逐行直接成立。
* 取 $T$ 行上的最小阶 $d\le j$。前 $T$ 行、列 $0,\ldots,d-1$ 中有一个非零 $d$ 阶子式。否则这些列有非平凡有理关系，清分母后与最小性矛盾。Lean 用逐阶余子式展开给出整关系。$d=0$ 时空子式为 1。
* 若 $T<N$ 且 $Q(0)\ne0$，则任何上述最小阶的 $P$ 都有 $P(0)\ne0$。若 $P=ZR$，则 $R(E)w$ 在第 $1,\ldots,N$ 项为零。用 $Q(E)R(E)w$ 的第 0 行，由 $d-1<N$ 和 $j\le T$ 得第 0 项也为零，违背最小性。

若原式常数项为零，先提取因子 $Z^t$，并把序列起点移至 $t$。保留全部 $N$ 行，剩下的关系首尾系数都非零。此步不假定移去的因子可逆。

## 4　从移位子式得到统一系数界

**引理 5**　设整数序列 $w$ 在 $N$ 行上有阶 $d$ 的关系，在前 $T$ 行无低于 $d$ 的关系。设 $h\ge1,\ T+h\le N$，且
$$
 |w_i|\le2^B\ (0\le i\le N+d), \qquad (d+B)d\le qh.
$$
可选同阶整数关系 $P$，仍在 $N$ 行上成立，并有 $|c_j|\le2^{d+q}$ 对所有 $0\le j\le d$ 成立。

**证明。** $d=0$ 可用常数 1。以下把系数公因子除尽，记 $L=|c_d|>0$。对长为 $d$ 的行号列表 $I$，置
$$
 \Delta(I)=\det(w_{i+j})_{i\in I,\ 0\le j<d}.
$$
若各行号 $\le N$，由行列式展开和 $d\le 2^d$ 得 $|\Delta(I)|\le U=2^{(d+B)d}$。

先证明一次移位公式。若所有行号 $\le m$ 的子式被正整数 $D$ 整除且绝对值至多 $V$，其中 $m\le N$，对所有行号 $<m$ 的 $I$ 有整数 $b_j$ 使
$$
 c_d b_j=\Delta(I)c_j,\qquad D\mid b_j,\qquad |b_j|\le2^d V . \tag{1}
$$
记 $C_j=(w_{i+j})_{i\in I}$，将 $C_0,\ldots,C_{d-1}$ 换为 $C_j-z C_{j+1}$。行展开中每一行或不动或前移一位，故每个系数都是至多 $2^d$ 个允许子式的带符号和。列展开中若某一列前移而下一列不移，出现重列。于是 $z^{d-j}$ 的系数为 $(-1)^{d-j}$ 乘以从 $C_0,\ldots,C_d$ 略去 $C_j$ 的行列式。乘 $c_d$ 并代入 $c_d C_d=-\sum_{k<d} c_k C_k$ 得 (1)，包括 $j=d$。这一步对应 `weight294`。

固定非零系数的绝对值 $J=|c_i|$。对 $0\le b\le h$，行号均 $\le N-b$ 时，同时证明
$$
 L^b\mid\Delta(I),\qquad J^b|\Delta(I)|\le (L\,2^d)^b U. \tag{2}
$$
初始显然。由 $b$ 到 $b+1$，在 (1) 取 $m=N-b,\ D=L^b,\ V=\lfloor (L\,2^d)^bU/J^b\rfloor$。对所有 $j$ 得 $L^{b+1}\mid\Delta(I)c_j$，由系数本原性得 $L^{b+1}\mid\Delta(I)$。对 $j=i$ 又得
$$
 J^{b+1}|\Delta(I)|=L J^b|b_i|\le (L\,2^d)^{b+1}U .
$$
取前 $T$ 行中的非零子式。它适用 $b=h$，且绝对值至少 $L^h$。约去该因子，得 $J^h\le2^{dh}U\le2^{(d+q)h}$，证毕。

在下文中 $T=p,\ d\le p\le n,\ h=n$。若 $B=an$，可取 $q=(a+1)p$，故系数界为 $2^{(a+2)p}$。这是对所有阶统一的估计，初始子式的指数经 $n$ 次移位后除以 $n$。

## 5　从高度关系分离奇步乘子

反设定理 1 第 1 项失败。令
$$
 k=\lfloor\log_2 x\rfloor+1,\quad n=\left\lfloor\frac{k+28p}2\right\rfloor,\quad
 N=2n+2p,\quad R=n+2p.
$$
由 $64p<k\le K+1$ 和 $p\ge1$ 得
$$
 40p\le n,\qquad k+26p<2n,\qquad n+15p<k-1,
 \qquad N+p\le k+31p\le M. \tag{3}
$$
例如 $2n\ge k+28p-1$，且 $2(n+15p)\le k+58p<2k-2$。因此 $2^{n+15p}<x\le2^k$。

原关系乘 $2^{i+p}$，得 $Y$ 的系数 $2^{p-j}c_j$，最高项仍为 $c_p$。取前 $N$ 行，最后用到的原始样本至多为 $N-1+p$。剥去 $t$ 个前导零系数，令
$$
 w_i=Y_{t+i},\qquad z_i=3^{g_{t+i}} .
$$
有 $0\le t\le p$，$w$ 在 $N$ 行上有首尾非零的阶数 $\le p$ 的关系。以 $T=p$ 应用引理 4，得最小阶 $d\le p$。因 $X_i\le2^i x$，
$$
 |w_i|\le 2^{k+2(t+i)}\le 2^{7n}\qquad (i\le N+d).
$$
最后一步用 $k<2n,\ t+i\le2n+4p,\ 8p\le n$。引理 5 给出 $N$ 行上的最小阶关系 $P$，满足
$$
 P(0)\ne0,\quad [Z^d]P\ne0,\quad |[Z^j]P|\le2^{9p}\ (0\le j\le d).
$$

对任意 $m,j\ge0$，写
$$
 2^j X_{m+j}=\alpha_{m,j}X_m+\beta_{m,j},
 \qquad \alpha_{m,j}=3^{g_{m+j}-g_m}.
$$
从 $(1,0)$ 出发，遇偶步两项不变，遇奇步更新为 $(3\alpha,3\beta+2^j)$。故 $0\le\beta_{m,j}\le 3^j-2^j\le 3^j$，其中较强的界由归纳得出，Lean 只需最后的 $3^j$。另有 $x\le 2^m X_m$。

取 $0\le i<R$，$m=t+i<n+3p$，将 $(P(E)w)_i=0$ 除以 $2^m$，得
$$
 X_m\sum_{j=0}^d P_j\alpha_{m,j}=-\sum_{j=0}^d P_j\beta_{m,j}.
$$
右端绝对值至多 $(p+1)2^{9p}3^p\le2^{12p}$，而 $2^{m+12p}<x$ 给出 $X_m>2^{12p}$。左边的整数乘子只能为零。乘 $3^{g_m}$，便有
$$
 (P(E)z)_i=0\qquad(0\le i<R). \tag{4}
$$
只在较短的 $R$ 行作此分离。没有假定更远处的高度仍然很大。

## 6　除去多余因子，保留相同的最小阶

在 $z$ 上由 (4) 及引理 4、5 取前 $p$ 行的最小阶 $r\le d$ 和 $R$ 行上的关系 $C$。因 $z_0>0$，有 $r>0$。由 $P(0)\ne0$ 得 $C(0)\ne0$，且 $C_r\ne0$。对 $i\le R+r$ 有 $|z_i|\le 2^{2(t+i)}\le 2^{3n}$，故 $|C_j|\le2^{5p}$。

写 $s=d-r$。对整数多项式作伪除法，用 $C_r$ 乘当前被除式，再减去相应倍数的 $Z^j C$ 消去最高项。经过至多 $s+1$ 步，得
$$
 uP=F C+G,\qquad u\in\mathbb Z\setminus\{0\},\quad \deg F=s,\quad G=0\ \text{或}\ \deg G<r.
$$
在 $z$ 的前 $p$ 行，$P$ 和 $FC$ 均为零，后者只需 $p+s\le R$ 行。因此由 $r$ 的最小性，$G=0$。所得是多项式恒等式，可用于 $w$，不需要将 (4) 延长。

令 $V=C(E)w$。于是 $F(E)V=0$ 在 $N$ 行上成立，且 $V$ 在前 $p$ 行无低于 $s$ 阶的关系。否则与 $C$ 相乘便给出 $w$ 低于 $d$ 阶的关系。对 $i\le N+s$，各项只用 $w$ 至 $N+s+r=N+d$，有
$$
 |V_i|\le(p+1)2^{5p+7n}\le2^{8n}.
$$
再用引理 5，取得 $N$ 行上消去 $V$ 的阶 $s$ 关系 $B$，满足 $|B_j|\le2^{10p}$。这里需要重新选择 $B$，直接使用伪商 $F$ 没有这个系数预算。若 $s=0$，取 $B=1$。

设 $W=B(E)w$。由算子交换性，$C(E)W=B(E)V$ 在 $N$ 行为零。前 $p$ 行上 $W$ 无低于 $r$ 阶的关系，否则与 $B$ 相乘又违反 $d$ 的最小性。综上，$z,W$ 具有同一首尾非零关系 $C$，在前 $p$ 行都具有最小阶 $r$。另有
$$
 \begin{aligned}
 |W_i|&\le(p+1)2^{10p}2^{k+8p}\le2^{k+19p} &&(0\le i<2p),\\
 2^{2n}&\mid W_{2n+i} &&(i\ge0).
 \end{aligned} \tag{5}
$$
第一行用 $t+i+j<4p$，第二行来自每个 $Y_{t+2n+i+j}$ 的因子 $2^{t+2n+i+j}$ 和 $B$ 的整数性。

## 7　比较不同行集上的平移子式

对长为 $r$ 的行号列表 $I$ 设
$$
 D_f(I,h)=\left|\det(f_{h+i+j})_{i\in I,\ 0\le j<r}\right|.
$$
若 $C(E)f$ 在所用各行 $h+i$ 为零，最后一列乘 $C_r$ 后代入递推，重列消失，故
$$
 |C_r|D_f(I,h+1)=|C_0|D_f(I,h). \tag{6}
$$
本式无需 $I$ 连续。由引理 4 选出行号均 $<p$ 的 $I,J$，使 $D_z(I,0)$ 和 $D_W(J,0)$ 均非零。两组行号可以不同。分别将 (6) 迭代 $n$ 和 $2n$ 次，所需行数至多 $n+p\le R$ 和 $2n+p\le N$。两端系数均非零，因而子式保持非零。交叉相乘得
$$
 D_W(J,0)\,D_z(I,n)^2=D_W(J,2n)\,D_z(I,0)^2 . \tag{7}
$$

对 $z$ 的后段，行 $i$ 提取公因子 $3^{g_{t+n+i}}$，剩余元素为从 $X_{t+n+i}$ 开始前 $j$ 步的奇步乘子，至多 $3^j\le2^{2p}$。故
$$
 D_z(I,n)=A\,D,\quad A\text{ 为奇数},\qquad 0<D\le2^{3pr}.
$$
这里用 $r!\le p^r\le2^{pr}$。对 $W$，由 (5) 得
$$
 0<D_W(J,0)\le2^{(k+20p)r},\qquad 2^{2nr}\mid D_W(J,2n).
$$
将这些式子代入 (7)，约去与 2 互素的 $A^2$，得到 $2^{2nr}\mid D_W(J,0)D^2$。被除数为正，故
$$
 2^{2nr}\le D_W(J,0)D^2\le2^{(k+26p)r}.
$$
因 $r>0$，这与 (3) 矛盾。定理 1 第 1 项得证。这里消去的是同一递推式的平移比例，从未对乘积序列作延拓。

## 8　矩形无关及连续方阵

若 $H_p(M)$ 有非零整右核向量，截去末尾的零系数，令最高非零位置为 $q\le p$。这只给出 $0\le i\le M-p$ 上的关系，故必须使用
$$
 M'=M-p+q,\qquad M'-q=M-p,\qquad M'\ge K+32q.
$$
若 $q=0$，第一行即与 $x>0$ 矛盾。否则定理 1 第 1 项给 $x\le2^{64q}\le2^{64p}$，仍矛盾。

为说明连续方阵的取得，令 $I_q(L,R)$ 表示区间 $[L,R)$ 中所有完整行 $L\le i<R-q$ 构成的 $q+1$ 列矩形无关。对 $q+t=p$，新起点 $X_t$ 满足
$$
 2^{64q}<X_t\le2^{K+t},\qquad M-2t\ge K+t+32q.
$$
下界由 $x\le2^tX_t$ 和 $t+64q\le64p$ 得出。用新起点和相对末下标 $M-2t$ 的矩形结论得到 $I_q(t,M+1-t)$。

为完整起见，说明 v2 的逐阶引理。若对每个 $q+t=p$ 都成立 $I_q(L+t,R-t)$，则有 $L\le n$ 且 $n+2p<R$ 的 $D_p(n)$ 可逆。对 $p$ 归纳。$p=0$ 时存在非零项。正阶时，在 $[L+1,R-1)$ 上由归纳取可逆的 $D_{p-1}(a)$，于是 $L<a\le b=R-2p$。若所有 $L\le j<b$ 的 $D_p(j)$ 奇异，取 $D_p(a-1)$ 的非零核向量 $c$。左下与右上两个交叉块都是 $D_{p-1}(a)$，故 $c_0c_p\ne0$。

记 $v_i=(X_i,\ldots,X_{i+p-1})$。起初在 $[a,a+p)$，$v_i$ 构成基，且补上下一坐标的长行与 $c$ 点积均为零。若性质成立于 $[s,s+p)$ 且 $s<b$，则 $D_p(s)$ 的前 $p$ 行独立，整体奇异，故最后一行仍由 $c$ 消去。由 $c_p$ 解出下一坐标，$c_0\ne0$ 使移位可逆，因而下一组 $p$ 个向量仍成基。向左则取 $D_p(s-1)$ 的后 $p$ 行并反演移位。于是性质对每个 $L\le s\le b$ 均成立。对每个 $L\le i<R-p$，取 $s=\min(i,b)$ 即覆盖该行，得到与 $I_p(L,R)$ 矛盾的共同关系。取 $L=0,\ R=M+1$ 完成定理 1。

## 9　二幂起点给出精确边界

从 $x=2^K$ 出发，有 $X_i=2^{K-i}$ 对 $0\le i\le K$ 成立，$X_{K+1}=2$。若 $M<K+p$，所有完整行号均 $<K$，所以 $(-1,2,0,\ldots,0)$ 消去每一行。矩形和其中的连续方阵都不可能列满秩。

当 $p\le K$ 时证明 $D_p(K-p)$ 可逆。写 $n=K-p$，对 $p$ 归纳。$p=0$ 时矩阵为 $(1)$。若 $p>0$，设核向量为 $c$。将第二行点积的两倍减去第一行点积，前 $p$ 个坐标全消去，末坐标给出
$$
 (2X_{K+1}-X_K)c_p=3c_p=0.
$$
因此 $c_p=0$。后 $p$ 行的前 $p$ 列正是 $D_{p-1}(n+1)$，由归纳其余系数均为零。此方阵末下标为 $K+p$。定理 2 得证。

## 10　与独立 Lean 正文的对应

| 内容 | 声明（命名空间 OrbitRank.Collatz） |
|---|---|
| §1 两个主结论和位长推论 | `rec260.startV3`、`run.indepV3`、`run.squareV3`、`run.linearV3`、`run.bitRankV3`、`run.uniformV3` |
| §2 共用递推的反例族 | `pulseV3.barrier` |
| §3 最小阶、有效行、去零根 | `leastV3.pivot`、`lawV3.transport`、`lawV3.select`、`lawV3.noHead`、`lawV3.strip` |
| §4 一步与任意多步子式 | `weight294`、`primitiveV3.raise`、`primitiveV3.iterate`、`depV3.small`、`depV3.budget` |
| §5 仿射分解与分离 | `rise262.form287`、`opV3.split`、`lawV3.split` |
| §6 商与最小阶传递 | `opV3.divide`、`lawV3.quotient`、`leastV3.transfer`、`lawV3.residual` |
| §7 共用递推与二幂消去 | `lawV3.steps`、`lawV3.compare`、`oddV3.factor`、`highV3.dvd`、`lawV3.limit`、`lawV3.impossible` |
| §8 有效末行与连续化 | `act242.trim249`、`indep250.nestedV2`、`run.indepV3`、`run.squareV3` |
| §9 首次达到边界 | `run.lowerWindowV3`、`run.firstSquareV3`、`run.exactWindowV3` |

主定理的源码行号列于文末。上述有限秩结论不推出轨道下降或原始 Collatz 猜想。

---

## 形式证明与公理依赖

[完整 Lean 源码](../../Results/OrbitRank.lean) 共 5033 行，收录所需定义，以及包括引理和主定理在内的 280 条定理的证明。文件使用 Lean 4.36.0 默认加载的标准前导库，没有显式导入，无须另备其他项目文件、扩展包或计算证书。

下列每条主定理经 Lean 追溯，实际使用的公理均为以下三项。文件没有另设公理。

| Lean 名称 | 含义 |
|---|---|
| `propext` | 命题外延，逻辑等价的命题相等。 |
| `Classical.choice` | 经典选择，可从非空类型中选出元素。 |
| `Quot.sound` | 商类型中，具有给定关系的元素映为同一元素。 |

### 主定理定位

[`rec260.startV3`](../../Results/OrbitRank.lean#L4753) · [`run.indepV3`](../../Results/OrbitRank.lean#L4785) · [`run.squareV3`](../../Results/OrbitRank.lean#L4807) · [`run.bitRankV3`](../../Results/OrbitRank.lean#L5006) · [`run.exactWindowV3`](../../Results/OrbitRank.lean#L4992) · [`run.uniformV3`](../../Results/OrbitRank.lean#L5024)

正文的短声明名相对于命名空间 `OrbitRank.Collatz`。本仓库的统一题面与证明入口见 [Challenge.lean](../../Challenge.lean) 及 [Solution.lean](../../Solution.lean)。在仓库根目录编译本模块。

```text
lake env lean -j2 -DwarningAsError=true Results/OrbitRank.lean
```

如需查看各主定理的全部传递公理依赖，可把以下命令追加到源码副本末尾，再次运行 Lean。

```lean
#print axioms OrbitRank.Collatz.rec260.startV3
#print axioms OrbitRank.Collatz.run.indepV3
#print axioms OrbitRank.Collatz.run.squareV3
#print axioms OrbitRank.Collatz.run.bitRankV3
#print axioms OrbitRank.Collatz.run.exactWindowV3
#print axioms OrbitRank.Collatz.run.uniformV3
```

源码 SHA-256　`c31b98a7b783462b94da33a33450ff11bfda651a840ad94950e6902c174a3bbe`
