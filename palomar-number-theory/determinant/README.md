# 莫比乌斯截断行列式和的受限均方与统一例外集

[中文论文](paper/article.pdf) · [LaTeX 源稿](paper/article.tex) · [数学陈述](Challenge.lean) · [完整证明入口](Solution.lean) · [比对配置](comparator.json) · [来源与审核记录](formalization.yaml)

## 数学问题

固定四个支集在 $[1/4,1]$ 内的实值光滑函数 $w_0,\ldots,w_3$。对正整数 $N$ 置 $U=\sqrt N$、$J=\{1,\dots,\lfloor U\rfloor\}$。研究 $mk+r\ell=N$ 的加权计数。令

$$
\alpha_D(m)=\sum_{d\mid m,\ d\le D}\mu(d),\qquad
W_{m,r}(x)=w_2(x/U)w_3((N-mx)/(rU)).
$$

固定 $r\in J$。若 $(r,N)>1$ 就令行误差为零。否则取 $m\in J$ 且 $(m,r)=1$，将 $W_{m,r}(k)$ 对所有满足 $k\in J$、$mk\le N$ 和 $r\mid N-mk$ 的整数求和，减去 $r^{-1}\int_{\mathbb R} W_{m,r}(x)\,dx$。再乘 $\alpha_D(m)w_0(m/U)w_1(r/U)$ 并对 $m$ 求和，所得为 $E_r(N,D)$。记

$$
R(N,D)=\sum_{r\in J}|E_r(N,D)|,\qquad
\mathcal D(N,D;\beta)=\sum_{r\in J}\beta_r E_r(N,D).
$$

当 $N=0$ 时，求和集合为空。两种和均取零。实数权重满足 $|\beta_r|\le1$ 时，$|\mathcal D|$ 的最大值恰为 $R$。

## 两条比对声明

**`DeterminantBounds.restricted_mean`** 对每个 $\eta>0$、正整数 $T$、任意 $S\subset[0,T^2)\cap\mathbb Z$ 以及任意函数 $D\colon \mathbb N_0\to\mathbb N_0$，有

$$
\sum_{N\in S} R(N,D(N))^2\ll_{w,\eta}T^{3+\eta}(T+|S|).
$$

[证明](Determinant/RestrictedDeterminantMean.lean) 允许逐点选取截断。其关键是对每个模数下独立选择代表元的[取样估计](Determinant/MaximalResidueSample.lean)，以及用整除差值的模数个数控制[加权同余对](Determinant/DeterminantCollisions.lean)。

**`DeterminantBounds.uniform_exceptions`** 对任意 $\varepsilon,\eta>0$ 和每个正整数 $T$，可在 $[T^2,4T^2)$ 内选取至多 $O_{w,\varepsilon,\eta}(T^{1-32\varepsilon+\eta})$ 个例外整数。区间中其余每个整数对所有正整数 $D$ 和所有满足 $|\beta_r|\le1$ 的实序列同时有

$$
|\mathcal D(N,D;\beta)|\le N^{3/4+\varepsilon}D^{7/8}.
$$

[证明](Determinant/AllCutoffsExceptional.lean) 利用 $d\le m\le\sqrt N$ 消去对截断的额外上限。例外集先于 $N,D,\beta$ 选定，权函数 $w$ 则始终预先固定。

## 贡献与边界

已有工作涉及固定行列式的计数、带一般系数的 Kloosterman 分式以及对模数的平均。这里将行列式作为取样变量，既限制取样集合又允许截断和行权重随取样点变化。正文的平滑变量用傅里叶级数分离，代码采用分部求和、前缀和与有限傅里叶展开。已有的一般模数 Weil 界及补全证明已单独列入 [来源说明](../NOTICE)。

两个主定理采用莫比乌斯系数。正文关于预先固定的一般有界实系数列的推论不在比对范围内。证明没有用到莫比乌斯函数的符号抵消。对任意小的正损失，例外集仍可能非空。

## 复核与署名

作者和责任维护者均为 **Xinyi Yang**。作者确定研究与复核要求，提供研究材料并授权发布。OpenAI Codex 实质性参与了数学推导、中文稿件编写、Lean 证明、模块迁移和本地检查。各阶段记录见 [formalization.yaml](formalization.yaml)。没有独立同行审稿记录，未对全球优先权作保证。

在当前子目录用 Lean 4.36.0 运行 `lake build Challenge Solution`。题面的两项占位只用于比对。解答独立构建，其公理范围为 `propext`、`Quot.sound`、`Classical.choice`。本地核对不能替代 Palomar 服务器的 Comparator、独立内核或编辑审查。
