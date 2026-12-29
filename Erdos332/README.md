# 复现图样计数与重复差集的有界间隙

**Xinyi Yang**　·　组合数论　·　Lean 4.36.0　·　Apache-2.0

[独立题面](Challenge.lean) · [逐项解答](Solution.lean) · [数学证明](notes/Main.md) · [数学附录](notes/Appendix.md) · [声明清单](comparator.json) · [来源与审核记录](formalization.yaml)

## 问题与主要结论

给定 $A\subseteq\mathbb N$，设 $D(A)$ 为有无穷多对表示 $a-b=d$ 的整数 $d$ 所成的集合，其中 $a,b\in A$。间隙有界指存在正整数 $M$，使每个 $z\in\mathbb Z$ 都有 $[z,z+M)\cap D(A)\ne\varnothing$。Erdős 第 332 题要求给出 $A$ 的充分条件。本项目选用以下图样计数条件。

取 $k$ 个起点在 $\mathbb N$ 中、两两不交的长度为 $L$ 的整数区间，记它们的并为 $F$。若对每个 $C\in\mathbb N$ 都存在 $u\ge C$ 使 $u+T\subseteq A$，就称 $T$ 复现。令 $N_A(F)$ 为 $F$ 内复现的非空子集总数。一次平移须同时命中图样的所有点，其余位置不受限制。不同的子集分别计数，即使形状相同。

**主结论**　$D(A)$ 的间隙有界，当且仅当存在正整数 $L,k$，使每个这样的 $F$ 都满足

$$
N_A(F)>k(2^L-1).
$$

固定 $L,k$ 后，右端加一是仅凭图样数的统一下界推出有界间隙的最小整数门槛。这个条件不需要输入重复差集。它包含对所有起点集以及任意远平移的量化，有限样本本身不足以认证它。

### 证明的两个方向

若间隙无界，对称性保证在正半轴上存在任意长的空档。递归选择新区间，使它对前面所有区间的差都落入一个空档。每个复现图样中两点的差都有无穷多对表示，故图样只能留在一段内，总数至多为 $k(2^L-1)$。

逆向令 $M$ 为间隙界。Lean 证明在任意有限集 $F$ 上计数所有 $(x,y)$，其中 $x\in F$，且从 $y$ 开始的长 $M$ 区间完整落在 $F$ 中。间隙界保证该区间中存在 $z$，使 $\{x,z\}$ 复现。用图样、方向及偏移 $z-y$ 可恢复输入，每个图样至多对应 $2M$ 个输入。在 $k$ 个不交的长 $M$ 段上，输入数至少为 $k^2 M$，故 $2N_A(F)\ge k^2$。取 $k=2(2^M-1)+1$ 即得严格不等式。

[附录 A](notes/Appendix.md) 还给出直接按区间对计数的推导。证明源码用 `mask_quadratic`、`sample_quadratic` 和 `quadratic_test` 实现上述窗口计数。两种计数得到同一判据。

## 逐项陈述

以下 15 项声明均在 `Registry332` 命名空间中。每行第一列对应 [Challenge.lean](Challenge.lean) 和 [Solution.lean](Solution.lean) 中的同名定理。证明文件中的两条连接引理 `count_eq`、`counts_iff` 说明单集合计数与单指标集合族计数一致。

### 组合判据与构造

| 声明 | 数学含义 | 证明出处 |
|---|---|---|
| `sufficient` | 对每个 $A$，所选计数条件蕴含有界间隙。 | [主证明](Erdos332/Basic.lean) 的 `erdos_332` |
| `criterion` | 有界间隙也蕴含该条件。 | [图样](Erdos332/Patterns.lean) 的 `erdos_332_iff` |
| `growth` | 该条件等价于某个正段长下每次采样都满足 $2N_A(F)\ge k^2$。 | `answer_iff_quadratic` |
| `sharp` | 对 $L,k>0$ 及自然数 $r$，对所有 $A$ 保证“每次采样至少 $r$ 个图样则间隙有界”的充要条件为 $r>k(2^L-1)$。 | `sharp_number` |
| `packing` | 固定 $L>0$，允许改变段数。达到最优阈值等价于在 $B=\{u:[u,u+L)\cap A\ne\varnothing\}$ 上存在 $p>0$，使每组 $p$ 个不同偏移都能在任意远处同时命中至少两个位置。 | `fixed_length_audit` 的第一部分 |
| `branch` | 对宽 $m\ge2$ 的分半填格模型，两类单状态规则的每个分支分别至少有 $a,b$ 种选择，$0\le a,b\le5$。所有合格集合都具有有界间隙重复差集，当且仅当 $a+b\ge7$。 | `branch_threshold` |
| `sparse` | 每个自然数 $M$ 都对应一个零上 Banach 密度集合，有无穷多个两两不交的平移副本，原集合不满足有限平移条件。任意 271 个长 4 的段上至少有 4081 个图样。重复差集间隙有界却存在长 $M$ 的空档。 | `arbitrary_hole` |
| `separation` | 两集合的重复差集均为 $\mathbb Z$，但任意十个位置上的复现图样数分别为 55 和 175，位于固定参数 $(5,2)$ 的门槛 63 两侧。 | `fixed_test_separation` |

`sharp` 的反例取相互距离趋于无穷的长 $L$ 整段。各段内部的图样都复现，固定的大差只有有限次表示。$k=1$ 时最优门槛 $2^L$ 超过可取的图样总数，充分性在此端点为空真。$k\ge2$ 时全体自然数满足相应条件。有限集合没有非空复现图样，重复差集为空。

`branch` 中每步从低位到高位读取 $45$ 进制数位 $qa+9j$，其中 $q=1$ 或 $3$，$a<3$，$j<5$ 由规则指定。每个合法格至少放一点，每个点都必须处在对应类别的半格内。重合的格号可以同时属于两类。分支和阈值仅指这个模型。`sparse` 使用数位与染色构造，选择颜色块的宽度来排除一段差值。`separation` 用稀疏抽取消去指定阶数以上的复现图样。

`packing` 说明，固定长度并允许调整段数时有一个等价的有限平移解释。`separation` 区分的是固定参数的计数。`sparse` 否定原集合上的有限平移条件，同时允许某个扩宽集合满足它。

### 局部区间计数与最优界

令 $H_h(A)$ 表示对每个正整数 $n$，在任意远处有某个长 $n$ 的区间至少包含 $h(n)$ 个 $A$ 的点。$h$ 取实数值，$h(0)$ 无关。写 $\alpha=\limsup_{n\to\infty} h(n)/n$、$\rho_j=\sup_{n\ge2^j}h(n)/n$，并令 $D^+=D(A)\cap\mathbb N_{>0}$。

| 声明 | 数学含义 | [区间证明](Erdos332/Intervals.lean) |
|---|---|---|
| `intervals` | 假定正长度上 $1\le h(n)\le n$。对全部满足 $H_h$ 的集合，逐集有界间隙及非负重复差集上 Banach 密度为正，各自等价于 $\alpha>0$。保证 $\sum_{d\in D^+}1/d$ 发散等价于 $\sum_j\rho_j$ 发散。保证 $D^+$ 非空等价于某个 $h(n)>1$。 | `interval_classification` |
| `capacity` | 对任意 $h$ 和自然数 $t$，同一个界 $t+1$ 对所有满足 $H_h$ 的集合有效，当且仅当对每个正整数 $d$，存在正整数 $n$ 使 $h(n)>d\lfloor n/P\rfloor+\min(n\bmod P,d)$，其中 $P=2d+t$。 | `uniform_bound_exact` |
| `uniform` | 在 `intervals` 的上下界假设下，存在同一个有限间隙界适用于所有满足 $H_h$ 的集合，当且仅当 $\alpha\ge1/2$。 | `uniform_threshold` |
| `joint` | 有限指标集 $I$ 上给定各集合的上 Banach 密度下界 $\delta_i\le1$，恰有 $s$ 个下界等于 $1/2$。所有合格集合族的公共重复差集均满足界 $t+1$，当且仅当每个下界至少为 $1/2$ 且 $t+1\ge2^s$。 | `density_gap_joint` 在上 Banach 密度条件下的特例 |

密度陈述中加减单点 $0$ 不影响上 Banach 密度。`capacity` 中未要求满足 $H_h$ 的集合存在。某个 $h(n)>n$ 时，该全称断言为空真。`joint` 允许空指标集，其公共重复差集为 $\mathbb Z$。

区间分类使用远处短区间中的差表示、二进分层求和及相距渐远的稀疏等差块。统一界的必要性用周期集合展示禁差区间。有限交的临界情形考察缺失差的二进赋值。

### 圆周上的局部波

在周长为 1 的圆周上记归一化 Haar 测度为 $m$。对 $A_i$ 内任意非空有限子集 $F$，给每一点指定一个四次单位根 $z_a$，得到概率测度

$$
\frac{1}{\#F}\left|\sum_{a\in F} z_a e^{2\pi iax}\right|^2 dm(x).
$$

当 $\#F$ 趋于无穷时，称这些测度的弱极限可由 $A_i$ 实现。共同实现要求同一测度对每个 $i$ 都可实现，允许分别选序列。若存在同一个 $\eta>0$，对每个整数 $k$ 都能选出两种共同实现的概率测度 $\mu,\nu$，在开集 $U$ 上满足

$$
(\mu-m)+i(\nu-m)=\eta e^{2\pi ikx} m,
$$

则称在 $U$ 上可实现局部波。上述等式对在 $U$ 外为零的每个连续复值测试函数成立。令 $D=\bigcap_i D(A_i)$，$W$ 为可用开弧长度与 0 的上确界。弧长取 $(0,1]$，按开球半径的两倍计。

| 声明 | 数学含义 | [局部波证明](Erdos332/Waves.lean) |
|---|---|---|
| `waves` | 某个非空开集上可实现局部波，当且仅当 $D$ 间隙有界。 | `waves_iff_joint` |
| `arcs` | $W$ 等于 $D$ 的下均匀密度，即先在固定正长度上取所有窗口密度的下确界，再对长度取上确界。 | `width_eq` |
| `limit` | 固定长度时各窗口密度的下确界，随长度趋于无穷收敛到 $W$。 | `width_limit` |

这里的集合族可以无限或为空。结论没有假设存在达到上确界的最长开弧。上界用频谱消失、局部化三角多项式和离散正交性。下界结合整函数增长、Jensen 公式、有限插值、Hahn–Banach 延拓和相互分离的点对构造。Lean 在有界序列空间中延拓泛函，再利用截断得到级数表示。窗口最小点数的超可加性给出极限。

## 资料与问题范围

1. Erdős 与 Graham 在 [1980 年原著第 50 页](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=46) 提出寻找充分条件，并讨论密度和倒数和等相关问题。[第 332 题](https://www.erdosproblems.com/332) 是本项目的选题来源。
2. Stewart 与 Tijdeman 的 [On Infinite-Difference Sets](https://doi.org/10.4153/CJM-1979-085-6) 第 1、2 定理给出正上渐近密度下的相关结论，包括有界间隙。`sparse` 的实例有零上 Banach 密度，因而不满足该正密度假设。`packing` 明确了与有限平移表述的重合范围。本文未逐一排除既有判据的其他推论，文献首创性尚未确定。
3. [Formal Conjectures 的第 332 题](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/332.lean#L28-L52) 指定单向目标，留出充分条件。这里保留其有序对、整数差及半开区间约定，在 `Erdos332.erdos_332.answer` 中写出完整条件。`sufficient` 对应该目标，其他十四项是本项目另外陈述的定理。这里未主张解决题库文件中另列的全部变体，亦未取得题库维护者认可。
4. [主证明](notes/Main.md) 和 [数学附录](notes/Appendix.md) 为本项目中文推导稿，附录还讨论配置以外的推论。数学问题的范围和本文选定条件的研究意义由读者评估。

## 构建与核验

Lean 和 Mathlib 均为 `v4.36.0`。依赖版本以 [清单](lake-manifest.json) 中的完整提交哈希为准。已安装对应工具链且依赖可用时，在仓库根目录执行

```sh
lake build Solution
lake build Challenge
```

`Challenge.lean` 只导入 Mathlib。15 个 `by sorry` 是对照题面中的定理占位。全部题面定义有确定值，未启用 `definition_names`。`Solution.lean` 通过独立模块给出证明，不导入题面。两个根模块含同名声明，应分开编译。只核验完整证明时使用第一条命令。

[Comparator 配置](comparator.json) 仅允许 `propext`、`Quot.sound` 和 `Classical.choice`。选中定理不依赖题面占位、额外公理或未完成证明。本地已逐项比对声明、核查公理并在 Lean 空环境中重放证明。Palomar 的受保护核验和学术同行评审均未完成。

## 作者、工具与许可

作者及责任维护者为 Xinyi Yang。研究目标、验证范围和整理要求由作者提出。OpenAI Codex 实质性参与了候选条件、构造、数学推导、Lean 证明与调试、文字表述和本地核验。早期各轮的完整模型记录不可得。具体工具与审阅范围见 [formalization.yaml](formalization.yaml)。暂无独立人工评审记录。

本项目按 [Apache-2.0](LICENSE) 授权。题面定义参考 Formal Conjectures，出处和改动见 [NOTICE](NOTICE)。引用文献和依赖的许可各自适用。
