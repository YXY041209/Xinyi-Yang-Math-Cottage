# Collatz 有限轨道的两类秩界与受限悖论段分类

**Xinyi Yang（杨信宜）** · Lean 4.36.0 · [Apache-2.0](LICENSE)

在一段长度与起点位数成正比的压缩 Collatz 轨道里，可以保证多大的连续可逆方阵？对实际高度，本文给出随位数线性增长的方阵阶数，并用二幂起点证明额外窗口长度的数量级。对奇偶词的偶步权重，本文另给出一个显式秩界。第三个问题关心仿射倍率已经收缩而末值仍不低于起点的段，本文在有向回落限制下给出完全分类。

**三组结果都针对有限前缀。原始 Collatz 猜想仍未解决。**

[独立题面](Challenge.lean) · [证明入口](Solution.lean) · [比对配置](comparator.json) · [来源、作者与自动化披露](formalization.yaml)

| 成果 | 中文 | English | 自包含 Lean 模块 |
|---|---|---|---|
| Ⅰ　偶步权重的有限递推高度界 | [证明](notes/ParityRank/zh.md) | [Proof](notes/ParityRank/en.md) | [ParityRank](Results/ParityRank.lean) |
| Ⅱ　悖论段的两例分类 | [证明及幂间距附录](notes/TwoCases/zh.md) | [Proof and appendix](notes/TwoCases/en.md) | [TwoCases](Results/TwoCases.lean) |
| Ⅲ　真实高度汉克尔秩的线性窗口 | [证明](notes/OrbitRank/zh.md) | [Proof](notes/OrbitRank/en.md) | [OrbitRank](Results/OrbitRank.lean) |

## 记号和矩阵

从 $X_0=x$ 开始，偶数取 $X_{i+1}=X_i/2$，奇数取 $X_{i+1}=(3X_i+1)/2$。令 $g_i$ 为前 $i$ 个输入的奇数个数，$C_i=3^{g_i}/2^i$ 为仿射倍率，$H_i=3^{i-g_i}$ 为偶步权重。下标、长度、阶数与起点都是非负整数，另有正性限制的地方逐项列出。$K$ 是上界指数，$M$ 是最后一个样本下标，所以 $[0,M]$ 含 $M+1$ 项。

称 $z$ 有 $p$ 阶关系，指整数系数 $c_0,\ldots,c_p$ 满足 $c_p\ne0$，且 $\sum_{j=0}^p c_j z_{i+j}=0$ 对所有 $0\le i\le M-p$ 成立。允许 $c_0=0$，不限制系数大小。

权重方阵与真实高度方阵分别为

$$
 A_p(n)=\left(H_{n+i+j}/H_{n+i}\right)_{0\le i,j\le p},
 \qquad D_p(n)=\left(X_{n+i+j}\right)_{0\le i,j\le p}.
$$

前者的元素是以第 $n+i$ 项开始的 $j$ 步中每遇偶步乘 3 的结果，空积为 1。两者都是整矩阵。清分母可知，Lean 采用的整数右核平凡等价于有理数域上的可逆性。

## 八条比对目标

所有公开声明均在 `CollatzResults` 命名空间中。下表按 `comparator.json` 顺序列出。题面只使用一套取样与点积定义。解答中的八条衔接引理通过归纳与函数外延证明它们和三个独立模块中的定义一致。

| 题面 | 精确结论 | 证明 |
|---|---|---|
| [weightedHeight](Challenge.lean#L74) | $p>0,\ x\le2^K,\ M>K+8p$，若 $H$ 有 $p$ 阶关系，则 $x\le2^{10p}$。 | [Ⅰ](Solution.lean#L131) |
| [weightedBlocks](Challenge.lean#L81) | 若 $2^{10p}<x\le2^K$，则某个 $n+2p\le K+8p+1$ 的 $A_p(n)$ 可逆。 | [Ⅰ](Solution.lean#L140) |
| [classification](Challenge.lean#L86) | 若 $x>2,\ C_n<1,\ X_n\ge x$，称为悖论段。此条件和 $X_i\le3X_j$ 对所有 $0\le i\le j\le n$ 同时成立，当且仅当 $(x,n)=(9,8)$ 或 $(18,8)$。 | [Ⅱ](Solution.lean#L147) |
| [localDrop](Challenge.lean#L91) | 其余每个悖论段都含一段从 $i$ 起的 $t$ 步见证，$i+t\le n,\ 0<t\le2\lfloor\log_2 X_i\rfloor+6$，且 $3X_{i+t}<X_i$。其非空真前缀的相对倍率都在 $(1/3,1)$ 内，整段相对倍率小于 $1/3$。 | [Ⅱ](Solution.lean#L154) |
| [thresholds](Challenge.lean#L99) | 设 $\rho=a/b,\ b>0,\ 0\le a\le3b$。悖论段对所有上述有序端点满足 $X_i\le\rho X_j$，当且仅当 $n=8$ 且满足下列任一条件，即 $x=9,\rho\ge13/5$ 或 $x=18,\rho\ge18/7$。 | [Ⅱ](Solution.lean#L166) |
| [orbitHeight](Challenge.lean#L105) | 若 $p>0,\ x\le2^K,\ M\ge K+32p$ 且真实高度 $X$ 有 $p$ 阶关系，则 $x\le2^{64p}$。 | [Ⅲ](Solution.lean#L174) |
| [orbitBlocks](Challenge.lean#L112) | 若 $2^{64p}<x\le2^K,\ M\ge K+32p$，则某个 $n+2p\le M$ 的 $D_p(n)$ 可逆。 | [Ⅲ](Solution.lean#L183) |
| [dyadicWindow](Challenge.lean#L118) | 对 $x=2^K,\ 1\le p\le K$，存在 $n+2p\le M$ 的可逆 $D_p(n)$ 当且仅当 $M\ge K+p$。 | [Ⅲ](Solution.lean#L191) |

两个方阵存在性上界允许 $p=0$。对于 $x>1$，取实际位长 $K=\lfloor\log_2 x\rfloor+1$ 和 $p=\lfloor(K-2)/64\rfloor$，由第三组可知在 $K+32p$ 以内已有大小为 $p+1$ 的可逆真实高度方阵。若 $p>0$ 且 $64p<K$，在 $2^{64p}<x\le2^K$ 上一致保证该方阵存在的最小末下标处于 $[K+p,K+32p]$。这两条是表中定理的推论。

## 方法、研究范围与来源

- **Ⅰ　有限递推与奇偶词。** 先以归一化的整数行和抽屉原理构造小系数关系，再同时利用 $H$ 与 $HX$ 的相邻行恒等式消去根 $3/2$。不同子词的数量本身不能保证矩阵满秩。可对照 [rStation 413，§3 引理 2](https://rstation.ai/problems/collatz/papers/413) 的小滤波与消根、[410，§1 定理 1、3、4](https://rstation.ai/problems/collatz/papers/410) 的多通道矩阵与对齐词典假设、[173，§1](https://rstation.ai/problems/collatz/papers/173) 的有限因子复杂度。本文不要求逆向词典或全窗高度下限。
- **Ⅱ　悖论段。** 两个具体实例均已列于 Rozier 与 Terracol 的 [Paradoxical behavior in Collatz sequences，v5，附录 C 第 23 页](https://arxiv.org/pdf/2502.00948v5#page=23)。这里讨论附加有向限制后，任意起点与长度是否都可排除到这两例。限制涉及先后次序，不等价于全段最大值与最小值之比至多 3。可对照该文定理 1.3、5.3、[rStation 181，§3 定理 4](https://rstation.ai/problems/collatz/papers/181) 的固定高度带及 [231，§2 定理 2](https://rstation.ai/problems/collatz/papers/231) 的有限区间。证明不调用这些外部计算。纸面用积分证明幂间距，Lean 用有限有理和。首次下穿的纸面大起点界为 $2m+5$，其中 $m=\lfloor\log_2 y\rfloor$，小起点单独检查 63 步。Lean 用 $2m+6$ 及另一个小起点判定。有限树由 `tree171` 在内核中直接核验。
- **Ⅲ　真实高度的线性复杂度。** 反复移位子式以控制本原系数，在较短前缀分离奇步乘子，比较两条共用最小递推的序列的子式。较早结果的门槛为 $2^{3p}<x$，还要求 $2M\ge p(p+3)$ 和 $M>K+8p$。本版给出线性窗口，起点门槛提高至 $2^{64p}$，未在这个窗口内推出全程延拓。[rStation 106，§1 定理 1–3、§§4–7](https://rstation.ai/problems/collatz/papers/106) 讨论的无限关系、奇点采样及特征根条件与这里的逐步有限取样有别。

上述比较用于说明问题范围和方法重叠。没有证明文献优先权。早期项目内部版本分别为Ⅰ、Ⅱ的 v2 和Ⅲ的 v3。发布模块保留原证明正文，外加 Lean 模块头和隔离命名空间。项目无外部 Lean 包依赖。附加推论和说明中未列入上表的声明不属于本配置的单独比对目标。

## 构建和核验

在仓库根目录使用 `lean-toolchain` 中固定的 Lean 4.36.0 与对应 Lake。

```sh
lake build
lake env lean -DwarningAsError=true Solution.lean
```

[Challenge.lean](Challenge.lean) 是独立题面，八处 `sorry` 仅用于标出待匹配陈述，构建时会出现对应警告。[Solution.lean](Solution.lean) 只导入 `Results` 中的三个证明模块。这四份文件均不含证明占位或自设公理。可在单独的临时 Lean 文件中执行以下命令查询解答。

```lean
import Solution
#print axioms CollatzResults.weightedBlocks
#print axioms CollatzResults.classification
#print axioms CollatzResults.orbitBlocks
```

在支持 Linux 用户命名空间和 `bwrap` 的环境中可运行 `lake comparator --config comparator.json`。本地已对八条命题的类型和所用定义逐项比对，并在信任级别 0 的空环境重放解答侧 691 条定理。八条目标使用的公理均为 `propext`、`Classical.choice`、`Quot.sound`。本地平台为 Windows，使用同一工具链生成的两份导出进行无沙箱 Comparator 比对，并用 `con-ron --verified` 检查解答导出。这是本地核验记录，不代表 Palomar 已经接受或登记。

## 作者与披露

作者及责任维护者为 Xinyi Yang（杨信宜）。作者指定研究问题、核验要求和发布范围。OpenAI Codex 实质参与了数学推导、证明写作、Lean 形式化、调试、双语整理和本地核验。早期各轮的完整模型版本没有逐一留存。项目尚无独立同行审稿记录。详见 [formalization.yaml](formalization.yaml)。

本仓库的源码与说明采用 [Apache License 2.0](LICENSE)。引用材料保留各自的权利归属。
