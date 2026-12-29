# 素数前驱的最大素因子分布与总变差收敛

从不超过 $X$ 的素数中均匀抽取 $p$，从 $1,\ldots,X$ 中均匀抽取 $n$。用 $P(m)$ 表示最大素因子，规定 $P(1)=1$。本项目比较 $P(p-1)$ 与 $P(n)$ 的精确取值。$X$ 沿正整数趋于无穷。

[独立题面](Challenge.lean) · [证明入口](Solution.lean) · [比较配置](comparator.json) · [来源和审阅情况](formalization.yaml) · [第三方署名](NOTICE)

## 两个结果

### 1. 固定模数的可逆剩余类

对每个固定整数 $q\ge 2$ 和满足 $\gcd(a,q)=1$ 的自然数 $a$，

$$
\lim_{X\to\infty}
\frac{\#\{p\le X:\ p\text{ 为素数},\ P(p-1)\equiv a\pmod q\}}{\pi(X)}
=\frac{1}{\varphi(q)}.
$$

这就是 [QED-M147](https://github.com/floration/QED/blob/2ecbf561091d5399bf96b86df5c158e5a520f381/problems/QED-M147/Statement.lean) 的一般模数陈述。例如 $q=4$ 时，余数 1 和 3 的比例都趋于 $1/2$。对应声明为 `M147.residueClasses`。

### 2. 最大素因子分布的总变差收敛

$$
D(X)=\sup_{A\subseteq\mathbb N}
\left|\Pr(P(p-1)\in A)-\Pr(P(n)\in A)\right|
\longrightarrow 0.
$$

这里对每个 $X$ 分别取上确界。例如，即使在看到两个分布以后才选出概率差最大的集合 $A_X$，该差值也会趋于零。对应声明为 `M147.totalVariation_tendsto`。

题面中 `gap` 用事件的指示函数计算概率差的绝对值。整数侧每个样本的权为 $1/X$，素数侧每个样本的权为 $1/\pi(X)$。$X<2$ 时 Lean 采用其除零约定，这些项不影响极限。两个结果都不含误差速率。第二项只观测一个最大素因子。它没有声称所有大素因子组成的列表也有相同的分布。

## 证明如何连接

1. [整数平均与截断](Predecessors/Partial.lean) 处理普通整数样本，利用算术级数中的素数定理得到固定剩余类结论，并控制最大素因子较小的样本。
2. [筛模型](Predecessors/Sieve.lean)、[低截断](Predecessors/Low.lean) 和[转移步骤](Predecessors/Bridge.lean) 将平移素数上的比较化为余因子估计。按区间选出若干小素数后，大于截断值的最大素因子仍可从余因子读出。
3. [Hughes 估计的应用](Predecessors/HughesApplication.lean) 使用其素数带分解和加权比较。[半平面估计](Predecessors/HalfResult.lean) 和[无零性证明](New/Reduction/OneSidedBound.lean) 提供解析输入。[原题结论](Predecessors/Final.lean) 使用 `New.grh` 的证明项。该项来自第三方形式化，最终命题的参数中没有 GRH 假设。
4. [一致转移](Predecessors/LongUniformCheck.lean) 对每个 $\varepsilon>0$ 找到一个对全部 $f:\mathbb N\to[0,1]$ 有效的起点。对 $f$ 和 $1-f$ 应用单侧估计后得到双侧界。取 $f=\mathbf 1_A$，再对 $A$ 取上确界得到第二个结果。这一步使 $A$ 可以随 $X$ 改变。

两条证明共享解析输入。第一项还用到了普通整数样本的同余分布。两项均以自然数为样本参数，比较入口将最终类型直接写出。

## 构建与比较

使用 Lean 4.36.0 和 [Mathlib 的固定提交](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。依赖版本见 [lake-manifest.json](lake-manifest.json)。从仓库根目录运行

```sh
lake exe cache get
lake build Challenge
lake build Solution
```

在支持 Linux 用户命名空间且安装了 bubblewrap 的环境中运行完整比较

```sh
lake comparator --config comparator.json
```

[Palomar 提交指南](https://palomar-registry.org/how-to-submit) 要求固定的公开提交。项目、比较配置和元数据均位于仓库根目录，可以采用默认路径。两个比较目标的声明同名同型。题面中的两个 `sorry` 只标记待证任务，证明入口不导入题面。

### 当前核验范围

- 原长证明的两个结论均已用 Lean 4.36.0 检查。原题另有一次以独立题面为起点的内核重放。总变差定理未单独做同样的全依赖重放。
- 本仓库将旧式源码转为 `module` 文件，采用公开导入并暴露所需定义。部分文件使用 Lean 的 `backward.privateInPublic` 选项维持原有的名称可见性。GRH 依赖还使用 `backward.proofsInPublic` 保留原来的证明项生成方式。这两个选项均保留内核检查。
- 发布前已编译独立题面，使用原长证明的已有构建产物检查两个发布声明，公理均仅有 `propext`、`Classical.choice` 和 `Quot.sound`。另已检查新版的依赖图、配置与若干模块。尚未在新布局下完成全库干净构建或 Linux Comparator 检查。这份提交不代表 Palomar 已验证或已登记。

## 来源和贡献

Xinyi Yang 提出研究目标、选择方向、确定核验标准并负责本项目的发布和维护。OpenAI Codex 参与了数学推导、Lean 证明编写、移植、排错和文档整理。目前为项目自查，未经过独立同行评议。最大素因子总变差结论的文献优先权尚未确定。

数学题面源自 QED-M147。解析部分使用 [Scott D. Hughes 的工作](https://arxiv.org/abs/2612.15815)及其 [Lean 项目](https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/3bf815d9b2b0d058bfa353e9a12ff611e55888d8)，复用其中的 LeanLabBV 依赖。无零性证明引自 [Levent Alpöge 与 Claude 所作证明的可读版](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/be5d3c90d9d543dd71ae14411457224cc815ac14/lean/Migrated/lsernau/grh-lean/grh_show_term)。本项目的工作包括把这些输入接入最大素因子比较、给出两个目标的证明和整理比较接口。第三方成果归原作者。

许可为 [Apache-2.0](LICENSE)。原始署名和移植说明见 [NOTICE](NOTICE) 与 [credits](credits)。
