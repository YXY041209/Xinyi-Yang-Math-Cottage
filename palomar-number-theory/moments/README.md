# 短区间 Kloosterman 和三个显式联合矩上界的反例

[中文论文](paper/article.pdf) · [LaTeX 源稿](paper/article.tex) · [数学陈述](Challenge.lean) · [完整证明入口](Solution.lean) · [比对配置](comparator.json) · [来源与审核记录](formalization.yaml)

## 数学问题

设 $p$ 为素数，$H=2n$，$n\ge64$，$H^2\le p$。取 $c=(p+1)/2$ 和连续整数区间 $I=[c-n,c+n)\cap\mathbb Z$。区间的端点之和为 $p$，其中每个元素在模 $p$ 下均可逆。记 $e_p(t)=\exp(2\pi i t/p)$。

$$
S(a,b)=\sum_{x\in I}e_p(ax+bx^{-1}),\qquad
M_{2k}=\frac{1}{p(p-1)}\sum_{a\in\mathbb F_p}\sum_{b\in\mathbb F_p^\times}|S(a,b)|^{2k}.
$$

这个平均保留 $a=0$，只去掉 $b=0$。二者的取值范围关系到精确常数。

| 比对声明 | 含义 | 证明位置 |
| --- | --- | --- |
| `MomentBounds.lower_bounds` | 在 $2c=p+1$ 的假设下，证明 $8H\le p-1$、区间基数与互素性，以及 $M_4>2H^2$、$M_6>(133/10)H^3$、$M_8>(12123/250)H^4$。 | [uniform_range](Moments/UniformRange.lean) |
| `MomentBounds.counterexamples` | 显式选定 $c$，对同一区间同时证明 $M_4>2H^2-H+H^2/(p-1)$、$M_6>13H^3$、$M_8>48H^4$。 | [simultaneous](Moments/UniformRange.lean) |

## 贡献与适用范围

[Ebadi 预印本 v2 的定理 11.2](https://arxiv.org/pdf/2612.16798v2#page=50) 是数值比对的对象。四阶只涉及较细的一条上界，六阶反例也适用于第 52 页证明中权重恒为一时的相同阈值。八阶只针对将该文的数值说明解释为绝对上界 $48H^4$ 的读法。结论与粗界 $3H^2$ 及含 $p^\varepsilon$ 损失的数量级估计相容。登记范围不含对其他版本、原文全部定理或 Hooley 假设的判断。

相反数配对和字符正交性是已有工具。本文给出同一连续区间上的三个严格不等式，并使素数范围覆盖整个 $H\le\sqrt p$ 区间内的上述偶数长度。[全频配对](Moments/PairMoment.lean) 给出低阶下界，[区间模型](Moments/IntervalFamily.lean) 将它们转到实际指数和。[主证明](Moments/UniformRange.lean) 用逐行二阶等式控制去掉 $b=0$ 的代价，再以非负多项式从六阶推出八阶。论文第 4 节的四阶精确公式及对原文推导的讨论属于纸面补充。

## 复核与署名

作者和责任维护者均为 **Xinyi Yang**。作者确定研究与复核要求，提供研究材料并授权发布。OpenAI Codex 实质性参与了数学推导、中文稿件编写、Lean 证明、模块迁移和本地检查。各阶段记录见 [formalization.yaml](formalization.yaml)。没有独立同行审稿记录，未对全球优先权作保证。

在当前子目录用 Lean 4.36.0 运行 `lake build Challenge Solution`。题面的两项占位只用于比对。解答独立构建，其公理范围为 `propext`、`Quot.sound`、`Classical.choice`。本地核对不能替代 Palomar 服务器的 Comparator、独立内核或编辑审查。
