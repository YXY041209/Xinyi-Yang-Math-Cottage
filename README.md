# Xinyi Yang的数学小屋


## 研究目录

### [Collatz 有限轨道](./CollatzThreeResults/)

从一个正整数出发，需要观察多少步，才能用连续的轨道高度构造出给定阶数的可逆汉克尔矩阵？这组工作给出与起点位数和矩阵阶数有关的窗口长度界，另讨论奇偶词的偶步权重，以及在回落受限时出现的两种悖论段。三项结果都只涉及有限轨道前缀。

[真实高度的汉克尔秩](./CollatzThreeResults/notes/OrbitRank/zh.md) · [偶步权重的秩界](./CollatzThreeResults/notes/ParityRank/zh.md) · [悖论段分类](./CollatzThreeResults/notes/TwoCases/zh.md)

### [Erdős 第 332 题与重复差集](./Erdos332/)

给定自然数集 $A$，把能以无穷多种方式写成 $a-b$ 的整数收集起来，其中 $a,b\in A$。这个差集里会出现任意长的空档吗？项目从反复出现的有限图样出发，给出间隙有界的计数判据，并研究最优阈值、区间密度和局部波。按作者的[成果声明](./Erdos332/成果声明.md)，这项工作给出了一个非平凡构造，尚未完整解决原题。

[数学证明](./Erdos332/notes/Main.md) · [证明附录](./Erdos332/notes/Appendix.md)

### [QED-M147 与最大素因子分布](./M147/)

在不超过 $X$ 的素数中均匀选取 $p$，在 $1$ 到 $X$ 的整数中均匀选取 $n$。当 $X$ 增大时，$p-1$ 和 $n$ 的最大素因子有多相似？项目讨论固定模数下可逆剩余类的分布，并证明这两个最大素因子分布之间的总变差距离趋于零。

[结论与证明思路](./M147/README.md) · [一致转移](./M147/Predecessors/LongUniformCheck.lean) · [第三方贡献](./M147/credits/ATTRIBUTION.md)

### [短区间指数和与带权行列式方程](./KloostermanMomentsAndDeterminantSums/)

这个目录包含两个独立项目，各有一篇中文论文和一套 Lean 证明。

| 研究问题 | 中文论文 | 论文源码 |
| --- | --- | --- |
| [短区间 Kloosterman 和的四、六、八阶联合矩上界反例](./KloostermanMomentsAndDeterminantSums/moments/) | [PDF](./KloostermanMomentsAndDeterminantSums/moments/paper/article.pdf) | [LaTeX](./KloostermanMomentsAndDeterminantSums/moments/paper/article.tex) |
| [莫比乌斯截断行列式和的受限均方与统一例外集](./KloostermanMomentsAndDeterminantSums/determinant/) | [PDF](./KloostermanMomentsAndDeterminantSums/determinant/paper/article.pdf) | [LaTeX](./KloostermanMomentsAndDeterminantSums/determinant/paper/article.tex) |

### [平移子集和的素因子与重数界](./ShiftedSubsetSums/)

给定一列正整数，每个值最多出现 $d$ 次。将所有非空子集和加上同一个非负整数后，至少能看到多少个不同素因子？最大的素因子至少有多大？这项工作给出两个一致下界，并用一个零平移构造说明两个主项都渐近最优。

[中文论文](./ShiftedSubsetSums/paper/article.pdf) · [Lean 4.34.1 源码](./ShiftedSubsetSums/One.lean) · [完整证明证书与复查步骤](./ShiftedSubsetSums/README.md)

## 对照 Lean 证明

[平移子集和](./ShiftedSubsetSums/)采用 **Lean 4.34.1**。请使用[回放程序](./ShiftedSubsetSums/Replay34.lean)核验完整证书。[核验输出](./ShiftedSubsetSums/verification/solution.lean34.txt)列出了最终定理与全部可达公理。

下表五个项目使用 Lean 4.36.0。先读 `Challenge.lean` 中的定义和定理陈述，再对照 `Solution.lean` 中的证明入口。各项目单独构建，依赖版本和复核步骤见相应目录中的 README。

| 项目 | 题面 | 证明 | 来源与复核记录 |
| --- | --- | --- | --- |
| [Collatz 有限轨道](./CollatzThreeResults/README.md) | [题面](./CollatzThreeResults/Challenge.lean) | [证明](./CollatzThreeResults/Solution.lean) | [记录](./CollatzThreeResults/formalization.yaml) |
| [Erdős 第 332 题](./Erdos332/README.md) | [题面](./Erdos332/Challenge.lean) | [证明](./Erdos332/Solution.lean) | [记录](./Erdos332/formalization.yaml) |
| [QED-M147 与总变差收敛](./M147/README.md) | [题面](./M147/Challenge.lean) | [证明](./M147/Solution.lean) | [记录](./M147/formalization.yaml) |
| [Kloosterman 和的联合矩](./KloostermanMomentsAndDeterminantSums/moments/README.md) | [题面](./KloostermanMomentsAndDeterminantSums/moments/Challenge.lean) | [证明](./KloostermanMomentsAndDeterminantSums/moments/Solution.lean) | [记录](./KloostermanMomentsAndDeterminantSums/moments/formalization.yaml) |
| [行列式和的受限均方](./KloostermanMomentsAndDeterminantSums/determinant/README.md) | [题面](./KloostermanMomentsAndDeterminantSums/determinant/Challenge.lean) | [证明](./KloostermanMomentsAndDeterminantSums/determinant/Solution.lean) | [记录](./KloostermanMomentsAndDeterminantSums/determinant/formalization.yaml) |

## 来源与许可

[平移子集和的来源与许可](./ShiftedSubsetSums/NOTICE.md)随项目列出。其余项目按原仓库的主分支版本收录。各目录保留原有的许可证、第三方署名和研究范围说明。引用时可通过下列固定版本查阅原始提交及其历史。

[CollatzThreeResults @ b7441e1](https://github.com/YXY041209/CollatzThreeResults/tree/b7441e13134275740bd4fcc2ac391363983f2410) · [Erdos332 @ 3f1687d](https://github.com/YXY041209/Erdos332/tree/3f1687db192fb096aa0cf28104fac20d97239d55) · [M147 @ 714d590](https://github.com/YXY041209/M147/tree/714d59023f0875b09ba1a656226f1c2a9b5de269) · [KloostermanMomentsAndDeterminantSums @ c6e204c](https://github.com/YXY041209/palomar-number-theory/tree/c6e204c0d149f2df6e63099a8c09bb1211a144a6)
