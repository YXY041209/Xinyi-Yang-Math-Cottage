# 证明来源、署名与许可

《平移子集和的素因子与重数界》的作者与维护者为 Xinyi Yang。OpenAI Codex 参与文献调研、数学推导、Lean 形式化、证书处理、核验及撰写。本文报告重数上限模型下的两个一致下界和主项匹配构造，不主张原猜想的优先权。

## 算术输入

[Levent Alpöge、匿名合作者与 Claude 的证明](https://math.mit.edu/~drew/alpoge-anon-claude/)由 Andrew V. Sutherland 整理为[可读版本](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/d4095ece07abc1a29b3b774a14932f72dc158b13)。转引的证明数据包含以下两个输入。

- [工程 12](https://math.mit.edu/~drew/alpoge-anon-claude/projects/12-four-term-equation/index.html) 的 `FourTermEquationProofA.theoremProved` 给出四项方程高度界。此处使用有理数域中指数为七的情形。
- [工程 14](https://math.mit.edu/~drew/alpoge-anon-claude/projects/14-l-function-zeros/index.html) 的 `ZeroFreeHalfPlane.valDual` 用于普通黎曼猜想。形式化随后由 Ingham 估计得到素数供给界。纸面证明直接使用 [Guth 与 Maynard 的推论 1.3](https://arxiv.org/abs/2405.20552)。

原命题定义保留，删去占位陈述。合并证明数据时比较同名声明的类型、定义体与归纳构造，在第二份数据中将冲突声明及其相关依赖分开命名为 `RH14Local` 下的常量。参见[改名清单](verification/used-separate.txt)、[合并审计](verification/solution.audit.log)、[上游版权声明](credits/Alpoge-NOTICE.txt)和[许可原文](credits/Alpoge-LICENSE.txt)。

## 源码复用

- [tunaovul 的 Balandraud 加法定理形式化](https://github.com/tunaovul/balandraud-addition-palomar/tree/684851b893f410154f48696428acfe9ec54c9fa5)提供含空和及排除空和两种版本。合并陈述与证明，移去模块包装，缩小导入集合，并补充子集和接口。[来源校验](credits/加法来源.log) · [许可](credits/Balandraud-LICENSE.txt)
- [AlexKontorovich 等的 PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0) 与 [rmorleysmith 的 fugue-formal-pnt](https://github.com/rmorleysmith/fugue-formal-pnt/tree/ca6a301eba33a31aaa360a480320490aca1efddd) 分别提供 13 个解析数论模块及 5 个 Ingham 模块。合并时调整导入、局部节、若干策略和分母非零证明，去除文档注册。[模块来源](credits/解析来源.tsv) · [适配记录](credits/解析适配.tsv) · [前者许可](credits/PrimeNumberTheoremAnd-LICENSE.txt) · [后者许可](credits/fugue-formal-pnt-LICENSE.txt)
- [Replay34.lean](Replay34.lean) 的数据读取部分由 Lean 自带的 `LeanExport/Parse.lean` 适配，保留原作者和版权说明，调整表达式存储并检查编号。证明判断直接调用 Lean 4.34.1 的 `Lean.Kernel.Environment.replay`。程序另核对标准公理的名称与类型、商类型、最终证明项及可达依赖。[Lean 许可](credits/Lean-LICENSE.txt)

为使原核验摘要可复查，两份 Lean 源码按原始字节保留。源码注释中指向原目录的相对路径只说明文件出处，复查无需这些路径。相关材料按上述固定链接和本目录的许可文本查阅。

## 许可范围

第三方部分保留原许可与版权声明。数学库及依赖请参阅 [Mathlib](credits/mathlib-LICENSE.txt)、[Batteries](credits/batteries-LICENSE.txt) 和 [Cli](credits/Cli-LICENSE.txt) 的许可文本。该版 Mathlib 锁定的 aesop、Qq、ProofWidgets4、importGraph、LeanSearchClient、plausible 与 Batteries 使用同一份 Apache-2.0 文本。

本项目新增部分的 [Apache-2.0 文本](credits/Apache-2.0-DRAFT.txt)为许可草案，尚未正式采用。上游许可不受影响。
