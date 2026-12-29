# Kloosterman 和与带权行列式方程的 Lean 形式化

作者与责任维护者为 [Xinyi Yang](https://github.com/YXY041209)。两个子目录是各自独立的 Lake 项目，使用同一份仓库级 [Apache-2.0 许可](LICENSE)。第三方证明来源见 [NOTICE](NOTICE)。

| 成果 | 中文论文 | 独立陈述与证明 | Palomar 配置路径 |
| --- | --- | --- | --- |
| [短区间 Kloosterman 和的联合矩](moments/README.md) | [PDF](moments/paper/article.pdf) · [TeX](moments/paper/article.tex) | [陈述](moments/Challenge.lean) · [证明](moments/Solution.lean) | `moments/comparator.json` |
| [受限均方与统一例外集](determinant/README.md) | [PDF](determinant/paper/article.pdf) · [TeX](determinant/paper/article.tex) | [陈述](determinant/Challenge.lean) · [证明](determinant/Solution.lean) | `determinant/comparator.json` |

## 阅读与复核

先读所选项目的 README 和论文，再将 `Challenge.lean` 中的数学定义与量词同论文逐一核对。两个项目都以 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 为准。依赖由各自的 `lake-manifest.json` 锁定。在配有对应 Lean 工具链及依赖的环境中，进入所选子目录，执行

```sh
lake build Challenge Solution
```

两个项目使用相同的入口模块名，需分别构建。每个 `Challenge.lean` 中仅有两条待比较定理使用 `sorry` 作为题面占位。独立的 `Solution.lean` 从同目录下的证明模块导入完整证明，不导入题面。配置允许的公理为 `propext`、`Quot.sound`、`Classical.choice`。

## 登记范围

每次选择一个子项目，使用同一仓库固定提交的完整 40 位 SHA 和上表中对应的配置路径。项目内的 `formalization.yaml` 分别披露数学来源、适用范围、自动化参与和复核状态。公开代码供读者复核，Palomar 的独立核验和登记需要另行完成。

本仓库依据 [Palomar 提交规范](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) 组织。研究与证明整理使用了 AI 辅助，具体参与范围见各个项目的说明。两项结论都没有声称解决哥德巴赫猜想。
