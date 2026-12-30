# 平移子集和的素因子与重数界

Xinyi Yang · 组合数论 · Lean 4.34.1

[中文论文](paper/article.pdf) · [LaTeX 源码](paper/article.tex) · [Lean 推导](One.lean) · [完整证书下载](https://github.com/YXY041209/Xinyi-Yang-Math-Cottage/releases/download/shifted-subset-sums-lean-4.34.1/solution.ndjson.zst) · [内核输出](verification/solution.lean34.txt) · [来源与许可](NOTICE.md)


## 定理

给定 $n$ 个正整数，每个值最多出现 $d$ 次，其中 $n\ge 2$、$1\le d\le n$。从下标中任选一个非空子集，将对应项相加，再加同一个非负整数 $t$。同值而下标不同的项可以同时选取。记所有这些数的不同素因子总数为 $r_t$，最大素因子为 $P_t$。设

$$
T=\sum_{j=1}^n \left\lceil\frac{j}{d}\right\rceil,\qquad W=T^{3/4}\sqrt{\log T}.
$$

存在与序列、平移量和重数上限均无关的绝对常数 $C>0$，使得

$$
r_t\ge\pi(T)-C\frac{W}{\log T},\qquad P_t\ge T-CW.
$$

取 $t=0$、$a_j=\lceil j/d\rceil$，非空子集和恰好覆盖 $1$ 至 $T$ 的全部整数。于是 $r_0=\pi(T)$ 且 $P_0\le T$。结合素数定理可知，在所有允许的序列和平移量中，两个最小值分别以 $\pi(T)$ 和 $T$ 为渐近主项。这里不主张误差阶最优。

## 核验范围

**完整证明通过 Lean 4.34.1 默认内核回放。** [最终声明](verification/solution.lean34.txt)为 `ESS.Multi.verified : ESS.Multi.Result`，依赖的公理恰为 `propext`、`Classical.choice`、`Quot.sound`。本仓库提供作者的本地核验材料，未经 Palomar 验收或同行评审。

| 查阅位置 | 内容 |
| --- | --- |
| [定义](One.lean#L1159-L1168)与[下界](One.lean#L7004) | 下标集、重数限制、平移和及两个下界 |
| [构造](One.lean#L6200)与[最终命题](One.lean#L19909-L19916) | 一致下界和零平移的精确构造。渐近比值可由此推出，未另列 Lean 极限定理 |
| [推导入口](One.lean#L19915) | `ESS.Multi.combine` 以四项方程高度界和普通黎曼猜想为输入。单独编译这个文件只能复查带输入的推导 |
| [完整证书](https://github.com/YXY041209/Xinyi-Yang-Math-Cottage/releases/tag/shifted-subset-sums-lean-4.34.1) | 含两项输入的证明项及最终应用。最终定理没有待补的数学假设 |
| [回放程序](Replay34.lean)与[版本记录](verification/Versions.log) | 读取证书，从空内核环境回放，核对目标类型、证明项和可达公理 |

## 如何复查

1. 下载 [solution.ndjson.zst](https://github.com/YXY041209/Xinyi-Yang-Math-Cottage/releases/download/shifted-subset-sums-lean-4.34.1/solution.ndjson.zst)，放在与 `Replay34.lean` 相同的目录。GitHub 的源码压缩包不含此文件。
2. 在该目录使用 Zstandard 解压。压缩文件为 639,413,707 字节，解压后为 4,298,065,946 字节。用 [SHA-256 清单](verification/SHA256SUMS.txt)核对两个文件及两份源码。
3. 使用同一套 Lean 4.34.1 的 `lean` 和 `leanc` 编译回放程序。只回放证明数据无需另装 Mathlib。下列命令适用于已配置好工具链和 Zstandard 的 Windows PowerShell。

```powershell
lean --version
zstd -d solution.ndjson.zst -o solution.ndjson
if ($LASTEXITCODE -ne 0) { throw "解压失败" }
foreach ($line in Get-Content -LiteralPath 'verification/SHA256SUMS.txt') {
    $expected, $file = $line -split '  ', 2
    if ((Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash -ne $expected) {
        throw "摘要不符 $file"
    }
}
lean -j 2 -c Replay34.c Replay34.lean
if ($LASTEXITCODE -ne 0) { throw "Lean 编译失败" }
leanc -O3 -o Replay34.exe Replay34.c
if ($LASTEXITCODE -ne 0) { throw "链接失败" }
.\Replay34.exe solution.ndjson
if ($LASTEXITCODE -ne 0) { throw "回放失败" }
```

成功回放应同时看到内核接受证明、目标类型和三条公理，进程退出码为 0。此次记录有 193,738 个声明，从最终定理可达 192,184 个。详见[核验摘要](verification/replay.log)、[合并审计](verification/solution.audit.log)及[证明来源](NOTICE.md)。

单独审阅 `One.lean` 可在已配置 [Mathlib d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) 及其锁定依赖的同版环境中运行 `lean -j 2 -o One.olean One.lean`。
