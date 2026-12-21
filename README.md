## 0.6 更新（2026-12-21）

[0.6 源码与说明包](prime-layers-lean-v0.6.zip) · [定理与公理依赖记录](LayerSix-check.txt) · [解析核验记录](analytic-audit-06.txt)

0.6 研究草稿陈述：对每个固定整数 $k\ge 10$，有无穷多个素数 $p$ 满足 $\omega(p-1)=k$；包中 Lean 陈述还要求 $p-1$ 无平方因子。推导、整理和 Lean 代码由 6.3 Astra Pro（ChatGPT）生成，闻铭提出问题；证明使用有署名的上游成果，详见包内说明。

包内记录报告 Lean 4.35.0 核验和公理依赖；上游工程采用证明导出文件重建，尚未从干净缓存重新编译全部源文件。本次上传未独立复跑，成果尚未同行评审，首创性未查证。

以下为此前版本的说明，其候选状态指此前版本。

# 固定层里的素数有多少？

**研究草稿 · 部分引理已用 Lean 4 验证 · 第 10 层仍是候选结论**

## 两篇公开草稿

[三重对数与素数的倒数和（公开草稿）](./三重对数与素数的倒数和-公开草稿.pdf)

[固定层里的素数有多少（公开草稿）](./固定层里的素数有多少-公开草稿.pdf)

`notes/` 中保留项目包原有的 PDF 和 LaTeX；它们与根目录的公开草稿是不同文件。

设 $\omega(n)$ 表示 $n$ 的不同素因子数。把满足 $\omega(p-1)=k$ 的素数 $p$ 放进第 $k$ 层。这个项目从一个倒数和问题出发，研究固定一层之后，里面是否有无穷多个素数。

| 手记 | 内容 | 验证进度 |
|---|---|---|
| [三重对数与素数的倒数和](notes/triple.pdf) | 取层号 $1,2,4,8,\ldots$，预期倒数和为 $\log\log\log x/\log 2+O(1)$ | 书面推导。此仓库未形式化这篇手记 |
| [固定层里的素数有多少](notes/note.pdf) | 研究从第 153 层降到第 10 层的候选证明 | 已核验部分推导和条件定理。完整的无条件结论仍待证明 |

起因很简单。即使第 $k$ 层的素数倒数和在 $k\to\infty$ 时趋于 1，也不能推出任意固定层有无穷多项。我们选取

$$
p=1+2q\prod_{i=1}^K r_i
$$

其中 $r_i$ 来自互不相交的奇素数区间，$q$ 是更大的素数。只要 $p$ 为素数就能精确定位到第 $K+2$ 层，而且 $p-1$ 无平方因子。

## 先看定理的前提

[Bridge.lean](Proofs/Bridge.lean) 中的 **ten_and_above** 需要先为每个固定的 $K\ge8$ 构造 **AnalyticInputs K**。项目还没有给出这个构造。即使所有 Lean 文件编译通过、所有公理检查通过，这个前提仍然在。

- **lower** 要求在具体的样本集上给出筛模型主项下界。
- **count、boxes** 要求给出实际的分块与积分数据，验证支撑、可积性、权重和二次矩估计。二次矩界出现在 [CofactorExpansion](Proofs/Sparse.lean) 的最后一个条件里。
- **residual** 要把真正的冯·曼戈尔特函数与筛模型之差同这些积分联系起来，证明剩余误差是 $o(x/\log x)$。

这个接口允许任意满足条件的积分数据。形式上，若已知真实差值是小量，可以取空分块。因此，单独引用这个条件定理不能替代解析证明。下面的路径、矩与端点文件验证若干独立的中间环节，它们尚未合成上述输入。详细对应关系见 [核验清单](CHECKLIST.md)。

## 在本地复核

需要 Lean 4.35.0 和 Lake。版本由 [lean-toolchain](lean-toolchain) 与 [lake-manifest.json](lake-manifest.json) 固定。安装 elan 后在项目根目录运行

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean CheckAll.lean
~~~

[Audit.lean](Audit.lean) 会打印主要定理的完整类型、尚需提供的解析输入和关键引理的公理依赖。[核验记录](checks/audit.txt) 供对照。[CheckAll.lean](CheckAll.lean) 扫描 17 个本项目模块与 9 个上游模块的声明，遇到允许列表之外的公理就报错。参见[完整扫描结果](checks/all-declarations.txt)和[构建说明](checks/BUILD.md)。请同时查看前提和公理列表。若机器内存有限，可在构建前设置环境变量 LEAN_NUM_THREADS 为 2。首次下载 Mathlib 缓存需要数 GB 磁盘空间。

两篇手记的 TeX 源码和图表随附在 notes 目录里。使用 XeLaTeX，以该目录为工作目录，分别对 triple.tex 和 note.tex 编译两次。所需字体包括 Noto Serif CJK SC、Noto Sans CJK SC 与 Latin Modern Roman。

## 问题与致谢

闻铭提出问题并参与讨论；本项目的推导、手记整理和 Lean 代码由 6.3 Astra Pro（ChatGPT）生成。闻铭不将其视为自己的研究成果。研究草稿公开供复核，不主张结果优先权或首次发现。

研究所依据的预印本是 Scott D. Hughes 的 [Two-point Chowla and multiplicative functions at shifted primes](https://arxiv.org/abs/2612.15815v1)，2026 年 12 月 9 日提交。另见 [Hughes 的 Lean 4 项目](https://github.com/scottdhughes/chowla-shifted-primes-lean) 和 [Fouvry 与 Tenenbaum 的论文](https://arxiv.org/abs/2004.04766)。第 10 层的改动属于本项目的探索，原论文未为这组参数给出结论。

根目录九个上游 Lean 文件及 Moments.lean 的改写部分保留上游的 Apache-2.0 许可。详见 [来源与许可](third_party/Hughes/README.md)。若转发，请保留原作者署名、许可和修改说明。
