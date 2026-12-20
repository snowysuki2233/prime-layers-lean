# 手记与 Lean 代码逐项核对

本文对应 [固定层里的素数有多少](notes/note.pdf)。统一记 $L=\log x$，$K=k-2$。Lean 里的小写 k 有时表示核函数，有些文件中的 K 是估计常数。请按各处声明的类型区分。

## 第 2 页 · 先把第 153 层的含义说清楚

[Thresholds.lean](Proofs/Thresholds.lean) 的 **Paper** 明列本手记选取的一组充分条件。**paper_463** 和 **paper_153** 核对了两组参数。对后一组，有

$$
\frac{2 E_*+2}{\kappa}=\frac{30.10}{0.1999}=150.575\ldots
$$

故可以选 $K=151$。**lower_for_paper_budget** 证明这组约束内不可能选到 $K=150$。因为 $\kappa$ 必须严格小于 $1/5$，且 $E_*$ 必须严格大于 $14$。这只说明该组不等式的局限。这里并没有把预印本对所有辅助参数的要求全部形式化。

上游工程的另一条接口 **JointThmCof.engineBodyAt** 要求

$$
K_0\ge\max\left(1,\left\lceil\frac{4D+4C+8}{\kappa}\right\rceil\right).
$$

**upstream_obstruction** 从这条不等式及接口给出的参数范围推出 $K_0=8$ 不可能。此处没有把原仓库的定理作为本项目的公理。第 10 层需要改动论证本身。

## 第 5 页 · 一条路径只离散化一次

| 文件及关键定理 | 已核验的部分 |
|---|---|
| [Domain](Proofs/Domain.lean) · closed_comparison_le | 算术解给出真实参数域中的点。空域对计数和模型测度均无贡献 |
| [Grid](Proofs/Grid.lean) · card_det_le、card_paths_of_det | 给定本原向量、行列式和条带，下一向量至多有 545 种。全路径的编码只记录一次网格位置 |
| [ActualPaths](Proofs/ActualPaths.lean) · supported_of_closed | 对上游 closedPaths 中权重非零、参数域非空的路径，从同一个见证点得到全程条带条件，并从核的支撑得到行列式标签 |
| [Paths](Proofs/Paths.lean) · u3 与 [ActualPaths](Proofs/ActualPaths.lean) · actual_u3 | 在声明中的带宽、核支撑、归一化和尺度条件下，归一化路径总权重及沿途模数均至多为 $x^\varepsilon$ |
| [Supported](Proofs/Supported.lean) 与 [Trace](Proofs/Trace.lean) · moment_subpower | 给定两项展开恒等式和单条有效路径误差界，可在真实算术矩与模型积分之间求和比较。已在上游的 momentA、Ncount、mainN 上表述 |

容易出错的地方是网格数。如果每一步都给参数重新取网格，总代价可能随 $R$ 次幂膨胀。这里先从一个非空参数域中取同一组坐标，再用一个网格点覆盖所有位置。常数 545 只用作上界。

## 第 6 页 · 矩估计

[Moments](Proofs/Moments.lean) 在 $J=\lfloor L^{0.95}\rfloor$、$R=\lceil L^{0.97}\rceil$ 时处理取整。最小目标 $K=8$ 下有

$$
\sqrt{\frac R{(J+1)^8}}\le\sqrt 2\, L^{-3.315}.
$$

**budget** 同时处理其余两项、乘法常数和 $x^{-1/4000}$ 误差。**seven_falls_short** 仅说明所选参数在 $K=7$ 时的指数不足，并不排除第 9 层成立。

[Transfer](Proofs/Transfer.lean) 的 **trace_decay** 将上述预算与 **moment_subpower** 串联。单区域误差使用 $AB x^{-1/3700}$，扣去 $x^{1/72000}$ 的求和代价后仍优于 $ABx^{-1/4000}$。它对上游算术矩给出带明确常数的 $AB L^{-2R\cdot 3.2}$ 上界，前提包括核与区间条件、两条展开式、单区域误差和对模型矩的逐点估计。取 $A=d_0YM$、$B=N'$ 时，$AB=d_0YMN'$。

**仍缺的工作** 包括把两条展开式、每条路径的计数误差、坏状态估计以及模型矩上界逐一推广到新参数。特别要复核随 $J,R$ 增长的边界划分复杂度与一致性。原假设里 $R$ 的上界依赖旧参数，不能照搬。

## 第 7 页 · 端点和余因子

- [Endpoint](Proofs/Endpoint.lean) 的 **windows_card_le** 证明一个乘积至多落在六个二进尺度里。这里的二进分解只是求和手段，素数集合的定义不依赖进制。
- [Weights](Proofs/Weights.lean) 与 [EndpointBudget](Proofs/EndpointBudget.lean) 的 **boxes_decay** 保留端点二次范数，用联合 Hölder 不等式求和。在两项系数能量界、局部配对界、支撑与迹界等假设下，得到 $O(MN'Y L^{-3.19})$。还需把这些抽象有限数组具体识别为手记里的局部矩阵数据。
- [Sparse](Proofs/Sparse.lean) 从 $h=2q$ 且 $q$ 为素数的稀疏支撑出发。给定所需的二次矩界，每个尺度节省到 $xL^{-2.095}$，再对尺度、分块和积分求和得到 $o(x/L)$。这一步含有二次矩假设，尚需把主弧、坏状态及配对误差一起控制后接到真实余因子和上。

## 第 3、4、8 页 · 还缺哪一步

[Bridge](Proofs/Bridge.lean) 定义了实际的取样集合、筛模型、两种总权重和 **AnalyticInputs**。缺少构造这些输入的完整解析证明，其中包括 Vaughan 分解、梅林反演、主项的一致下界和前述二次矩。各文件中相同或相近的指数本身不能证明两个对象相等。

一旦这些输入成立，[Powers](Proofs/Powers.lean) 可以在任意有限子集上扣除高次素数幂。[Counting](Proofs/Counting.lean) 证明素因子数恰为 $K+2$、无平方因子和不同选带不重数。[Bridge](Proofs/Bridge.lean) 的 **fixed_bands_count** 给出固定一组选带的 $x/\log^2 x$ 量级下界，**layer_if** 和 **ten_and_above** 由此条件性地推出无穷性。

无穷性只需要前 $K$ 个区间。进一步，[Uniform](Proofs/Uniform.lean) 的 **loglog_count** 验证了手记中额外的 $(\log\log x)^K$ 如何出现。对实际的几何区间，Lean 验证了它们互不相交，且存在足够多的合格指标。若每一组选带都有一致的冯·曼戈尔特权重下界 $c x/\log x$，则令 $u=1/(800\log 16)$，可得

$$
\#\{x\lt p\le2x:p\text{ 为素数},\ \omega(p-1)=K+2,\ p-1\text{ 无平方因子}\}
\ge \frac{(u\log\log x)^K}{K!}\frac{c x}{4\log^2 x}.
$$

这里所需的统一加权下界比固定一组选带的条件更强。该输入和覆盖所有素数的整层计数上界都尚未在这个仓库中证明。
