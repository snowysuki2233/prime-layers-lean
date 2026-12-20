# 核验环境与范围

2026-12-20 在 Linux x86_64 完成本地构建。

- Lean 4.35.0，提交 eb6cafb7290e8bd5f2937522d8d804f58f02bafc
- Lake 5.0.0-src+eb6cafb
- Mathlib v4.35.0，锁文件中的提交 56a005855ea17e0b0958f73ec801ae140b0a1679
- 上游项目 scottdhughes/chowla-shifted-primes-lean v1.0.0

使用 Lake 的 --packages 选项将依赖指到本机已下载的源码与 Mathlib 缓存。没有覆盖本项目中的 Lean 文件。压缩包使用正常的 Git 依赖锁文件，不含本机路径、编译产物或依赖缓存。本次没有从一台空白机器重新执行 Git 下载流程。

## 本次检查

1. Lake 构建根模块 Layers 成功。最后一次增量构建报告 9074 个任务，包括依赖及缓存命中。构建输出包含 Mathlib 新模块系统的兼容性提示。项目保留上游传统导入方式。
2. [Audit.lean](../Audit.lean) 输出了关键定理的类型及 30 条公理检查，见 [audit.txt](audit.txt)。首先查看 ten_and_above 的第一个参数。
3. [CheckAll.lean](../CheckAll.lean) 扫描 26 个模块中的 728 个声明，包括定义、辅助声明和定理。没有超出 propext、Classical.choice、Quot.sound 的公理依赖，见 [all-declarations.txt](all-declarations.txt)。新增或删除模块后需相应调整脚本末尾的模块数核对。
4. 对上游的九个 Lean 文件逐一作了字节比较。校验值记录在 [SHA256SUMS](../third_party/Hughes/SHA256SUMS)。

公理扫描能识别依赖占位证明的声明。它无法把定理本身的前提变成已证事实，也不能检验手记中的每个对象都已经译成相应的 Lean 定义。待完成的数学工作列在 [核验清单](../CHECKLIST.md)。
