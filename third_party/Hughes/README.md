# 来源与修改说明

上游项目为 Scott D. Hughes 的 [chowla-shifted-primes-lean，版本 v1.0.0](https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0)。以下九个文件取自上游 src 目录，按原字节保留在本项目根目录。此处附上游的 [LICENSE](LICENSE) 和 [NOTICE](NOTICE)，其中也列出了完整上游工程涉及的其他组件。本项目没有打包整个上游项目。

- RegDefs.lean
- CountDefs.lean
- DirtyGen.lean
- DirtyDefs.lean
- EngineDefs.lean
- RootDefs.lean
- RootDecompDefs479.lean
- RootPathMass479.lean
- PathMassProof513.lean

在本项目根目录运行以下命令可核对这九个文件的哈希值。

~~~sh
sha256sum -c third_party/Hughes/SHA256SUMS
~~~

[Moments.lean](../../Proofs/Moments.lean) 基于上游 src/RootA.lean 与 src/RootAProof.lean 改写，保留 Apache-2.0 许可及文件头的修改说明。这里将 $J$ 与 $R$ 的增长指数分开，重新估计常数余量，并处理整数取整。原证明没有为这里的参数作出结论。

[JointThmCof.lean 第 227 行](https://github.com/scottdhughes/chowla-shifted-primes-lean/blob/v1.0.0/src/JointThmCof.lean#L227-L232) 用于核对原接口的参数门槛。该文件未打包，Thresholds.lean 只核验从声明中抄录的不等式。

Copyright 2026 Scott D. Hughes. Upstream material and the adaptation described above are distributed under the Apache License, Version 2.0. No endorsement by the upstream author is implied.
