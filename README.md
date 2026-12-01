# 数学研究的 Lean 4 证明

四个文件均可独立编译，只使用 Lean 自带的库。各文件的验证范围如下。

| 文件 | 已形式化的结论 |
| --- | --- |
| [PrismCounterexample.lean](PrismCounterexample.lean) | 按六个顶点的实际邻接关系量化全部 4096 种标号，证明三棱柱的双罗马支配数等于 6，从而反驳所考察的上界 3。 |
| [ResidueCertificate.lean](ResidueCertificate.lean) | 在模 55 的群上，对十一种目标剩余类分别给出达到最小代价的构造，并证明任意长度的生成元序列都满足相应下界。 |
| [BoundaryIdentity.lean](BoundaryIdentity.lean) | 证明二次型沿直线的整数恒等式、边界整除性，以及在所列素因子和非零条件下排除第三点的引理。 |
| [Axes.lean](Axes.lean) | 在有理数上证明两坐标轴上四点满足同一首一圆方程的乘积判据，并证明计数所用的整数对角项修正恒等式。 |

## 复核方法

本地验证使用 Lean 4.28.0-pre（提交 `38f3c0c45b8df6da2652faff6dcaa15afb5a6981`）的 WebAssembly 构建，四个文件均通过编译。可在兼容的 Lean 4 命令行环境中，从仓库根目录依次运行：

```sh
lean PrismCounterexample.lean
lean ResidueCertificate.lean
lean BoundaryIdentity.lean
lean Axes.lean
```

三棱柱反例覆盖从标号定义到结论的完整证明。其余三个文件分别验证对应研究中的特定引理或离散优化步骤。相关论文中的图到格化归、完整格点构造与圆数求和渐近式另有书面证明。四个文件均未使用证明占位符、自定义公理或 `native_decide`。
