# 数学研究的 Lean 4 证明

五个文件均可独立编译，只使用 Lean 自带的库。各文件的验证范围如下。

| 文件 | 已形式化的结论 |
| --- | --- |
| [CylinderThree.lean](CylinderThree.lean) | 对所有正长度证明周长 3 的圆柱图的精确双罗马支配数。长度 1 时为 3，对每个整数 $n\ge 2$ 均为 $2n+2$。 |
| [PrismCounterexample.lean](PrismCounterexample.lean) | 按六个顶点的实际邻接关系量化全部 4096 种标号，证明三棱柱的双罗马支配数等于 6，从而反驳所考察的上界 3。 |
| [ResidueCertificate.lean](ResidueCertificate.lean) | 在模 55 的群上，对十一种目标剩余类分别给出达到最小代价的构造，并证明任意长度的生成元序列都满足相应下界。 |
| [BoundaryIdentity.lean](BoundaryIdentity.lean) | 证明二次型沿直线的整数恒等式、边界整除性，以及在所列素因子和非零条件下排除第三点的引理。 |
| [Axes.lean](Axes.lean) | 在有理数上证明两坐标轴上四点满足同一首一圆方程的乘积判据，并证明计数所用的整数对角项修正恒等式。 |

## 复核方法

本地验证使用 Lean 4.28.0-pre（提交 `38f3c0c45b8df6da2652faff6dcaa15afb5a6981`）的 WebAssembly 构建，五个文件均通过编译。可在兼容的 Lean 4 命令行环境中，从仓库根目录依次运行：

```sh
lean CylinderThree.lean
lean PrismCounterexample.lean
lean ResidueCertificate.lean
lean BoundaryIdentity.lean
lean Axes.lean
```

周长 3 的任意长度公式和三棱柱反例均覆盖从标号定义到结论的完整证明。其余三个文件分别验证对应研究中的特定引理或离散优化步骤。相关论文中的图到格化归、完整格点构造与圆数求和渐近式另有书面证明。五个文件均未使用证明占位符、自定义公理或 `native_decide`。

## 周长 3 的任意长度公式

`CylinderThree.IsDoubleRomanNumber n d` 同时断言两件事：存在权重恰为 `d` 的合法标号，且每个合法标号的权重都至少为 `d`。长度为 `n` 的三元组列表依次表示路径上的 `n` 个三角形。每个顶点可取 0、1、2、3 四种标号。列内每个顶点与其余两点相邻，列间只连接相邻列的同行顶点。端点外的零列不提供防守，也不计入标号的权重。

- `CylinderThree.lower` 证明全体合法标号的下界。当前列权重为 0、1、2 时，两侧列的总权重分别至少为 9、8、4。Lean 检验相邻两列权重的势函数满足起始、转移和终止不等式，再对剩余列数归纳。
- `CylinderThree.attained` 给出达到下界的标号。单个三角形用一个 3。长度至少为 2 时，每列恰有一个非零标号，所在行按三行循环，两端标 3，内部标 2。
- `CylinderThree.triangle` 和 `CylinderThree.cylinder` 分别给出长度 1 和任意长度 $n\ge 2$ 的最低权重。有限枚举只用于局部引理，主定理对长度没有上限。

本次编译退出码为 `0`，Lean 报告 `hasErrors = false`。已编译的 `CylinderThree.lean` 文件的 SHA-256 为 `df9dbe63893708e74d3fcc423f44d766af88ea700da4f962a25b5b4e7bd4ea6b`。
