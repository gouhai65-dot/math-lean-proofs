# 数学研究的 Lean 4 证明

所有证明只使用 Lean 自带的库。下表列出原有八个独立文件。周长 6 至 9 的下界及复核方法见文末。

| 文件 | 已形式化的结论 |
| --- | --- |
| [CylinderThree.lean](CylinderThree.lean) | 对所有正长度证明周长 3 的圆柱图的精确双罗马支配数。长度 1 时为 3，对每个整数 $n\ge 2$ 均为 $2n+2$。 |
| [CylinderFour.lean](CylinderFour.lean) | 周长 4，在长度 2 时最小权重为 6。其余正长度的最小权重为 $\lfloor(11n+6)/4\rfloor$。 |
| [CylinderFive.lean](CylinderFive.lean) | 周长 5，在长度 1、2、3 时分别为 6、9、12，自长度 4 起为 $3n+4$。 |
| [WiderCylinderWitnesses.lean](WiderCylinderWitnesses.lean) | 周长 6、7、8、9，对任意长度构造达到下表权重的合法标号，证明这些权重给出上界。 |
| [PrismCounterexample.lean](PrismCounterexample.lean) | 按六个顶点的实际邻接关系量化全部 4096 种标号，证明三棱柱的双罗马支配数等于 6，从而反驳所考察的上界 3。 |
| [ResidueCertificate.lean](ResidueCertificate.lean) | 在模 55 的群上，对十一种目标剩余类分别给出达到最小代价的构造，并证明任意长度的生成元序列都满足相应下界。 |
| [BoundaryIdentity.lean](BoundaryIdentity.lean) | 证明二次型沿直线的整数恒等式、边界整除性，以及在所列素因子和非零条件下排除第三点的引理。 |
| [Axes.lean](Axes.lean) | 在有理数上证明两坐标轴上四点满足同一首一圆方程的乘积判据，并证明计数所用的整数对角项修正恒等式。 |

## 复核方法

本地验证使用 Lean 4.28.0-pre（提交 `38f3c0c45b8df6da2652faff6dcaa15afb5a6981`）的 WebAssembly 构建，八个文件均通过编译。可在兼容的 Lean 4 命令行环境中，从仓库根目录依次运行：

```sh
lean CylinderThree.lean
lean CylinderFour.lean
lean CylinderFive.lean
lean WiderCylinderWitnesses.lean
lean PrismCounterexample.lean
lean ResidueCertificate.lean
lean BoundaryIdentity.lean
lean Axes.lean
```

周长 3、4、5 的任意长度公式和三棱柱反例均覆盖从标号定义到最小值的完整证明。`WiderCylinderWitnesses.lean` 证明周长 6 至 9 的上界。剩余三个文件分别验证对应研究中的特定引理或离散优化步骤。相关论文中的图到格化归、完整格点构造与圆数求和渐近式另有书面证明。八个文件均未使用证明占位符、自定义公理或 `native_decide`。

## 周长 3 的任意长度公式

`CylinderThree.IsDoubleRomanNumber n d` 同时断言两件事：存在权重恰为 `d` 的合法标号，且每个合法标号的权重都至少为 `d`。长度为 `n` 的三元组列表依次表示路径上的 `n` 个三角形。每个顶点可取 0、1、2、3 四种标号。列内每个顶点与其余两点相邻，列间只连接相邻列的同行顶点。端点外的零列不提供防守，也不计入标号的权重。

- `CylinderThree.lower` 证明全体合法标号的下界。当前列权重为 0、1、2 时，两侧列的总权重分别至少为 9、8、4。Lean 检验相邻两列权重的势函数满足起始、转移和终止不等式，再对剩余列数归纳。
- `CylinderThree.attained` 给出达到下界的标号。单个三角形用一个 3。长度至少为 2 时，每列恰有一个非零标号，所在行按三行循环，两端标 3，内部标 2。
- `CylinderThree.triangle` 和 `CylinderThree.cylinder` 分别给出长度 1 和任意长度 $n\ge 2$ 的最低权重。有限枚举只用于局部引理，主定理对长度没有上限。

本次编译退出码为 `0`，Lean 报告 `hasErrors = false`。已编译的 `CylinderThree.lean` 文件的 SHA-256 为 `df9dbe63893708e74d3fcc423f44d766af88ea700da4f962a25b5b4e7bd4ea6b`。

## 周长 4、5 的最小值

`CylinderFour.exactNumber` 和 `CylinderFive.exactNumber` 对每个自然数长度同时证明下界和可达性。图按列编码，列内首尾相邻，路径两端分别检查。局部支配条件对 0、1、2、3 四种标号直接求值。两份证明均从每个顶点所需的外部防守推导相邻列之间的权重不等式，再用有限势函数和对剩余长度的归纳证明下界。周长 5、长度 2 的情形另行检查，排除了两列权重都是 4 的可能。上界由具体的列标号和可任意重复的列块给出。

## 周长 6 至 9 的精确公式

令 $U_m(n)$ 表示下表的构造权重。最后一列从长度 1 起顺序列出，之后按 $U_m(n+p)=U_m(n)+d$（$n\ge h$）延拓。文件中的四个 `attained` 定理各自量化任意长度，并给出长度、权重与顶点支配条件均符合要求的标号。证明通过检查每个重复列块的两侧邻接关系，把有限构造延拓到任意长度。四个周长的全体合法标号下界也已通过 Lean 核验，因此每行的构造权重都等于双罗马支配数。

| 周长 $m$ | 起点 $h$ | 周期 $p$ | 增量 $d$ | 初始构造权重 |
| --- | --- | --- | --- | --- |
| 6 | 1 | 3 | 12 | 6, 11, 15 |
| 7 | 5 | 2 | 9 | 8, 12, 18, 21, 27, 32 |
| 8 | 12 | 10 | 54 | 8, 12, 18, 24, 29, 35, 40, 46, 51, 57, 62, 68, 73, 79, 84, 90, 95, 100, 106, 112, 117 |
| 9 | 4 | 1 | 6 | 9, 15, 21, 28 |

上界文件及周长 4、5 的独立证明曾在 Lean 4.28.0-pre 环境中编译，均返回 `exit_code=0`，编译器报告 `hasErrors = false`。

## 周长 6、7 的下界与精确值

[FrontierBits.lean](FrontierBits.lean) 定义逐列扫描与预算位集，证明加入新列、吸收环内相邻顶点的防守、预算截断和周期延拓的可靠性。[周长 6 证书](Cylinder6Certificate.lean) 与[周长 7 证书](Cylinder7Certificate.lean) 用内核归约检查有限前缀和完整状态的周期等式。两份证书的周期起点和周期分别为 $(10,3)$ 和 $(11,2)$。

[周长 6 下界](Cylinder6Lower.lean) 和[周长 7 下界](Cylinder7Lower.lean) 从任意合法列标号归纳得到可达状态，再由终端检查推出权重下界。`Cylinder6Lower.exactNumber` 和 `Cylinder7Lower.exactNumber` 使用上界模块相同的 `Col`、`LegalFrom`、`cost` 和 `value`，同时断言最小权重可达，且所有合法标号都满足下界。空列表对应长度零与权重零。

本地使用原生 Lean 4.28.0（提交 `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`）编译。可在仓库根目录运行以下命令：

```sh
export LEAN_PATH=.
for module in WiderCylinderWitnesses FrontierBits Cylinder6Certificate Cylinder7Certificate Cylinder6Lower Cylinder7Lower; do
  lean -j1 -s 65536 -o "$module.olean" "$module.lean" || exit 1
done
printf '%s\n' 'import Cylinder6Lower' 'import Cylinder7Lower' \
  '#print axioms Cylinder6Lower.exactNumber' '#print axioms Cylinder7Lower.exactNumber' | lean --stdin
```

两个精确值定理的 `#print axioms` 均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。

## 周长 8、9 的下界与精确值

`Cylinder8Lower.exactNumber` 和 `Cylinder9Lower.exactNumber` 对每个自然数长度同时证明两件事：存在权重恰好为 `value n` 的合法标号，且每个合法标号的权重都至少为 `value n`。标号可取 0、1、2、3，路径两端使用不提供防守的零列。长度为零时权重为零。周长 8 从长度 12 起，每增加十列最小权重增加 54。周长 9 在长度 1、2、3 时的最小权重分别为 9、15、21，从长度 4 起为 $6n+4$。这两个延拓公式也各有对应的 Lean 定理 `periodicTail` 与 `linearTail`。[周长 8 的定理](Cylinder8Lower.lean) · [周长 9 的定理](Cylinder9Lower.lean)

每一行的状态记录该点尚欠的防守量，或该点能够提供的防守。检查器先按行加入一列，再处理环上的左右邻接关系。归纳证明将每个合法标号送到一个由位集表示的状态，并把该状态的预算与标号权重联系起来。端点检查给出下界，最后与同一标号模型中已经达到该权重的构造合并。[周长 8 的标号归纳](Cylinder8Bridge.lean) · [周长 9 的标号归纳](Cylinder9Bridge.lean)

| 周长 | 行状态数 | 已检查的转移起始长度 | 核验相等的完整归一化状态 |
| --- | ---: | --- | --- |
| 8 | 390625 | 0 至 28 | 长度 19 和 29 |
| 9 | 1953125 | 0 至 11 | 长度 11 和 12 |

每个行状态对应 64 个预算位。Lean 内核逐块核验行掩码、状态转移、预算归一化和终端检查。生成候选自然数的程序只提供数据，每一块都有针对原始转移的内核等式证明。完整状态重合后，由递推及权重增量的周期性覆盖其余所有长度。[通用周期定理](FrontierBits.lean) · [分块等式的组合](FrontierLinks.lean) · [周长 8 证书](Cylinder8Certificate.lean) · [周长 9 证书](Cylinder9Certificate.lean)

从仓库根目录可用原生 Lean 4.28.0 依次复核两个精确值定理。下面的脚本在第一次编译失败时退出。中间 `.olean` 文件需要数 GB 的磁盘空间。

```sh
set -eu
export LEAN_PATH=.
build() { lean -j1 -s 65536 -o "$1.olean" "$1.lean"; }
for m in WiderCylinderWitnesses FrontierBits FrontierLinks FrontierCheckpoint FrontierFastData; do
  build "$m"
done
for w in 8 9; do
  build "Cylinder${w}Masks"
  build "Cylinder${w}Bridge"
  case "$w" in
    8) offsets="0 4 8 12 16 20 24 28" ;;
    9) offsets="0 4 8" ;;
  esac
  for n in $offsets; do build "Cylinder${w}Phase${n}"; done
  build "Cylinder${w}Certificate"
  build "Cylinder${w}Lower"
done
for w in 6 7; do
  build "Cylinder${w}Certificate"
  build "Cylinder${w}Lower"
done
lean VerifyWider.lean
```

本次验证使用原生 Lean 4.28.0（提交 `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`）。最后一步打印四个精确值定理的公理清单，分别核对四套顶点判定对全部 $4^5$ 个局部标号的取值，并检查上表的初始权重。四个定理均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[复核文件](VerifyWider.lean)
