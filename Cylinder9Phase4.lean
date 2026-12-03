import Cylinder9Phase0
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder9Masks Cylinder9Upper
namespace Cylinder9Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s4_0 : Nat := rowsFast% f4 9 0 2
private theorem eq4_0 : block0 f4 = s4_0 := by decide +kernel
private noncomputable def s4_1 : Nat := rowsFast% s4_0 9 2 4
private theorem eq4_1 : block1 s4_0 = s4_1 := by decide +kernel
private noncomputable def s4_2 : Nat := rowsFast% s4_1 9 4 6
private theorem eq4_2 : block2 s4_1 = s4_2 := by decide +kernel
private noncomputable def s4_3 : Nat := rowsFast% s4_2 9 6 8
private theorem eq4_3 : block3 s4_2 = s4_3 := by decide +kernel
private noncomputable def s4_4 : Nat := rowsFast% s4_3 9 8 10
private theorem eq4_4 : block4 s4_3 = s4_4 := by decide +kernel
private noncomputable def s4_5 : Nat := rowsFast% s4_4 9 10 12
private theorem eq4_5 : block5 s4_4 = s4_5 := by decide +kernel
private noncomputable def s4_6 : Nat := rowsFast% s4_5 9 12 14
private theorem eq4_6 : block6 s4_5 = s4_6 := by decide +kernel
private noncomputable def s4_7 : Nat := rowsFast% s4_6 9 14 16
private theorem eq4_7 : block7 s4_6 = s4_7 := by decide +kernel
private noncomputable def s4_8 : Nat := rowsFast% s4_7 9 16 18
private theorem eq4_8 : block8 s4_7 = s4_8 := by decide +kernel
private noncomputable def s4_9 : Nat := rowsFast% s4_8 9 18 20
private theorem eq4_9 : block9 s4_8 = s4_9 := by decide +kernel
private noncomputable def s4_10 : Nat := rowsFast% s4_9 9 20 22
private theorem eq4_10 : block10 s4_9 = s4_10 := by decide +kernel
private noncomputable def s4_11 : Nat := rowsFast% s4_10 9 22 24
private theorem eq4_11 : block11 s4_10 = s4_11 := by decide +kernel
private noncomputable def s4_12 : Nat := rowsFast% s4_11 9 24 26
private theorem eq4_12 : block12 s4_11 = s4_12 := by decide +kernel
private noncomputable def s4_13 : Nat := rowsFast% s4_12 9 26 27
private theorem eq4_13 : block13 s4_12 = s4_13 := by decide +kernel
private theorem a4 : advance 9 f4 = s4_13 := blocks eq4_0 eq4_1 eq4_2 eq4_3 eq4_4 eq4_5 eq4_6 eq4_7 eq4_8 eq4_9 eq4_10 eq4_11 eq4_12 eq4_13
noncomputable def f5 : Nat := normData% s4_13 9 30 6
private theorem norm4 : normalize 9 30 (value 5-value 4) s4_13 = f5 := by decide +kernel
theorem p5 : profiles 9 30 12 value 5 = f5 := stepProfile 4 p4 a4 norm4
theorem g4 : Good 9 30 12 value 4 := stepGood 4 p4 a4 (by decide +kernel) (by decide +kernel)
private noncomputable def s5_0 : Nat := rowsFast% f5 9 0 2
private theorem eq5_0 : block0 f5 = s5_0 := by decide +kernel
private noncomputable def s5_1 : Nat := rowsFast% s5_0 9 2 4
private theorem eq5_1 : block1 s5_0 = s5_1 := by decide +kernel
private noncomputable def s5_2 : Nat := rowsFast% s5_1 9 4 6
private theorem eq5_2 : block2 s5_1 = s5_2 := by decide +kernel
private noncomputable def s5_3 : Nat := rowsFast% s5_2 9 6 8
private theorem eq5_3 : block3 s5_2 = s5_3 := by decide +kernel
private noncomputable def s5_4 : Nat := rowsFast% s5_3 9 8 10
private theorem eq5_4 : block4 s5_3 = s5_4 := by decide +kernel
private noncomputable def s5_5 : Nat := rowsFast% s5_4 9 10 12
private theorem eq5_5 : block5 s5_4 = s5_5 := by decide +kernel
private noncomputable def s5_6 : Nat := rowsFast% s5_5 9 12 14
private theorem eq5_6 : block6 s5_5 = s5_6 := by decide +kernel
private noncomputable def s5_7 : Nat := rowsFast% s5_6 9 14 16
private theorem eq5_7 : block7 s5_6 = s5_7 := by decide +kernel
private noncomputable def s5_8 : Nat := rowsFast% s5_7 9 16 18
private theorem eq5_8 : block8 s5_7 = s5_8 := by decide +kernel
private noncomputable def s5_9 : Nat := rowsFast% s5_8 9 18 20
private theorem eq5_9 : block9 s5_8 = s5_9 := by decide +kernel
private noncomputable def s5_10 : Nat := rowsFast% s5_9 9 20 22
private theorem eq5_10 : block10 s5_9 = s5_10 := by decide +kernel
private noncomputable def s5_11 : Nat := rowsFast% s5_10 9 22 24
private theorem eq5_11 : block11 s5_10 = s5_11 := by decide +kernel
private noncomputable def s5_12 : Nat := rowsFast% s5_11 9 24 26
private theorem eq5_12 : block12 s5_11 = s5_12 := by decide +kernel
private noncomputable def s5_13 : Nat := rowsFast% s5_12 9 26 27
private theorem eq5_13 : block13 s5_12 = s5_13 := by decide +kernel
private theorem a5 : advance 9 f5 = s5_13 := blocks eq5_0 eq5_1 eq5_2 eq5_3 eq5_4 eq5_5 eq5_6 eq5_7 eq5_8 eq5_9 eq5_10 eq5_11 eq5_12 eq5_13
noncomputable def f6 : Nat := normData% s5_13 9 30 6
private theorem norm5 : normalize 9 30 (value 6-value 5) s5_13 = f6 := by decide +kernel
theorem p6 : profiles 9 30 12 value 6 = f6 := stepProfile 5 p5 a5 norm5
theorem g5 : Good 9 30 12 value 5 := stepGood 5 p5 a5 (by decide +kernel) (by decide +kernel)
private noncomputable def s6_0 : Nat := rowsFast% f6 9 0 2
private theorem eq6_0 : block0 f6 = s6_0 := by decide +kernel
private noncomputable def s6_1 : Nat := rowsFast% s6_0 9 2 4
private theorem eq6_1 : block1 s6_0 = s6_1 := by decide +kernel
private noncomputable def s6_2 : Nat := rowsFast% s6_1 9 4 6
private theorem eq6_2 : block2 s6_1 = s6_2 := by decide +kernel
private noncomputable def s6_3 : Nat := rowsFast% s6_2 9 6 8
private theorem eq6_3 : block3 s6_2 = s6_3 := by decide +kernel
private noncomputable def s6_4 : Nat := rowsFast% s6_3 9 8 10
private theorem eq6_4 : block4 s6_3 = s6_4 := by decide +kernel
private noncomputable def s6_5 : Nat := rowsFast% s6_4 9 10 12
private theorem eq6_5 : block5 s6_4 = s6_5 := by decide +kernel
private noncomputable def s6_6 : Nat := rowsFast% s6_5 9 12 14
private theorem eq6_6 : block6 s6_5 = s6_6 := by decide +kernel
private noncomputable def s6_7 : Nat := rowsFast% s6_6 9 14 16
private theorem eq6_7 : block7 s6_6 = s6_7 := by decide +kernel
private noncomputable def s6_8 : Nat := rowsFast% s6_7 9 16 18
private theorem eq6_8 : block8 s6_7 = s6_8 := by decide +kernel
private noncomputable def s6_9 : Nat := rowsFast% s6_8 9 18 20
private theorem eq6_9 : block9 s6_8 = s6_9 := by decide +kernel
private noncomputable def s6_10 : Nat := rowsFast% s6_9 9 20 22
private theorem eq6_10 : block10 s6_9 = s6_10 := by decide +kernel
private noncomputable def s6_11 : Nat := rowsFast% s6_10 9 22 24
private theorem eq6_11 : block11 s6_10 = s6_11 := by decide +kernel
private noncomputable def s6_12 : Nat := rowsFast% s6_11 9 24 26
private theorem eq6_12 : block12 s6_11 = s6_12 := by decide +kernel
private noncomputable def s6_13 : Nat := rowsFast% s6_12 9 26 27
private theorem eq6_13 : block13 s6_12 = s6_13 := by decide +kernel
private theorem a6 : advance 9 f6 = s6_13 := blocks eq6_0 eq6_1 eq6_2 eq6_3 eq6_4 eq6_5 eq6_6 eq6_7 eq6_8 eq6_9 eq6_10 eq6_11 eq6_12 eq6_13
noncomputable def f7 : Nat := normData% s6_13 9 30 6
private theorem norm6 : normalize 9 30 (value 7-value 6) s6_13 = f7 := by decide +kernel
theorem p7 : profiles 9 30 12 value 7 = f7 := stepProfile 6 p6 a6 norm6
theorem g6 : Good 9 30 12 value 6 := stepGood 6 p6 a6 (by decide +kernel) (by decide +kernel)
private noncomputable def s7_0 : Nat := rowsFast% f7 9 0 2
private theorem eq7_0 : block0 f7 = s7_0 := by decide +kernel
private noncomputable def s7_1 : Nat := rowsFast% s7_0 9 2 4
private theorem eq7_1 : block1 s7_0 = s7_1 := by decide +kernel
private noncomputable def s7_2 : Nat := rowsFast% s7_1 9 4 6
private theorem eq7_2 : block2 s7_1 = s7_2 := by decide +kernel
private noncomputable def s7_3 : Nat := rowsFast% s7_2 9 6 8
private theorem eq7_3 : block3 s7_2 = s7_3 := by decide +kernel
private noncomputable def s7_4 : Nat := rowsFast% s7_3 9 8 10
private theorem eq7_4 : block4 s7_3 = s7_4 := by decide +kernel
private noncomputable def s7_5 : Nat := rowsFast% s7_4 9 10 12
private theorem eq7_5 : block5 s7_4 = s7_5 := by decide +kernel
private noncomputable def s7_6 : Nat := rowsFast% s7_5 9 12 14
private theorem eq7_6 : block6 s7_5 = s7_6 := by decide +kernel
private noncomputable def s7_7 : Nat := rowsFast% s7_6 9 14 16
private theorem eq7_7 : block7 s7_6 = s7_7 := by decide +kernel
private noncomputable def s7_8 : Nat := rowsFast% s7_7 9 16 18
private theorem eq7_8 : block8 s7_7 = s7_8 := by decide +kernel
private noncomputable def s7_9 : Nat := rowsFast% s7_8 9 18 20
private theorem eq7_9 : block9 s7_8 = s7_9 := by decide +kernel
private noncomputable def s7_10 : Nat := rowsFast% s7_9 9 20 22
private theorem eq7_10 : block10 s7_9 = s7_10 := by decide +kernel
private noncomputable def s7_11 : Nat := rowsFast% s7_10 9 22 24
private theorem eq7_11 : block11 s7_10 = s7_11 := by decide +kernel
private noncomputable def s7_12 : Nat := rowsFast% s7_11 9 24 26
private theorem eq7_12 : block12 s7_11 = s7_12 := by decide +kernel
private noncomputable def s7_13 : Nat := rowsFast% s7_12 9 26 27
private theorem eq7_13 : block13 s7_12 = s7_13 := by decide +kernel
private theorem a7 : advance 9 f7 = s7_13 := blocks eq7_0 eq7_1 eq7_2 eq7_3 eq7_4 eq7_5 eq7_6 eq7_7 eq7_8 eq7_9 eq7_10 eq7_11 eq7_12 eq7_13
noncomputable def f8 : Nat := normData% s7_13 9 30 6
private theorem norm7 : normalize 9 30 (value 8-value 7) s7_13 = f8 := by decide +kernel
theorem p8 : profiles 9 30 12 value 8 = f8 := stepProfile 7 p7 a7 norm7
theorem g7 : Good 9 30 12 value 7 := stepGood 7 p7 a7 (by decide +kernel) (by decide +kernel)
end Cylinder9Certificate
