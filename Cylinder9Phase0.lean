import Cylinder9Masks
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder9Masks Cylinder9Upper
namespace Cylinder9Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable def f0 : Nat := seedData% 9 30 12
theorem p0 : profiles 9 30 12 value 0 = f0 := by decide +kernel
private noncomputable def s0_0 : Nat := rowsFast% f0 9 0 2
private theorem eq0_0 : block0 f0 = s0_0 := by decide +kernel
private noncomputable def s0_1 : Nat := rowsFast% s0_0 9 2 4
private theorem eq0_1 : block1 s0_0 = s0_1 := by decide +kernel
private noncomputable def s0_2 : Nat := rowsFast% s0_1 9 4 6
private theorem eq0_2 : block2 s0_1 = s0_2 := by decide +kernel
private noncomputable def s0_3 : Nat := rowsFast% s0_2 9 6 8
private theorem eq0_3 : block3 s0_2 = s0_3 := by decide +kernel
private noncomputable def s0_4 : Nat := rowsFast% s0_3 9 8 10
private theorem eq0_4 : block4 s0_3 = s0_4 := by decide +kernel
private noncomputable def s0_5 : Nat := rowsFast% s0_4 9 10 12
private theorem eq0_5 : block5 s0_4 = s0_5 := by decide +kernel
private noncomputable def s0_6 : Nat := rowsFast% s0_5 9 12 14
private theorem eq0_6 : block6 s0_5 = s0_6 := by decide +kernel
private noncomputable def s0_7 : Nat := rowsFast% s0_6 9 14 16
private theorem eq0_7 : block7 s0_6 = s0_7 := by decide +kernel
private noncomputable def s0_8 : Nat := rowsFast% s0_7 9 16 18
private theorem eq0_8 : block8 s0_7 = s0_8 := by decide +kernel
private noncomputable def s0_9 : Nat := rowsFast% s0_8 9 18 20
private theorem eq0_9 : block9 s0_8 = s0_9 := by decide +kernel
private noncomputable def s0_10 : Nat := rowsFast% s0_9 9 20 22
private theorem eq0_10 : block10 s0_9 = s0_10 := by decide +kernel
private noncomputable def s0_11 : Nat := rowsFast% s0_10 9 22 24
private theorem eq0_11 : block11 s0_10 = s0_11 := by decide +kernel
private noncomputable def s0_12 : Nat := rowsFast% s0_11 9 24 26
private theorem eq0_12 : block12 s0_11 = s0_12 := by decide +kernel
private noncomputable def s0_13 : Nat := rowsFast% s0_12 9 26 27
private theorem eq0_13 : block13 s0_12 = s0_13 := by decide +kernel
private theorem a0 : advance 9 f0 = s0_13 := blocks eq0_0 eq0_1 eq0_2 eq0_3 eq0_4 eq0_5 eq0_6 eq0_7 eq0_8 eq0_9 eq0_10 eq0_11 eq0_12 eq0_13
noncomputable def f1 : Nat := normData% s0_13 9 30 9
private theorem norm0 : normalize 9 30 (value 1-value 0) s0_13 = f1 := by decide +kernel
theorem p1 : profiles 9 30 12 value 1 = f1 := stepProfile 0 p0 a0 norm0
theorem g0 : Good 9 30 12 value 0 := stepGood 0 p0 a0 (by decide +kernel) (by decide +kernel)
private noncomputable def s1_0 : Nat := rowsFast% f1 9 0 2
private theorem eq1_0 : block0 f1 = s1_0 := by decide +kernel
private noncomputable def s1_1 : Nat := rowsFast% s1_0 9 2 4
private theorem eq1_1 : block1 s1_0 = s1_1 := by decide +kernel
private noncomputable def s1_2 : Nat := rowsFast% s1_1 9 4 6
private theorem eq1_2 : block2 s1_1 = s1_2 := by decide +kernel
private noncomputable def s1_3 : Nat := rowsFast% s1_2 9 6 8
private theorem eq1_3 : block3 s1_2 = s1_3 := by decide +kernel
private noncomputable def s1_4 : Nat := rowsFast% s1_3 9 8 10
private theorem eq1_4 : block4 s1_3 = s1_4 := by decide +kernel
private noncomputable def s1_5 : Nat := rowsFast% s1_4 9 10 12
private theorem eq1_5 : block5 s1_4 = s1_5 := by decide +kernel
private noncomputable def s1_6 : Nat := rowsFast% s1_5 9 12 14
private theorem eq1_6 : block6 s1_5 = s1_6 := by decide +kernel
private noncomputable def s1_7 : Nat := rowsFast% s1_6 9 14 16
private theorem eq1_7 : block7 s1_6 = s1_7 := by decide +kernel
private noncomputable def s1_8 : Nat := rowsFast% s1_7 9 16 18
private theorem eq1_8 : block8 s1_7 = s1_8 := by decide +kernel
private noncomputable def s1_9 : Nat := rowsFast% s1_8 9 18 20
private theorem eq1_9 : block9 s1_8 = s1_9 := by decide +kernel
private noncomputable def s1_10 : Nat := rowsFast% s1_9 9 20 22
private theorem eq1_10 : block10 s1_9 = s1_10 := by decide +kernel
private noncomputable def s1_11 : Nat := rowsFast% s1_10 9 22 24
private theorem eq1_11 : block11 s1_10 = s1_11 := by decide +kernel
private noncomputable def s1_12 : Nat := rowsFast% s1_11 9 24 26
private theorem eq1_12 : block12 s1_11 = s1_12 := by decide +kernel
private noncomputable def s1_13 : Nat := rowsFast% s1_12 9 26 27
private theorem eq1_13 : block13 s1_12 = s1_13 := by decide +kernel
private theorem a1 : advance 9 f1 = s1_13 := blocks eq1_0 eq1_1 eq1_2 eq1_3 eq1_4 eq1_5 eq1_6 eq1_7 eq1_8 eq1_9 eq1_10 eq1_11 eq1_12 eq1_13
noncomputable def f2 : Nat := normData% s1_13 9 30 6
private theorem norm1 : normalize 9 30 (value 2-value 1) s1_13 = f2 := by decide +kernel
theorem p2 : profiles 9 30 12 value 2 = f2 := stepProfile 1 p1 a1 norm1
theorem g1 : Good 9 30 12 value 1 := stepGood 1 p1 a1 (by decide +kernel) (by decide +kernel)
private noncomputable def s2_0 : Nat := rowsFast% f2 9 0 2
private theorem eq2_0 : block0 f2 = s2_0 := by decide +kernel
private noncomputable def s2_1 : Nat := rowsFast% s2_0 9 2 4
private theorem eq2_1 : block1 s2_0 = s2_1 := by decide +kernel
private noncomputable def s2_2 : Nat := rowsFast% s2_1 9 4 6
private theorem eq2_2 : block2 s2_1 = s2_2 := by decide +kernel
private noncomputable def s2_3 : Nat := rowsFast% s2_2 9 6 8
private theorem eq2_3 : block3 s2_2 = s2_3 := by decide +kernel
private noncomputable def s2_4 : Nat := rowsFast% s2_3 9 8 10
private theorem eq2_4 : block4 s2_3 = s2_4 := by decide +kernel
private noncomputable def s2_5 : Nat := rowsFast% s2_4 9 10 12
private theorem eq2_5 : block5 s2_4 = s2_5 := by decide +kernel
private noncomputable def s2_6 : Nat := rowsFast% s2_5 9 12 14
private theorem eq2_6 : block6 s2_5 = s2_6 := by decide +kernel
private noncomputable def s2_7 : Nat := rowsFast% s2_6 9 14 16
private theorem eq2_7 : block7 s2_6 = s2_7 := by decide +kernel
private noncomputable def s2_8 : Nat := rowsFast% s2_7 9 16 18
private theorem eq2_8 : block8 s2_7 = s2_8 := by decide +kernel
private noncomputable def s2_9 : Nat := rowsFast% s2_8 9 18 20
private theorem eq2_9 : block9 s2_8 = s2_9 := by decide +kernel
private noncomputable def s2_10 : Nat := rowsFast% s2_9 9 20 22
private theorem eq2_10 : block10 s2_9 = s2_10 := by decide +kernel
private noncomputable def s2_11 : Nat := rowsFast% s2_10 9 22 24
private theorem eq2_11 : block11 s2_10 = s2_11 := by decide +kernel
private noncomputable def s2_12 : Nat := rowsFast% s2_11 9 24 26
private theorem eq2_12 : block12 s2_11 = s2_12 := by decide +kernel
private noncomputable def s2_13 : Nat := rowsFast% s2_12 9 26 27
private theorem eq2_13 : block13 s2_12 = s2_13 := by decide +kernel
private theorem a2 : advance 9 f2 = s2_13 := blocks eq2_0 eq2_1 eq2_2 eq2_3 eq2_4 eq2_5 eq2_6 eq2_7 eq2_8 eq2_9 eq2_10 eq2_11 eq2_12 eq2_13
noncomputable def f3 : Nat := normData% s2_13 9 30 6
private theorem norm2 : normalize 9 30 (value 3-value 2) s2_13 = f3 := by decide +kernel
theorem p3 : profiles 9 30 12 value 3 = f3 := stepProfile 2 p2 a2 norm2
theorem g2 : Good 9 30 12 value 2 := stepGood 2 p2 a2 (by decide +kernel) (by decide +kernel)
private noncomputable def s3_0 : Nat := rowsFast% f3 9 0 2
private theorem eq3_0 : block0 f3 = s3_0 := by decide +kernel
private noncomputable def s3_1 : Nat := rowsFast% s3_0 9 2 4
private theorem eq3_1 : block1 s3_0 = s3_1 := by decide +kernel
private noncomputable def s3_2 : Nat := rowsFast% s3_1 9 4 6
private theorem eq3_2 : block2 s3_1 = s3_2 := by decide +kernel
private noncomputable def s3_3 : Nat := rowsFast% s3_2 9 6 8
private theorem eq3_3 : block3 s3_2 = s3_3 := by decide +kernel
private noncomputable def s3_4 : Nat := rowsFast% s3_3 9 8 10
private theorem eq3_4 : block4 s3_3 = s3_4 := by decide +kernel
private noncomputable def s3_5 : Nat := rowsFast% s3_4 9 10 12
private theorem eq3_5 : block5 s3_4 = s3_5 := by decide +kernel
private noncomputable def s3_6 : Nat := rowsFast% s3_5 9 12 14
private theorem eq3_6 : block6 s3_5 = s3_6 := by decide +kernel
private noncomputable def s3_7 : Nat := rowsFast% s3_6 9 14 16
private theorem eq3_7 : block7 s3_6 = s3_7 := by decide +kernel
private noncomputable def s3_8 : Nat := rowsFast% s3_7 9 16 18
private theorem eq3_8 : block8 s3_7 = s3_8 := by decide +kernel
private noncomputable def s3_9 : Nat := rowsFast% s3_8 9 18 20
private theorem eq3_9 : block9 s3_8 = s3_9 := by decide +kernel
private noncomputable def s3_10 : Nat := rowsFast% s3_9 9 20 22
private theorem eq3_10 : block10 s3_9 = s3_10 := by decide +kernel
private noncomputable def s3_11 : Nat := rowsFast% s3_10 9 22 24
private theorem eq3_11 : block11 s3_10 = s3_11 := by decide +kernel
private noncomputable def s3_12 : Nat := rowsFast% s3_11 9 24 26
private theorem eq3_12 : block12 s3_11 = s3_12 := by decide +kernel
private noncomputable def s3_13 : Nat := rowsFast% s3_12 9 26 27
private theorem eq3_13 : block13 s3_12 = s3_13 := by decide +kernel
private theorem a3 : advance 9 f3 = s3_13 := blocks eq3_0 eq3_1 eq3_2 eq3_3 eq3_4 eq3_5 eq3_6 eq3_7 eq3_8 eq3_9 eq3_10 eq3_11 eq3_12 eq3_13
noncomputable def f4 : Nat := normData% s3_13 9 30 7
private theorem norm3 : normalize 9 30 (value 4-value 3) s3_13 = f4 := by decide +kernel
theorem p4 : profiles 9 30 12 value 4 = f4 := stepProfile 3 p3 a3 norm3
theorem g3 : Good 9 30 12 value 3 := stepGood 3 p3 a3 (by decide +kernel) (by decide +kernel)
end Cylinder9Certificate
