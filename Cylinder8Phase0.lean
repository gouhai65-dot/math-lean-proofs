import Cylinder8Masks
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder8Masks Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable def f0 : Nat := seedData% 8 24 8
theorem p0 : profiles 8 24 8 value 0 = f0 := by decide +kernel
private noncomputable def s0_0 : Nat := rowsFast% f0 8 0 4
private theorem eq0_0 : block0 f0 = s0_0 := by decide +kernel
private noncomputable def s0_1 : Nat := rowsFast% s0_0 8 4 8
private theorem eq0_1 : block1 s0_0 = s0_1 := by decide +kernel
private noncomputable def s0_2 : Nat := rowsFast% s0_1 8 8 12
private theorem eq0_2 : block2 s0_1 = s0_2 := by decide +kernel
private noncomputable def s0_3 : Nat := rowsFast% s0_2 8 12 16
private theorem eq0_3 : block3 s0_2 = s0_3 := by decide +kernel
private noncomputable def s0_4 : Nat := rowsFast% s0_3 8 16 20
private theorem eq0_4 : block4 s0_3 = s0_4 := by decide +kernel
private noncomputable def s0_5 : Nat := rowsFast% s0_4 8 20 24
private theorem eq0_5 : block5 s0_4 = s0_5 := by decide +kernel
private theorem a0 : advance 8 f0 = s0_5 := blocks eq0_0 eq0_1 eq0_2 eq0_3 eq0_4 eq0_5
noncomputable def f1 : Nat := normData% s0_5 8 24 8
private theorem norm0 : normalize 8 24 (value 1-value 0) s0_5 = f1 := by decide +kernel
theorem p1 : profiles 8 24 8 value 1 = f1 := stepProfile 0 p0 a0 norm0
theorem g0 : Good 8 24 8 value 0 := stepGood 0 p0 a0 (by decide +kernel) (by decide +kernel)
private noncomputable def s1_0 : Nat := rowsFast% f1 8 0 4
private theorem eq1_0 : block0 f1 = s1_0 := by decide +kernel
private noncomputable def s1_1 : Nat := rowsFast% s1_0 8 4 8
private theorem eq1_1 : block1 s1_0 = s1_1 := by decide +kernel
private noncomputable def s1_2 : Nat := rowsFast% s1_1 8 8 12
private theorem eq1_2 : block2 s1_1 = s1_2 := by decide +kernel
private noncomputable def s1_3 : Nat := rowsFast% s1_2 8 12 16
private theorem eq1_3 : block3 s1_2 = s1_3 := by decide +kernel
private noncomputable def s1_4 : Nat := rowsFast% s1_3 8 16 20
private theorem eq1_4 : block4 s1_3 = s1_4 := by decide +kernel
private noncomputable def s1_5 : Nat := rowsFast% s1_4 8 20 24
private theorem eq1_5 : block5 s1_4 = s1_5 := by decide +kernel
private theorem a1 : advance 8 f1 = s1_5 := blocks eq1_0 eq1_1 eq1_2 eq1_3 eq1_4 eq1_5
noncomputable def f2 : Nat := normData% s1_5 8 24 4
private theorem norm1 : normalize 8 24 (value 2-value 1) s1_5 = f2 := by decide +kernel
theorem p2 : profiles 8 24 8 value 2 = f2 := stepProfile 1 p1 a1 norm1
theorem g1 : Good 8 24 8 value 1 := stepGood 1 p1 a1 (by decide +kernel) (by decide +kernel)
private noncomputable def s2_0 : Nat := rowsFast% f2 8 0 4
private theorem eq2_0 : block0 f2 = s2_0 := by decide +kernel
private noncomputable def s2_1 : Nat := rowsFast% s2_0 8 4 8
private theorem eq2_1 : block1 s2_0 = s2_1 := by decide +kernel
private noncomputable def s2_2 : Nat := rowsFast% s2_1 8 8 12
private theorem eq2_2 : block2 s2_1 = s2_2 := by decide +kernel
private noncomputable def s2_3 : Nat := rowsFast% s2_2 8 12 16
private theorem eq2_3 : block3 s2_2 = s2_3 := by decide +kernel
private noncomputable def s2_4 : Nat := rowsFast% s2_3 8 16 20
private theorem eq2_4 : block4 s2_3 = s2_4 := by decide +kernel
private noncomputable def s2_5 : Nat := rowsFast% s2_4 8 20 24
private theorem eq2_5 : block5 s2_4 = s2_5 := by decide +kernel
private theorem a2 : advance 8 f2 = s2_5 := blocks eq2_0 eq2_1 eq2_2 eq2_3 eq2_4 eq2_5
noncomputable def f3 : Nat := normData% s2_5 8 24 6
private theorem norm2 : normalize 8 24 (value 3-value 2) s2_5 = f3 := by decide +kernel
theorem p3 : profiles 8 24 8 value 3 = f3 := stepProfile 2 p2 a2 norm2
theorem g2 : Good 8 24 8 value 2 := stepGood 2 p2 a2 (by decide +kernel) (by decide +kernel)
private noncomputable def s3_0 : Nat := rowsFast% f3 8 0 4
private theorem eq3_0 : block0 f3 = s3_0 := by decide +kernel
private noncomputable def s3_1 : Nat := rowsFast% s3_0 8 4 8
private theorem eq3_1 : block1 s3_0 = s3_1 := by decide +kernel
private noncomputable def s3_2 : Nat := rowsFast% s3_1 8 8 12
private theorem eq3_2 : block2 s3_1 = s3_2 := by decide +kernel
private noncomputable def s3_3 : Nat := rowsFast% s3_2 8 12 16
private theorem eq3_3 : block3 s3_2 = s3_3 := by decide +kernel
private noncomputable def s3_4 : Nat := rowsFast% s3_3 8 16 20
private theorem eq3_4 : block4 s3_3 = s3_4 := by decide +kernel
private noncomputable def s3_5 : Nat := rowsFast% s3_4 8 20 24
private theorem eq3_5 : block5 s3_4 = s3_5 := by decide +kernel
private theorem a3 : advance 8 f3 = s3_5 := blocks eq3_0 eq3_1 eq3_2 eq3_3 eq3_4 eq3_5
noncomputable def f4 : Nat := normData% s3_5 8 24 6
private theorem norm3 : normalize 8 24 (value 4-value 3) s3_5 = f4 := by decide +kernel
theorem p4 : profiles 8 24 8 value 4 = f4 := stepProfile 3 p3 a3 norm3
theorem g3 : Good 8 24 8 value 3 := stepGood 3 p3 a3 (by decide +kernel) (by decide +kernel)
end Cylinder8Certificate
