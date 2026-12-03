import Cylinder9Phase4
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder9Masks Cylinder9Upper
namespace Cylinder9Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s8_0 : Nat := rowsFast% f8 9 0 2
private theorem eq8_0 : block0 f8 = s8_0 := by decide +kernel
private noncomputable def s8_1 : Nat := rowsFast% s8_0 9 2 4
private theorem eq8_1 : block1 s8_0 = s8_1 := by decide +kernel
private noncomputable def s8_2 : Nat := rowsFast% s8_1 9 4 6
private theorem eq8_2 : block2 s8_1 = s8_2 := by decide +kernel
private noncomputable def s8_3 : Nat := rowsFast% s8_2 9 6 8
private theorem eq8_3 : block3 s8_2 = s8_3 := by decide +kernel
private noncomputable def s8_4 : Nat := rowsFast% s8_3 9 8 10
private theorem eq8_4 : block4 s8_3 = s8_4 := by decide +kernel
private noncomputable def s8_5 : Nat := rowsFast% s8_4 9 10 12
private theorem eq8_5 : block5 s8_4 = s8_5 := by decide +kernel
private noncomputable def s8_6 : Nat := rowsFast% s8_5 9 12 14
private theorem eq8_6 : block6 s8_5 = s8_6 := by decide +kernel
private noncomputable def s8_7 : Nat := rowsFast% s8_6 9 14 16
private theorem eq8_7 : block7 s8_6 = s8_7 := by decide +kernel
private noncomputable def s8_8 : Nat := rowsFast% s8_7 9 16 18
private theorem eq8_8 : block8 s8_7 = s8_8 := by decide +kernel
private noncomputable def s8_9 : Nat := rowsFast% s8_8 9 18 20
private theorem eq8_9 : block9 s8_8 = s8_9 := by decide +kernel
private noncomputable def s8_10 : Nat := rowsFast% s8_9 9 20 22
private theorem eq8_10 : block10 s8_9 = s8_10 := by decide +kernel
private noncomputable def s8_11 : Nat := rowsFast% s8_10 9 22 24
private theorem eq8_11 : block11 s8_10 = s8_11 := by decide +kernel
private noncomputable def s8_12 : Nat := rowsFast% s8_11 9 24 26
private theorem eq8_12 : block12 s8_11 = s8_12 := by decide +kernel
private noncomputable def s8_13 : Nat := rowsFast% s8_12 9 26 27
private theorem eq8_13 : block13 s8_12 = s8_13 := by decide +kernel
private theorem a8 : advance 9 f8 = s8_13 := blocks eq8_0 eq8_1 eq8_2 eq8_3 eq8_4 eq8_5 eq8_6 eq8_7 eq8_8 eq8_9 eq8_10 eq8_11 eq8_12 eq8_13
noncomputable def f9 : Nat := normData% s8_13 9 30 6
private theorem norm8 : normalize 9 30 (value 9-value 8) s8_13 = f9 := by decide +kernel
theorem p9 : profiles 9 30 12 value 9 = f9 := stepProfile 8 p8 a8 norm8
theorem g8 : Good 9 30 12 value 8 := stepGood 8 p8 a8 (by decide +kernel) (by decide +kernel)
private noncomputable def s9_0 : Nat := rowsFast% f9 9 0 2
private theorem eq9_0 : block0 f9 = s9_0 := by decide +kernel
private noncomputable def s9_1 : Nat := rowsFast% s9_0 9 2 4
private theorem eq9_1 : block1 s9_0 = s9_1 := by decide +kernel
private noncomputable def s9_2 : Nat := rowsFast% s9_1 9 4 6
private theorem eq9_2 : block2 s9_1 = s9_2 := by decide +kernel
private noncomputable def s9_3 : Nat := rowsFast% s9_2 9 6 8
private theorem eq9_3 : block3 s9_2 = s9_3 := by decide +kernel
private noncomputable def s9_4 : Nat := rowsFast% s9_3 9 8 10
private theorem eq9_4 : block4 s9_3 = s9_4 := by decide +kernel
private noncomputable def s9_5 : Nat := rowsFast% s9_4 9 10 12
private theorem eq9_5 : block5 s9_4 = s9_5 := by decide +kernel
private noncomputable def s9_6 : Nat := rowsFast% s9_5 9 12 14
private theorem eq9_6 : block6 s9_5 = s9_6 := by decide +kernel
private noncomputable def s9_7 : Nat := rowsFast% s9_6 9 14 16
private theorem eq9_7 : block7 s9_6 = s9_7 := by decide +kernel
private noncomputable def s9_8 : Nat := rowsFast% s9_7 9 16 18
private theorem eq9_8 : block8 s9_7 = s9_8 := by decide +kernel
private noncomputable def s9_9 : Nat := rowsFast% s9_8 9 18 20
private theorem eq9_9 : block9 s9_8 = s9_9 := by decide +kernel
private noncomputable def s9_10 : Nat := rowsFast% s9_9 9 20 22
private theorem eq9_10 : block10 s9_9 = s9_10 := by decide +kernel
private noncomputable def s9_11 : Nat := rowsFast% s9_10 9 22 24
private theorem eq9_11 : block11 s9_10 = s9_11 := by decide +kernel
private noncomputable def s9_12 : Nat := rowsFast% s9_11 9 24 26
private theorem eq9_12 : block12 s9_11 = s9_12 := by decide +kernel
private noncomputable def s9_13 : Nat := rowsFast% s9_12 9 26 27
private theorem eq9_13 : block13 s9_12 = s9_13 := by decide +kernel
private theorem a9 : advance 9 f9 = s9_13 := blocks eq9_0 eq9_1 eq9_2 eq9_3 eq9_4 eq9_5 eq9_6 eq9_7 eq9_8 eq9_9 eq9_10 eq9_11 eq9_12 eq9_13
noncomputable def f10 : Nat := normData% s9_13 9 30 6
private theorem norm9 : normalize 9 30 (value 10-value 9) s9_13 = f10 := by decide +kernel
theorem p10 : profiles 9 30 12 value 10 = f10 := stepProfile 9 p9 a9 norm9
theorem g9 : Good 9 30 12 value 9 := stepGood 9 p9 a9 (by decide +kernel) (by decide +kernel)
private noncomputable def s10_0 : Nat := rowsFast% f10 9 0 2
private theorem eq10_0 : block0 f10 = s10_0 := by decide +kernel
private noncomputable def s10_1 : Nat := rowsFast% s10_0 9 2 4
private theorem eq10_1 : block1 s10_0 = s10_1 := by decide +kernel
private noncomputable def s10_2 : Nat := rowsFast% s10_1 9 4 6
private theorem eq10_2 : block2 s10_1 = s10_2 := by decide +kernel
private noncomputable def s10_3 : Nat := rowsFast% s10_2 9 6 8
private theorem eq10_3 : block3 s10_2 = s10_3 := by decide +kernel
private noncomputable def s10_4 : Nat := rowsFast% s10_3 9 8 10
private theorem eq10_4 : block4 s10_3 = s10_4 := by decide +kernel
private noncomputable def s10_5 : Nat := rowsFast% s10_4 9 10 12
private theorem eq10_5 : block5 s10_4 = s10_5 := by decide +kernel
private noncomputable def s10_6 : Nat := rowsFast% s10_5 9 12 14
private theorem eq10_6 : block6 s10_5 = s10_6 := by decide +kernel
private noncomputable def s10_7 : Nat := rowsFast% s10_6 9 14 16
private theorem eq10_7 : block7 s10_6 = s10_7 := by decide +kernel
private noncomputable def s10_8 : Nat := rowsFast% s10_7 9 16 18
private theorem eq10_8 : block8 s10_7 = s10_8 := by decide +kernel
private noncomputable def s10_9 : Nat := rowsFast% s10_8 9 18 20
private theorem eq10_9 : block9 s10_8 = s10_9 := by decide +kernel
private noncomputable def s10_10 : Nat := rowsFast% s10_9 9 20 22
private theorem eq10_10 : block10 s10_9 = s10_10 := by decide +kernel
private noncomputable def s10_11 : Nat := rowsFast% s10_10 9 22 24
private theorem eq10_11 : block11 s10_10 = s10_11 := by decide +kernel
private noncomputable def s10_12 : Nat := rowsFast% s10_11 9 24 26
private theorem eq10_12 : block12 s10_11 = s10_12 := by decide +kernel
private noncomputable def s10_13 : Nat := rowsFast% s10_12 9 26 27
private theorem eq10_13 : block13 s10_12 = s10_13 := by decide +kernel
private theorem a10 : advance 9 f10 = s10_13 := blocks eq10_0 eq10_1 eq10_2 eq10_3 eq10_4 eq10_5 eq10_6 eq10_7 eq10_8 eq10_9 eq10_10 eq10_11 eq10_12 eq10_13
noncomputable def f11 : Nat := normData% s10_13 9 30 6
private theorem norm10 : normalize 9 30 (value 11-value 10) s10_13 = f11 := by decide +kernel
theorem p11 : profiles 9 30 12 value 11 = f11 := stepProfile 10 p10 a10 norm10
theorem g10 : Good 9 30 12 value 10 := stepGood 10 p10 a10 (by decide +kernel) (by decide +kernel)
private noncomputable def s11_0 : Nat := rowsFast% f11 9 0 2
private theorem eq11_0 : block0 f11 = s11_0 := by decide +kernel
private noncomputable def s11_1 : Nat := rowsFast% s11_0 9 2 4
private theorem eq11_1 : block1 s11_0 = s11_1 := by decide +kernel
private noncomputable def s11_2 : Nat := rowsFast% s11_1 9 4 6
private theorem eq11_2 : block2 s11_1 = s11_2 := by decide +kernel
private noncomputable def s11_3 : Nat := rowsFast% s11_2 9 6 8
private theorem eq11_3 : block3 s11_2 = s11_3 := by decide +kernel
private noncomputable def s11_4 : Nat := rowsFast% s11_3 9 8 10
private theorem eq11_4 : block4 s11_3 = s11_4 := by decide +kernel
private noncomputable def s11_5 : Nat := rowsFast% s11_4 9 10 12
private theorem eq11_5 : block5 s11_4 = s11_5 := by decide +kernel
private noncomputable def s11_6 : Nat := rowsFast% s11_5 9 12 14
private theorem eq11_6 : block6 s11_5 = s11_6 := by decide +kernel
private noncomputable def s11_7 : Nat := rowsFast% s11_6 9 14 16
private theorem eq11_7 : block7 s11_6 = s11_7 := by decide +kernel
private noncomputable def s11_8 : Nat := rowsFast% s11_7 9 16 18
private theorem eq11_8 : block8 s11_7 = s11_8 := by decide +kernel
private noncomputable def s11_9 : Nat := rowsFast% s11_8 9 18 20
private theorem eq11_9 : block9 s11_8 = s11_9 := by decide +kernel
private noncomputable def s11_10 : Nat := rowsFast% s11_9 9 20 22
private theorem eq11_10 : block10 s11_9 = s11_10 := by decide +kernel
private noncomputable def s11_11 : Nat := rowsFast% s11_10 9 22 24
private theorem eq11_11 : block11 s11_10 = s11_11 := by decide +kernel
private noncomputable def s11_12 : Nat := rowsFast% s11_11 9 24 26
private theorem eq11_12 : block12 s11_11 = s11_12 := by decide +kernel
private noncomputable def s11_13 : Nat := rowsFast% s11_12 9 26 27
private theorem eq11_13 : block13 s11_12 = s11_13 := by decide +kernel
private theorem a11 : advance 9 f11 = s11_13 := blocks eq11_0 eq11_1 eq11_2 eq11_3 eq11_4 eq11_5 eq11_6 eq11_7 eq11_8 eq11_9 eq11_10 eq11_11 eq11_12 eq11_13
noncomputable def f12 : Nat := normData% s11_13 9 30 6
private theorem norm11 : normalize 9 30 (value 12-value 11) s11_13 = f12 := by decide +kernel
theorem p12 : profiles 9 30 12 value 12 = f12 := stepProfile 11 p11 a11 norm11
theorem g11 : Good 9 30 12 value 11 := stepGood 11 p11 a11 (by decide +kernel) (by decide +kernel)
end Cylinder9Certificate
