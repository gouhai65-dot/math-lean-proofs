import Cylinder8Phase8
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder8Masks Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s12_0 : Nat := rowsFast% f12 8 0 4
private theorem eq12_0 : block0 f12 = s12_0 := by decide +kernel
private noncomputable def s12_1 : Nat := rowsFast% s12_0 8 4 8
private theorem eq12_1 : block1 s12_0 = s12_1 := by decide +kernel
private noncomputable def s12_2 : Nat := rowsFast% s12_1 8 8 12
private theorem eq12_2 : block2 s12_1 = s12_2 := by decide +kernel
private noncomputable def s12_3 : Nat := rowsFast% s12_2 8 12 16
private theorem eq12_3 : block3 s12_2 = s12_3 := by decide +kernel
private noncomputable def s12_4 : Nat := rowsFast% s12_3 8 16 20
private theorem eq12_4 : block4 s12_3 = s12_4 := by decide +kernel
private noncomputable def s12_5 : Nat := rowsFast% s12_4 8 20 24
private theorem eq12_5 : block5 s12_4 = s12_5 := by decide +kernel
private theorem a12 : advance 8 f12 = s12_5 := blocks eq12_0 eq12_1 eq12_2 eq12_3 eq12_4 eq12_5
noncomputable def f13 : Nat := normData% s12_5 8 24 5
private theorem norm12 : normalize 8 24 (value 13-value 12) s12_5 = f13 := by decide +kernel
theorem p13 : profiles 8 24 8 value 13 = f13 := stepProfile 12 p12 a12 norm12
theorem g12 : Good 8 24 8 value 12 := stepGood 12 p12 a12 (by decide +kernel) (by decide +kernel)
private noncomputable def s13_0 : Nat := rowsFast% f13 8 0 4
private theorem eq13_0 : block0 f13 = s13_0 := by decide +kernel
private noncomputable def s13_1 : Nat := rowsFast% s13_0 8 4 8
private theorem eq13_1 : block1 s13_0 = s13_1 := by decide +kernel
private noncomputable def s13_2 : Nat := rowsFast% s13_1 8 8 12
private theorem eq13_2 : block2 s13_1 = s13_2 := by decide +kernel
private noncomputable def s13_3 : Nat := rowsFast% s13_2 8 12 16
private theorem eq13_3 : block3 s13_2 = s13_3 := by decide +kernel
private noncomputable def s13_4 : Nat := rowsFast% s13_3 8 16 20
private theorem eq13_4 : block4 s13_3 = s13_4 := by decide +kernel
private noncomputable def s13_5 : Nat := rowsFast% s13_4 8 20 24
private theorem eq13_5 : block5 s13_4 = s13_5 := by decide +kernel
private theorem a13 : advance 8 f13 = s13_5 := blocks eq13_0 eq13_1 eq13_2 eq13_3 eq13_4 eq13_5
noncomputable def f14 : Nat := normData% s13_5 8 24 6
private theorem norm13 : normalize 8 24 (value 14-value 13) s13_5 = f14 := by decide +kernel
theorem p14 : profiles 8 24 8 value 14 = f14 := stepProfile 13 p13 a13 norm13
theorem g13 : Good 8 24 8 value 13 := stepGood 13 p13 a13 (by decide +kernel) (by decide +kernel)
private noncomputable def s14_0 : Nat := rowsFast% f14 8 0 4
private theorem eq14_0 : block0 f14 = s14_0 := by decide +kernel
private noncomputable def s14_1 : Nat := rowsFast% s14_0 8 4 8
private theorem eq14_1 : block1 s14_0 = s14_1 := by decide +kernel
private noncomputable def s14_2 : Nat := rowsFast% s14_1 8 8 12
private theorem eq14_2 : block2 s14_1 = s14_2 := by decide +kernel
private noncomputable def s14_3 : Nat := rowsFast% s14_2 8 12 16
private theorem eq14_3 : block3 s14_2 = s14_3 := by decide +kernel
private noncomputable def s14_4 : Nat := rowsFast% s14_3 8 16 20
private theorem eq14_4 : block4 s14_3 = s14_4 := by decide +kernel
private noncomputable def s14_5 : Nat := rowsFast% s14_4 8 20 24
private theorem eq14_5 : block5 s14_4 = s14_5 := by decide +kernel
private theorem a14 : advance 8 f14 = s14_5 := blocks eq14_0 eq14_1 eq14_2 eq14_3 eq14_4 eq14_5
noncomputable def f15 : Nat := normData% s14_5 8 24 5
private theorem norm14 : normalize 8 24 (value 15-value 14) s14_5 = f15 := by decide +kernel
theorem p15 : profiles 8 24 8 value 15 = f15 := stepProfile 14 p14 a14 norm14
theorem g14 : Good 8 24 8 value 14 := stepGood 14 p14 a14 (by decide +kernel) (by decide +kernel)
private noncomputable def s15_0 : Nat := rowsFast% f15 8 0 4
private theorem eq15_0 : block0 f15 = s15_0 := by decide +kernel
private noncomputable def s15_1 : Nat := rowsFast% s15_0 8 4 8
private theorem eq15_1 : block1 s15_0 = s15_1 := by decide +kernel
private noncomputable def s15_2 : Nat := rowsFast% s15_1 8 8 12
private theorem eq15_2 : block2 s15_1 = s15_2 := by decide +kernel
private noncomputable def s15_3 : Nat := rowsFast% s15_2 8 12 16
private theorem eq15_3 : block3 s15_2 = s15_3 := by decide +kernel
private noncomputable def s15_4 : Nat := rowsFast% s15_3 8 16 20
private theorem eq15_4 : block4 s15_3 = s15_4 := by decide +kernel
private noncomputable def s15_5 : Nat := rowsFast% s15_4 8 20 24
private theorem eq15_5 : block5 s15_4 = s15_5 := by decide +kernel
private theorem a15 : advance 8 f15 = s15_5 := blocks eq15_0 eq15_1 eq15_2 eq15_3 eq15_4 eq15_5
noncomputable def f16 : Nat := normData% s15_5 8 24 6
private theorem norm15 : normalize 8 24 (value 16-value 15) s15_5 = f16 := by decide +kernel
theorem p16 : profiles 8 24 8 value 16 = f16 := stepProfile 15 p15 a15 norm15
theorem g15 : Good 8 24 8 value 15 := stepGood 15 p15 a15 (by decide +kernel) (by decide +kernel)
end Cylinder8Certificate
