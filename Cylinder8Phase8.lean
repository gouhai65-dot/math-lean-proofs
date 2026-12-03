import Cylinder8Phase4
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder8Masks Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s8_0 : Nat := rowsFast% f8 8 0 4
private theorem eq8_0 : block0 f8 = s8_0 := by decide +kernel
private noncomputable def s8_1 : Nat := rowsFast% s8_0 8 4 8
private theorem eq8_1 : block1 s8_0 = s8_1 := by decide +kernel
private noncomputable def s8_2 : Nat := rowsFast% s8_1 8 8 12
private theorem eq8_2 : block2 s8_1 = s8_2 := by decide +kernel
private noncomputable def s8_3 : Nat := rowsFast% s8_2 8 12 16
private theorem eq8_3 : block3 s8_2 = s8_3 := by decide +kernel
private noncomputable def s8_4 : Nat := rowsFast% s8_3 8 16 20
private theorem eq8_4 : block4 s8_3 = s8_4 := by decide +kernel
private noncomputable def s8_5 : Nat := rowsFast% s8_4 8 20 24
private theorem eq8_5 : block5 s8_4 = s8_5 := by decide +kernel
private theorem a8 : advance 8 f8 = s8_5 := blocks eq8_0 eq8_1 eq8_2 eq8_3 eq8_4 eq8_5
noncomputable def f9 : Nat := normData% s8_5 8 24 5
private theorem norm8 : normalize 8 24 (value 9-value 8) s8_5 = f9 := by decide +kernel
theorem p9 : profiles 8 24 8 value 9 = f9 := stepProfile 8 p8 a8 norm8
theorem g8 : Good 8 24 8 value 8 := stepGood 8 p8 a8 (by decide +kernel) (by decide +kernel)
private noncomputable def s9_0 : Nat := rowsFast% f9 8 0 4
private theorem eq9_0 : block0 f9 = s9_0 := by decide +kernel
private noncomputable def s9_1 : Nat := rowsFast% s9_0 8 4 8
private theorem eq9_1 : block1 s9_0 = s9_1 := by decide +kernel
private noncomputable def s9_2 : Nat := rowsFast% s9_1 8 8 12
private theorem eq9_2 : block2 s9_1 = s9_2 := by decide +kernel
private noncomputable def s9_3 : Nat := rowsFast% s9_2 8 12 16
private theorem eq9_3 : block3 s9_2 = s9_3 := by decide +kernel
private noncomputable def s9_4 : Nat := rowsFast% s9_3 8 16 20
private theorem eq9_4 : block4 s9_3 = s9_4 := by decide +kernel
private noncomputable def s9_5 : Nat := rowsFast% s9_4 8 20 24
private theorem eq9_5 : block5 s9_4 = s9_5 := by decide +kernel
private theorem a9 : advance 8 f9 = s9_5 := blocks eq9_0 eq9_1 eq9_2 eq9_3 eq9_4 eq9_5
noncomputable def f10 : Nat := normData% s9_5 8 24 6
private theorem norm9 : normalize 8 24 (value 10-value 9) s9_5 = f10 := by decide +kernel
theorem p10 : profiles 8 24 8 value 10 = f10 := stepProfile 9 p9 a9 norm9
theorem g9 : Good 8 24 8 value 9 := stepGood 9 p9 a9 (by decide +kernel) (by decide +kernel)
private noncomputable def s10_0 : Nat := rowsFast% f10 8 0 4
private theorem eq10_0 : block0 f10 = s10_0 := by decide +kernel
private noncomputable def s10_1 : Nat := rowsFast% s10_0 8 4 8
private theorem eq10_1 : block1 s10_0 = s10_1 := by decide +kernel
private noncomputable def s10_2 : Nat := rowsFast% s10_1 8 8 12
private theorem eq10_2 : block2 s10_1 = s10_2 := by decide +kernel
private noncomputable def s10_3 : Nat := rowsFast% s10_2 8 12 16
private theorem eq10_3 : block3 s10_2 = s10_3 := by decide +kernel
private noncomputable def s10_4 : Nat := rowsFast% s10_3 8 16 20
private theorem eq10_4 : block4 s10_3 = s10_4 := by decide +kernel
private noncomputable def s10_5 : Nat := rowsFast% s10_4 8 20 24
private theorem eq10_5 : block5 s10_4 = s10_5 := by decide +kernel
private theorem a10 : advance 8 f10 = s10_5 := blocks eq10_0 eq10_1 eq10_2 eq10_3 eq10_4 eq10_5
noncomputable def f11 : Nat := normData% s10_5 8 24 5
private theorem norm10 : normalize 8 24 (value 11-value 10) s10_5 = f11 := by decide +kernel
theorem p11 : profiles 8 24 8 value 11 = f11 := stepProfile 10 p10 a10 norm10
theorem g10 : Good 8 24 8 value 10 := stepGood 10 p10 a10 (by decide +kernel) (by decide +kernel)
private noncomputable def s11_0 : Nat := rowsFast% f11 8 0 4
private theorem eq11_0 : block0 f11 = s11_0 := by decide +kernel
private noncomputable def s11_1 : Nat := rowsFast% s11_0 8 4 8
private theorem eq11_1 : block1 s11_0 = s11_1 := by decide +kernel
private noncomputable def s11_2 : Nat := rowsFast% s11_1 8 8 12
private theorem eq11_2 : block2 s11_1 = s11_2 := by decide +kernel
private noncomputable def s11_3 : Nat := rowsFast% s11_2 8 12 16
private theorem eq11_3 : block3 s11_2 = s11_3 := by decide +kernel
private noncomputable def s11_4 : Nat := rowsFast% s11_3 8 16 20
private theorem eq11_4 : block4 s11_3 = s11_4 := by decide +kernel
private noncomputable def s11_5 : Nat := rowsFast% s11_4 8 20 24
private theorem eq11_5 : block5 s11_4 = s11_5 := by decide +kernel
private theorem a11 : advance 8 f11 = s11_5 := blocks eq11_0 eq11_1 eq11_2 eq11_3 eq11_4 eq11_5
noncomputable def f12 : Nat := normData% s11_5 8 24 6
private theorem norm11 : normalize 8 24 (value 12-value 11) s11_5 = f12 := by decide +kernel
theorem p12 : profiles 8 24 8 value 12 = f12 := stepProfile 11 p11 a11 norm11
theorem g11 : Good 8 24 8 value 11 := stepGood 11 p11 a11 (by decide +kernel) (by decide +kernel)
end Cylinder8Certificate
