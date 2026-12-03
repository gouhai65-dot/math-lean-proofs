import Cylinder8Phase16
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder8Masks Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s20_0 : Nat := rowsFast% f20 8 0 4
private theorem eq20_0 : block0 f20 = s20_0 := by decide +kernel
private noncomputable def s20_1 : Nat := rowsFast% s20_0 8 4 8
private theorem eq20_1 : block1 s20_0 = s20_1 := by decide +kernel
private noncomputable def s20_2 : Nat := rowsFast% s20_1 8 8 12
private theorem eq20_2 : block2 s20_1 = s20_2 := by decide +kernel
private noncomputable def s20_3 : Nat := rowsFast% s20_2 8 12 16
private theorem eq20_3 : block3 s20_2 = s20_3 := by decide +kernel
private noncomputable def s20_4 : Nat := rowsFast% s20_3 8 16 20
private theorem eq20_4 : block4 s20_3 = s20_4 := by decide +kernel
private noncomputable def s20_5 : Nat := rowsFast% s20_4 8 20 24
private theorem eq20_5 : block5 s20_4 = s20_5 := by decide +kernel
private theorem a20 : advance 8 f20 = s20_5 := blocks eq20_0 eq20_1 eq20_2 eq20_3 eq20_4 eq20_5
noncomputable def f21 : Nat := normData% s20_5 8 24 5
private theorem norm20 : normalize 8 24 (value 21-value 20) s20_5 = f21 := by decide +kernel
theorem p21 : profiles 8 24 8 value 21 = f21 := stepProfile 20 p20 a20 norm20
theorem g20 : Good 8 24 8 value 20 := stepGood 20 p20 a20 (by decide +kernel) (by decide +kernel)
private noncomputable def s21_0 : Nat := rowsFast% f21 8 0 4
private theorem eq21_0 : block0 f21 = s21_0 := by decide +kernel
private noncomputable def s21_1 : Nat := rowsFast% s21_0 8 4 8
private theorem eq21_1 : block1 s21_0 = s21_1 := by decide +kernel
private noncomputable def s21_2 : Nat := rowsFast% s21_1 8 8 12
private theorem eq21_2 : block2 s21_1 = s21_2 := by decide +kernel
private noncomputable def s21_3 : Nat := rowsFast% s21_2 8 12 16
private theorem eq21_3 : block3 s21_2 = s21_3 := by decide +kernel
private noncomputable def s21_4 : Nat := rowsFast% s21_3 8 16 20
private theorem eq21_4 : block4 s21_3 = s21_4 := by decide +kernel
private noncomputable def s21_5 : Nat := rowsFast% s21_4 8 20 24
private theorem eq21_5 : block5 s21_4 = s21_5 := by decide +kernel
private theorem a21 : advance 8 f21 = s21_5 := blocks eq21_0 eq21_1 eq21_2 eq21_3 eq21_4 eq21_5
noncomputable def f22 : Nat := normData% s21_5 8 24 5
private theorem norm21 : normalize 8 24 (value 22-value 21) s21_5 = f22 := by decide +kernel
theorem p22 : profiles 8 24 8 value 22 = f22 := stepProfile 21 p21 a21 norm21
theorem g21 : Good 8 24 8 value 21 := stepGood 21 p21 a21 (by decide +kernel) (by decide +kernel)
private noncomputable def s22_0 : Nat := rowsFast% f22 8 0 4
private theorem eq22_0 : block0 f22 = s22_0 := by decide +kernel
private noncomputable def s22_1 : Nat := rowsFast% s22_0 8 4 8
private theorem eq22_1 : block1 s22_0 = s22_1 := by decide +kernel
private noncomputable def s22_2 : Nat := rowsFast% s22_1 8 8 12
private theorem eq22_2 : block2 s22_1 = s22_2 := by decide +kernel
private noncomputable def s22_3 : Nat := rowsFast% s22_2 8 12 16
private theorem eq22_3 : block3 s22_2 = s22_3 := by decide +kernel
private noncomputable def s22_4 : Nat := rowsFast% s22_3 8 16 20
private theorem eq22_4 : block4 s22_3 = s22_4 := by decide +kernel
private noncomputable def s22_5 : Nat := rowsFast% s22_4 8 20 24
private theorem eq22_5 : block5 s22_4 = s22_5 := by decide +kernel
private theorem a22 : advance 8 f22 = s22_5 := blocks eq22_0 eq22_1 eq22_2 eq22_3 eq22_4 eq22_5
noncomputable def f23 : Nat := normData% s22_5 8 24 5
private theorem norm22 : normalize 8 24 (value 23-value 22) s22_5 = f23 := by decide +kernel
theorem p23 : profiles 8 24 8 value 23 = f23 := stepProfile 22 p22 a22 norm22
theorem g22 : Good 8 24 8 value 22 := stepGood 22 p22 a22 (by decide +kernel) (by decide +kernel)
private noncomputable def s23_0 : Nat := rowsFast% f23 8 0 4
private theorem eq23_0 : block0 f23 = s23_0 := by decide +kernel
private noncomputable def s23_1 : Nat := rowsFast% s23_0 8 4 8
private theorem eq23_1 : block1 s23_0 = s23_1 := by decide +kernel
private noncomputable def s23_2 : Nat := rowsFast% s23_1 8 8 12
private theorem eq23_2 : block2 s23_1 = s23_2 := by decide +kernel
private noncomputable def s23_3 : Nat := rowsFast% s23_2 8 12 16
private theorem eq23_3 : block3 s23_2 = s23_3 := by decide +kernel
private noncomputable def s23_4 : Nat := rowsFast% s23_3 8 16 20
private theorem eq23_4 : block4 s23_3 = s23_4 := by decide +kernel
private noncomputable def s23_5 : Nat := rowsFast% s23_4 8 20 24
private theorem eq23_5 : block5 s23_4 = s23_5 := by decide +kernel
private theorem a23 : advance 8 f23 = s23_5 := blocks eq23_0 eq23_1 eq23_2 eq23_3 eq23_4 eq23_5
noncomputable def f24 : Nat := normData% s23_5 8 24 6
private theorem norm23 : normalize 8 24 (value 24-value 23) s23_5 = f24 := by decide +kernel
theorem p24 : profiles 8 24 8 value 24 = f24 := stepProfile 23 p23 a23 norm23
theorem g23 : Good 8 24 8 value 23 := stepGood 23 p23 a23 (by decide +kernel) (by decide +kernel)
end Cylinder8Certificate
