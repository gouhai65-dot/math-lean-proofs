import Cylinder8Phase0
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder8Masks Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s4_0 : Nat := rowsFast% f4 8 0 4
private theorem eq4_0 : block0 f4 = s4_0 := by decide +kernel
private noncomputable def s4_1 : Nat := rowsFast% s4_0 8 4 8
private theorem eq4_1 : block1 s4_0 = s4_1 := by decide +kernel
private noncomputable def s4_2 : Nat := rowsFast% s4_1 8 8 12
private theorem eq4_2 : block2 s4_1 = s4_2 := by decide +kernel
private noncomputable def s4_3 : Nat := rowsFast% s4_2 8 12 16
private theorem eq4_3 : block3 s4_2 = s4_3 := by decide +kernel
private noncomputable def s4_4 : Nat := rowsFast% s4_3 8 16 20
private theorem eq4_4 : block4 s4_3 = s4_4 := by decide +kernel
private noncomputable def s4_5 : Nat := rowsFast% s4_4 8 20 24
private theorem eq4_5 : block5 s4_4 = s4_5 := by decide +kernel
private theorem a4 : advance 8 f4 = s4_5 := blocks eq4_0 eq4_1 eq4_2 eq4_3 eq4_4 eq4_5
noncomputable def f5 : Nat := normData% s4_5 8 24 5
private theorem norm4 : normalize 8 24 (value 5-value 4) s4_5 = f5 := by decide +kernel
theorem p5 : profiles 8 24 8 value 5 = f5 := stepProfile 4 p4 a4 norm4
theorem g4 : Good 8 24 8 value 4 := stepGood 4 p4 a4 (by decide +kernel) (by decide +kernel)
private noncomputable def s5_0 : Nat := rowsFast% f5 8 0 4
private theorem eq5_0 : block0 f5 = s5_0 := by decide +kernel
private noncomputable def s5_1 : Nat := rowsFast% s5_0 8 4 8
private theorem eq5_1 : block1 s5_0 = s5_1 := by decide +kernel
private noncomputable def s5_2 : Nat := rowsFast% s5_1 8 8 12
private theorem eq5_2 : block2 s5_1 = s5_2 := by decide +kernel
private noncomputable def s5_3 : Nat := rowsFast% s5_2 8 12 16
private theorem eq5_3 : block3 s5_2 = s5_3 := by decide +kernel
private noncomputable def s5_4 : Nat := rowsFast% s5_3 8 16 20
private theorem eq5_4 : block4 s5_3 = s5_4 := by decide +kernel
private noncomputable def s5_5 : Nat := rowsFast% s5_4 8 20 24
private theorem eq5_5 : block5 s5_4 = s5_5 := by decide +kernel
private theorem a5 : advance 8 f5 = s5_5 := blocks eq5_0 eq5_1 eq5_2 eq5_3 eq5_4 eq5_5
noncomputable def f6 : Nat := normData% s5_5 8 24 6
private theorem norm5 : normalize 8 24 (value 6-value 5) s5_5 = f6 := by decide +kernel
theorem p6 : profiles 8 24 8 value 6 = f6 := stepProfile 5 p5 a5 norm5
theorem g5 : Good 8 24 8 value 5 := stepGood 5 p5 a5 (by decide +kernel) (by decide +kernel)
private noncomputable def s6_0 : Nat := rowsFast% f6 8 0 4
private theorem eq6_0 : block0 f6 = s6_0 := by decide +kernel
private noncomputable def s6_1 : Nat := rowsFast% s6_0 8 4 8
private theorem eq6_1 : block1 s6_0 = s6_1 := by decide +kernel
private noncomputable def s6_2 : Nat := rowsFast% s6_1 8 8 12
private theorem eq6_2 : block2 s6_1 = s6_2 := by decide +kernel
private noncomputable def s6_3 : Nat := rowsFast% s6_2 8 12 16
private theorem eq6_3 : block3 s6_2 = s6_3 := by decide +kernel
private noncomputable def s6_4 : Nat := rowsFast% s6_3 8 16 20
private theorem eq6_4 : block4 s6_3 = s6_4 := by decide +kernel
private noncomputable def s6_5 : Nat := rowsFast% s6_4 8 20 24
private theorem eq6_5 : block5 s6_4 = s6_5 := by decide +kernel
private theorem a6 : advance 8 f6 = s6_5 := blocks eq6_0 eq6_1 eq6_2 eq6_3 eq6_4 eq6_5
noncomputable def f7 : Nat := normData% s6_5 8 24 5
private theorem norm6 : normalize 8 24 (value 7-value 6) s6_5 = f7 := by decide +kernel
theorem p7 : profiles 8 24 8 value 7 = f7 := stepProfile 6 p6 a6 norm6
theorem g6 : Good 8 24 8 value 6 := stepGood 6 p6 a6 (by decide +kernel) (by decide +kernel)
private noncomputable def s7_0 : Nat := rowsFast% f7 8 0 4
private theorem eq7_0 : block0 f7 = s7_0 := by decide +kernel
private noncomputable def s7_1 : Nat := rowsFast% s7_0 8 4 8
private theorem eq7_1 : block1 s7_0 = s7_1 := by decide +kernel
private noncomputable def s7_2 : Nat := rowsFast% s7_1 8 8 12
private theorem eq7_2 : block2 s7_1 = s7_2 := by decide +kernel
private noncomputable def s7_3 : Nat := rowsFast% s7_2 8 12 16
private theorem eq7_3 : block3 s7_2 = s7_3 := by decide +kernel
private noncomputable def s7_4 : Nat := rowsFast% s7_3 8 16 20
private theorem eq7_4 : block4 s7_3 = s7_4 := by decide +kernel
private noncomputable def s7_5 : Nat := rowsFast% s7_4 8 20 24
private theorem eq7_5 : block5 s7_4 = s7_5 := by decide +kernel
private theorem a7 : advance 8 f7 = s7_5 := blocks eq7_0 eq7_1 eq7_2 eq7_3 eq7_4 eq7_5
noncomputable def f8 : Nat := normData% s7_5 8 24 6
private theorem norm7 : normalize 8 24 (value 8-value 7) s7_5 = f8 := by decide +kernel
theorem p8 : profiles 8 24 8 value 8 = f8 := stepProfile 7 p7 a7 norm7
theorem g7 : Good 8 24 8 value 7 := stepGood 7 p7 a7 (by decide +kernel) (by decide +kernel)
end Cylinder8Certificate
