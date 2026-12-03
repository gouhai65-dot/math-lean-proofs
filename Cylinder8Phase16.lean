import Cylinder8Phase12
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder8Masks Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s16_0 : Nat := rowsFast% f16 8 0 4
private theorem eq16_0 : block0 f16 = s16_0 := by decide +kernel
private noncomputable def s16_1 : Nat := rowsFast% s16_0 8 4 8
private theorem eq16_1 : block1 s16_0 = s16_1 := by decide +kernel
private noncomputable def s16_2 : Nat := rowsFast% s16_1 8 8 12
private theorem eq16_2 : block2 s16_1 = s16_2 := by decide +kernel
private noncomputable def s16_3 : Nat := rowsFast% s16_2 8 12 16
private theorem eq16_3 : block3 s16_2 = s16_3 := by decide +kernel
private noncomputable def s16_4 : Nat := rowsFast% s16_3 8 16 20
private theorem eq16_4 : block4 s16_3 = s16_4 := by decide +kernel
private noncomputable def s16_5 : Nat := rowsFast% s16_4 8 20 24
private theorem eq16_5 : block5 s16_4 = s16_5 := by decide +kernel
private theorem a16 : advance 8 f16 = s16_5 := blocks eq16_0 eq16_1 eq16_2 eq16_3 eq16_4 eq16_5
noncomputable def f17 : Nat := normData% s16_5 8 24 5
private theorem norm16 : normalize 8 24 (value 17-value 16) s16_5 = f17 := by decide +kernel
theorem p17 : profiles 8 24 8 value 17 = f17 := stepProfile 16 p16 a16 norm16
theorem g16 : Good 8 24 8 value 16 := stepGood 16 p16 a16 (by decide +kernel) (by decide +kernel)
private noncomputable def s17_0 : Nat := rowsFast% f17 8 0 4
private theorem eq17_0 : block0 f17 = s17_0 := by decide +kernel
private noncomputable def s17_1 : Nat := rowsFast% s17_0 8 4 8
private theorem eq17_1 : block1 s17_0 = s17_1 := by decide +kernel
private noncomputable def s17_2 : Nat := rowsFast% s17_1 8 8 12
private theorem eq17_2 : block2 s17_1 = s17_2 := by decide +kernel
private noncomputable def s17_3 : Nat := rowsFast% s17_2 8 12 16
private theorem eq17_3 : block3 s17_2 = s17_3 := by decide +kernel
private noncomputable def s17_4 : Nat := rowsFast% s17_3 8 16 20
private theorem eq17_4 : block4 s17_3 = s17_4 := by decide +kernel
private noncomputable def s17_5 : Nat := rowsFast% s17_4 8 20 24
private theorem eq17_5 : block5 s17_4 = s17_5 := by decide +kernel
private theorem a17 : advance 8 f17 = s17_5 := blocks eq17_0 eq17_1 eq17_2 eq17_3 eq17_4 eq17_5
noncomputable def f18 : Nat := normData% s17_5 8 24 5
private theorem norm17 : normalize 8 24 (value 18-value 17) s17_5 = f18 := by decide +kernel
theorem p18 : profiles 8 24 8 value 18 = f18 := stepProfile 17 p17 a17 norm17
theorem g17 : Good 8 24 8 value 17 := stepGood 17 p17 a17 (by decide +kernel) (by decide +kernel)
private noncomputable def s18_0 : Nat := rowsFast% f18 8 0 4
private theorem eq18_0 : block0 f18 = s18_0 := by decide +kernel
private noncomputable def s18_1 : Nat := rowsFast% s18_0 8 4 8
private theorem eq18_1 : block1 s18_0 = s18_1 := by decide +kernel
private noncomputable def s18_2 : Nat := rowsFast% s18_1 8 8 12
private theorem eq18_2 : block2 s18_1 = s18_2 := by decide +kernel
private noncomputable def s18_3 : Nat := rowsFast% s18_2 8 12 16
private theorem eq18_3 : block3 s18_2 = s18_3 := by decide +kernel
private noncomputable def s18_4 : Nat := rowsFast% s18_3 8 16 20
private theorem eq18_4 : block4 s18_3 = s18_4 := by decide +kernel
private noncomputable def s18_5 : Nat := rowsFast% s18_4 8 20 24
private theorem eq18_5 : block5 s18_4 = s18_5 := by decide +kernel
private theorem a18 : advance 8 f18 = s18_5 := blocks eq18_0 eq18_1 eq18_2 eq18_3 eq18_4 eq18_5
noncomputable def f19 : Nat := normData% s18_5 8 24 6
private theorem norm18 : normalize 8 24 (value 19-value 18) s18_5 = f19 := by decide +kernel
theorem p19 : profiles 8 24 8 value 19 = f19 := stepProfile 18 p18 a18 norm18
theorem g18 : Good 8 24 8 value 18 := stepGood 18 p18 a18 (by decide +kernel) (by decide +kernel)
private noncomputable def s19_0 : Nat := rowsFast% f19 8 0 4
private theorem eq19_0 : block0 f19 = s19_0 := by decide +kernel
private noncomputable def s19_1 : Nat := rowsFast% s19_0 8 4 8
private theorem eq19_1 : block1 s19_0 = s19_1 := by decide +kernel
private noncomputable def s19_2 : Nat := rowsFast% s19_1 8 8 12
private theorem eq19_2 : block2 s19_1 = s19_2 := by decide +kernel
private noncomputable def s19_3 : Nat := rowsFast% s19_2 8 12 16
private theorem eq19_3 : block3 s19_2 = s19_3 := by decide +kernel
private noncomputable def s19_4 : Nat := rowsFast% s19_3 8 16 20
private theorem eq19_4 : block4 s19_3 = s19_4 := by decide +kernel
private noncomputable def s19_5 : Nat := rowsFast% s19_4 8 20 24
private theorem eq19_5 : block5 s19_4 = s19_5 := by decide +kernel
private theorem a19 : advance 8 f19 = s19_5 := blocks eq19_0 eq19_1 eq19_2 eq19_3 eq19_4 eq19_5
noncomputable def f20 : Nat := normData% s19_5 8 24 6
private theorem norm19 : normalize 8 24 (value 20-value 19) s19_5 = f20 := by decide +kernel
theorem p20 : profiles 8 24 8 value 20 = f20 := stepProfile 19 p19 a19 norm19
theorem g19 : Good 8 24 8 value 19 := stepGood 19 p19 a19 (by decide +kernel) (by decide +kernel)
end Cylinder8Certificate
