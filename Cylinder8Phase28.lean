import Cylinder8Phase24
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder8Masks Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s28_0 : Nat := rowsFast% f28 8 0 4
private theorem eq28_0 : block0 f28 = s28_0 := by decide +kernel
private noncomputable def s28_1 : Nat := rowsFast% s28_0 8 4 8
private theorem eq28_1 : block1 s28_0 = s28_1 := by decide +kernel
private noncomputable def s28_2 : Nat := rowsFast% s28_1 8 8 12
private theorem eq28_2 : block2 s28_1 = s28_2 := by decide +kernel
private noncomputable def s28_3 : Nat := rowsFast% s28_2 8 12 16
private theorem eq28_3 : block3 s28_2 = s28_3 := by decide +kernel
private noncomputable def s28_4 : Nat := rowsFast% s28_3 8 16 20
private theorem eq28_4 : block4 s28_3 = s28_4 := by decide +kernel
private noncomputable def s28_5 : Nat := rowsFast% s28_4 8 20 24
private theorem eq28_5 : block5 s28_4 = s28_5 := by decide +kernel
private theorem a28 : advance 8 f28 = s28_5 := blocks eq28_0 eq28_1 eq28_2 eq28_3 eq28_4 eq28_5
noncomputable def f29 : Nat := normData% s28_5 8 24 6
private theorem norm28 : normalize 8 24 (value 29-value 28) s28_5 = f29 := by decide +kernel
theorem p29 : profiles 8 24 8 value 29 = f29 := stepProfile 28 p28 a28 norm28
theorem g28 : Good 8 24 8 value 28 := stepGood 28 p28 a28 (by decide +kernel) (by decide +kernel)
end Cylinder8Certificate
