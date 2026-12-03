import Cylinder8Phase20
import WiderCylinderWitnesses
import FrontierFastData
open FrontierBits Cylinder8Masks Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def s24_0 : Nat := rowsFast% f24 8 0 4
private theorem eq24_0 : block0 f24 = s24_0 := by decide +kernel
private noncomputable def s24_1 : Nat := rowsFast% s24_0 8 4 8
private theorem eq24_1 : block1 s24_0 = s24_1 := by decide +kernel
private noncomputable def s24_2 : Nat := rowsFast% s24_1 8 8 12
private theorem eq24_2 : block2 s24_1 = s24_2 := by decide +kernel
private noncomputable def s24_3 : Nat := rowsFast% s24_2 8 12 16
private theorem eq24_3 : block3 s24_2 = s24_3 := by decide +kernel
private noncomputable def s24_4 : Nat := rowsFast% s24_3 8 16 20
private theorem eq24_4 : block4 s24_3 = s24_4 := by decide +kernel
private noncomputable def s24_5 : Nat := rowsFast% s24_4 8 20 24
private theorem eq24_5 : block5 s24_4 = s24_5 := by decide +kernel
private theorem a24 : advance 8 f24 = s24_5 := blocks eq24_0 eq24_1 eq24_2 eq24_3 eq24_4 eq24_5
noncomputable def f25 : Nat := normData% s24_5 8 24 5
private theorem norm24 : normalize 8 24 (value 25-value 24) s24_5 = f25 := by decide +kernel
theorem p25 : profiles 8 24 8 value 25 = f25 := stepProfile 24 p24 a24 norm24
theorem g24 : Good 8 24 8 value 24 := stepGood 24 p24 a24 (by decide +kernel) (by decide +kernel)
private noncomputable def s25_0 : Nat := rowsFast% f25 8 0 4
private theorem eq25_0 : block0 f25 = s25_0 := by decide +kernel
private noncomputable def s25_1 : Nat := rowsFast% s25_0 8 4 8
private theorem eq25_1 : block1 s25_0 = s25_1 := by decide +kernel
private noncomputable def s25_2 : Nat := rowsFast% s25_1 8 8 12
private theorem eq25_2 : block2 s25_1 = s25_2 := by decide +kernel
private noncomputable def s25_3 : Nat := rowsFast% s25_2 8 12 16
private theorem eq25_3 : block3 s25_2 = s25_3 := by decide +kernel
private noncomputable def s25_4 : Nat := rowsFast% s25_3 8 16 20
private theorem eq25_4 : block4 s25_3 = s25_4 := by decide +kernel
private noncomputable def s25_5 : Nat := rowsFast% s25_4 8 20 24
private theorem eq25_5 : block5 s25_4 = s25_5 := by decide +kernel
private theorem a25 : advance 8 f25 = s25_5 := blocks eq25_0 eq25_1 eq25_2 eq25_3 eq25_4 eq25_5
noncomputable def f26 : Nat := normData% s25_5 8 24 6
private theorem norm25 : normalize 8 24 (value 26-value 25) s25_5 = f26 := by decide +kernel
theorem p26 : profiles 8 24 8 value 26 = f26 := stepProfile 25 p25 a25 norm25
theorem g25 : Good 8 24 8 value 25 := stepGood 25 p25 a25 (by decide +kernel) (by decide +kernel)
private noncomputable def s26_0 : Nat := rowsFast% f26 8 0 4
private theorem eq26_0 : block0 f26 = s26_0 := by decide +kernel
private noncomputable def s26_1 : Nat := rowsFast% s26_0 8 4 8
private theorem eq26_1 : block1 s26_0 = s26_1 := by decide +kernel
private noncomputable def s26_2 : Nat := rowsFast% s26_1 8 8 12
private theorem eq26_2 : block2 s26_1 = s26_2 := by decide +kernel
private noncomputable def s26_3 : Nat := rowsFast% s26_2 8 12 16
private theorem eq26_3 : block3 s26_2 = s26_3 := by decide +kernel
private noncomputable def s26_4 : Nat := rowsFast% s26_3 8 16 20
private theorem eq26_4 : block4 s26_3 = s26_4 := by decide +kernel
private noncomputable def s26_5 : Nat := rowsFast% s26_4 8 20 24
private theorem eq26_5 : block5 s26_4 = s26_5 := by decide +kernel
private theorem a26 : advance 8 f26 = s26_5 := blocks eq26_0 eq26_1 eq26_2 eq26_3 eq26_4 eq26_5
noncomputable def f27 : Nat := normData% s26_5 8 24 5
private theorem norm26 : normalize 8 24 (value 27-value 26) s26_5 = f27 := by decide +kernel
theorem p27 : profiles 8 24 8 value 27 = f27 := stepProfile 26 p26 a26 norm26
theorem g26 : Good 8 24 8 value 26 := stepGood 26 p26 a26 (by decide +kernel) (by decide +kernel)
private noncomputable def s27_0 : Nat := rowsFast% f27 8 0 4
private theorem eq27_0 : block0 f27 = s27_0 := by decide +kernel
private noncomputable def s27_1 : Nat := rowsFast% s27_0 8 4 8
private theorem eq27_1 : block1 s27_0 = s27_1 := by decide +kernel
private noncomputable def s27_2 : Nat := rowsFast% s27_1 8 8 12
private theorem eq27_2 : block2 s27_1 = s27_2 := by decide +kernel
private noncomputable def s27_3 : Nat := rowsFast% s27_2 8 12 16
private theorem eq27_3 : block3 s27_2 = s27_3 := by decide +kernel
private noncomputable def s27_4 : Nat := rowsFast% s27_3 8 16 20
private theorem eq27_4 : block4 s27_3 = s27_4 := by decide +kernel
private noncomputable def s27_5 : Nat := rowsFast% s27_4 8 20 24
private theorem eq27_5 : block5 s27_4 = s27_5 := by decide +kernel
private theorem a27 : advance 8 f27 = s27_5 := blocks eq27_0 eq27_1 eq27_2 eq27_3 eq27_4 eq27_5
noncomputable def f28 : Nat := normData% s27_5 8 24 5
private theorem norm27 : normalize 8 24 (value 28-value 27) s27_5 = f28 := by decide +kernel
theorem p28 : profiles 8 24 8 value 28 = f28 := stepProfile 27 p27 a27 norm27
theorem g27 : Good 8 24 8 value 27 := stepGood 27 p27 a27 (by decide +kernel) (by decide +kernel)
end Cylinder8Certificate
