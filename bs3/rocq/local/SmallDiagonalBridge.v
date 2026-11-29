From HoTT Require Import Basics Types Pointed Truncations.
Require FlagSecondRestriction MarkedCarrierUniverses MarkedFourthTest LowerTestAssembly.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SmallDiagonalBridge.
Module W:=OctahedralFrames.OctahedralFrames.
Section Bridge.
Context `{Univalence}.
Definition fourth:=MarkedFourthTest.MarkedFourthTest.fourth (LowerTestAssembly.LowerTestAssembly.into_fourth FlagSecondRestriction.FlagSecondRestriction.extends).
End Bridge.
End SmallDiagonalBridge.
