From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import OrbitCohomology.
Require SmallLowerAssembly SmallDiagonalBridge MarkedTopTests.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SmallUpperTests.
Local Notation k:=SmallLowerAssembly.SmallLowerAssembly.coeff.
Definition check {E L W:Type}(l:E->L)(r:E->W)(b:E)(n:nat)(A:AbGroup@{Set}):=
 prod(null_overlap_restrictions l r b(k A n))(loop_restrictions_surject l r(k A n)).
Definition at_three {E L W:Type}{r:E->W}
 (f:forall (l:E->L)(b:E)(A:AbGroup@{Set}),null_overlap_restrictions l r b(k A 3)):=f.
Definition at_four {E L W:Type}{r:E->W}(f:forall (l:E->L)(b:E)(A:AbGroup@{Set}),check l r b 4 A):=f.
Definition at_five {J E L W:Type}{r:E->W}(f:forall (l:E->L)(j:J)(b:E)(A:AbGroup@{Set}),check l r b 5 A):=f.
Section Geometry.
Context `{Univalence}.
Definition null_three:=at_three MarkedUpperRestrictions.MarkedUpperRestrictions.third.
Definition fourth:=at_four SmallDiagonalBridge.SmallDiagonalBridge.fourth.
Definition fifth:=at_five MarkedTopTests.MarkedTopTests.fifth_test.
End Geometry.
End SmallUpperTests.
