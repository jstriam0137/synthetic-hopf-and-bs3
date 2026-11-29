From HoTT Require Import Basics Types Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
Require Import ClassExtensionData.
Local Open Scope path_scope.
Module ClassExtensionFacts.
Module D:=ClassExtensionData.ClassExtensionData.
Section Facts.
Context `{Univalence}(G:Group)(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace G->Z).
Let data:=D.bundle G Z hz f.
Definition onto (c:IsConnected (Tr 1) Z):forall g,merely(hfiber (proj data) g):=
 D.E.surjects G Z hz f c.
Definition injective (a b:coeff data):vert data a=vert data b -> a=b:=
 D.E.vertical_injective G Z hz f a b.
End Facts.
End ClassExtensionFacts.
