From HoTT Require Import Basics Types Pointed Truncations.
Require PulledTopInvariant OrientedTopClass.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module RawTopDetection.
Definition reflect `{Univalence}{A B:Type}{f:A->B}
 (h:forall u v:Tr 0 A,Trunc_functor 0 f u=Trunc_functor 0 f v -> u=v)
 (a b:A)(p:f a=f b):merely(a=b):=
 (equiv_path_Tr _ _)^-1 (h (tr a)(tr b)(ap tr p)).
Section Geometry.
Context `{Univalence}{I J:Type}(P:I->FlagCells.FlagPresentation)
 (Q:forall i,FlagCells.flag_realization(P i)->Type)(ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (m:J->I)(pos:forall i,FlagCells.flag_triangle(P i)->Bool)(c:OrientedTopClass.OrientedTopClass.charts P Q ori)(X:pType).
Definition detected dv df ff ef cl closed root := reflect
 (PulledTopInvariant.PulledTopInvariant.injective P Q ori m pos c X dv df ff ef cl closed root).
End Geometry.
End RawTopDetection.
