Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace HomotopyGroup EMSpace.
Require Import ProjectivePlane.
Require SmallClassTransfer SmallPlaneClasses BinaryAxialRestriction DiagonalBGInjection ClassifiedSquare AxialSecondCoordinates.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module SmallOrbitExactness.
Module S:=OctahedralRelations.OctahedralRelations.
Module R:=BinaryAxialRestriction.BinaryAxialRestriction.
Module F:=ClassifiedSquare.ClassifiedSquare.
Module T:=SmallClassTransfer.SmallClassTransfer.
Module C:=ChartClassifier.ChartClassifier.
Section Geometry.
Context `{Univalence}{J U V W:Type}(u:J->U)(v:J->V)(l:Pushout u v->real_projective_plane)(r:Pushout u v->W).
Context (j0 u0 v0 l0 w0:pType@{Set})(ej:j0<~>J)(eu:u0<~>U)(ev:v0<~>V)(el:l0<~>real_projective_plane)(ew:w0<~>W)
 (vs:j0->*v0)(ls:u0->*l0)(ws:u0->*w0)
 (nv:forall x,ev(vs x)=v(ej x))(nl:forall x,el(ls x)=l(pushl(eu x)))(nw:forall x,ew(ws x)=r(pushl(eu x))).
Context (cj:IsConnected(Tr@{Set} 0)j0)(cu:IsConnected(Tr@{Set} 0)u0)(cv:IsConnected(Tr@{Set} 0)v0)
 (cl:IsConnected(Tr@{Set} 0)l0)(cw:IsConnected(Tr@{Set} 0)w0)
 (tj:IsTrunc 1(Trunc@{Set} 2 j0))(tu:IsTrunc 1(Trunc@{Set} 2 u0))(tv:IsTrunc 1(Trunc@{Set} 2 v0))(tw:IsTrunc 1(Trunc@{Set} 2 w0)).
Context (ij:GroupIsomorphism@{Set Set}(Pi1@{Set} j0)BinaryOctahedral.BinaryOctahedral.common)(iu:GroupIsomorphism@{Set Set}(Pi1@{Set} u0)BinaryOctahedral.BinaryOctahedral.q16)
 (iv:GroupIsomorphism@{Set Set}(Pi1@{Set} v0)BinaryOctahedral.BinaryOctahedral.dic3)(il:GroupIsomorphism@{Set Set}(Pi1@{Set} l0)S.sign_group)
 (iw:GroupIsomorphism@{Set Set}(Pi1@{Set} w0)BinaryOctahedral.BinaryOctahedral.group).
Context (sv:forall x,iv(C.pi vs x)=BinaryOctahedral.BinaryOctahedral.common_dic3(ij x))(sl:forall x,il(C.pi ls x)=S.axial_character(iu x))
 (sw:forall x,iw(C.pi ws x)=subgroup_incl BinaryOctahedral.BinaryOctahedral.q16(iu x)).
Context (A:AbGroup@{Set}).
Let Z:pType@{Set}:=K(A,3).
Let hz:=@istrunc_paths _ 2 (istrunc_em (G:=A)(n:=3)) (point Z)(point Z).
Definition diagonal_small:=@F.diagonal H j0 v0 cj cv _ _ ij iv tj tv vs BinaryOctahedral.BinaryOctahedral.common_dic3 sv Z hz
 (DiagonalBGInjection.DiagonalBGInjection.diagonal A).
Definition axial_small:=@F.chart H u0 l0 w0 cu cl cw _ _ _ iu il iw tu tw ls ws S.axial_character (@subgroup_incl BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.q16) sl sw Z hz
 (SmallPlaneClasses.SmallPlaneClasses.generated A l0 el cl _ il) (R.equivalence A).
Definition diagonal_large:=T.injective ej ev v vs nv Z diagonal_small.
Definition axial_large:=T.axis eu el ew (l o pushl) ls nl (r o pushl) ws nw Z axial_small.
Definition exactness:SecondOrbitExactness.SecondOrbitExactness.exact_at u v l r Z:=
 AxialSecondCoordinates.AxialSecondCoordinates.exact_from_axis u v l r A diagonal_large axial_large.
End Geometry.
End SmallOrbitExactness.
