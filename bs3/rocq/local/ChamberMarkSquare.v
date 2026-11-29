From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import FlagCells FlagDimension OrbitDimension.
Require MarkedCellClasses DescendingTopClass PrimitiveRestrictions ReindexedRepresentatives.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module ChamberMarkSquare.
Section Square.
Context `{Univalence}{I:Type}(S:I->FlagPresentation)(Q:forall i,flag_realization(S i)->Type).
Local Notation T:=(FlagTopCochains.FlagTopCochains.total S Q).
Local Notation reg:=(MarkedCellClasses.MarkedCellClasses.regions S).
Local Notation edg:=(MarkedCellClasses.MarkedCellClasses.edges S).
Record mark (M:I->Type):Type:={
 root:reg M;
 finite_regions:Finite(reg M);
 finite_edges:Finite(edg M);
 connected_base:IsConnected(Tr 0)(sig M);
 dim_v:dimension_at_most 1(corner_frames (fun j:sig M=>S j.1)(fun j:sig M=>Q j.1));
 dim_e:dimension_at_most 1(edge_frames (fun j:sig M=>S j.1)(fun j:sig M=>Q j.1));
 dim_f:dimension_at_most 1(face_frames (fun j:sig M=>S j.1)(fun j:sig M=>Q j.1))
}.
Arguments root {M} _.
Arguments finite_regions {M} _.
Arguments finite_edges {M} _.
Arguments connected_base {M} _.
Arguments dim_v {M} _.
Arguments dim_e {M} _.
Arguments dim_f {M} _.
Context (pos:forall i,flag_triangle(S i)->Bool)(ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (c:OrientedTopClass.OrientedTopClass.charts S Q ori).
Local Definition gen X {M} (m:mark M) loc cx cl:=
 MarkedCellClasses.MarkedCellClasses.generates S Q pos ori c X M (finite_regions m)(finite_edges m)(root m)
 (connected_base m) loc (dim_v m)(dim_e m)(dim_f m) cx cl.
Local Definition inj X {M} (m:mark M) cl closed:=
 MarkedCellClasses.MarkedCellClasses.detects S Q pos ori c X M (finite_regions m)(finite_edges m)(root m)
 (dim_v m)(dim_f m) cl closed.
Local Definition zero X {M} (m:mark M):=MarkedCellClasses.MarkedCellClasses.empty S Q pos ori c X M (finite_regions m)(root m).
Local Definition degree X {M N} (drop:forall i,N i->M i)(m:mark M)(n:mark N) k loc en:=
 MarkedCellClasses.MarkedCellClasses.degree S Q pos ori c X M N drop (finite_regions m)(finite_regions n)(finite_edges n)
 (connected_base n) loc (root n)(root m) k en.
Context (A D U:I->Type)(unit_point:forall i,U i).
Let J i:=(A i*D i)%type.
Context (a:mark A)(d:mark D)(j:mark J)(u:mark U).
Let fromT (t:T):MarkedCellClasses.MarkedCellClasses.domain S Q U := (t;unit_point t.1).
Definition descend (Z:pType) cx cl locA locD locJ closed num4 num3 numA numD:=
 @DescendingTopClass.DescendingTopClass.extend _ _ _ _ _
 (MarkedCellClasses.MarkedCellClasses.projection S Q A J (fun _=>fst))
 (MarkedCellClasses.MarkedCellClasses.projection S Q D J (fun _=>snd))
 (@pr1 T (fun t=>A t.1)) (@pr1 T (fun t=>D t.1)) (fun _=>1) Z
 _ _ _ (fun w=>MarkedCellClasses.MarkedCellClasses.value S Q pos ori c (loops Z) U (finite_regions u)(root u) w o fromT)
 (gen (loops Z) a locA cx cl)(gen (loops Z) d locD cx cl)(inj (loops Z) j cl closed)
 (degree (loops Z) (fun _=>fst) a j 4 locJ num4)(degree (loops Z) (fun _=>snd) d j 3 locJ num3)
 (@degree (loops Z) U A (fun i _=>unit_point i) u a 3 locA numA)(@degree (loops Z) U D (fun i _=>unit_point i) u d 4 locD numD).
Definition joint (X:pType) cx cl locU locA locD closedA closedD numA numD:=
 @PrimitiveRestrictions.PrimitiveRestrictions.joint _ _ _ _
 (@pr1 T (fun t=>A t.1)) (@pr1 T (fun t=>D t.1)) X _ _ _
 (ReindexedRepresentatives.reindexed_representatives fromT pr1 (fun _=>1) _ (gen X u locU cx cl))
 (inj X a cl closedA)(inj X d cl closedD)
 (ap (fun f=>f o fromT)(zero X u))(zero X a)(zero X d)
 (@degree X U A (fun i _=>unit_point i) u a 3 locA numA)(@degree X U D (fun i _=>unit_point i) u d 4 locD numD).
End Square.
End ChamberMarkSquare.
