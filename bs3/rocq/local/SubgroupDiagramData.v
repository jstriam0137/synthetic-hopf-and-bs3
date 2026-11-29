From HoTT Require Import Basics Types HSet Pointed Truncations Colimits.Pushout.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import WindingPushout.
Require MarkedDiagramSquares GeometricSignSquare BinaryOctahedral.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module SubgroupDiagramData.
Module C:=GeometricSignSquare.GeometricSignSquare.
Module S:=MarkedDiagramSquares.MarkedDiagramSquares.
Local Notation pm:=WindingPushout.group_action_on_paths.
Section Data.
Context `{Funext}(X:Type)(A D:X->Type)(w:X)(i:A w)(d:D w).
Let J:={x:X & (A x*D x)%type}.
Let U:=sig A.
Let V:=sig D.
Let j:J:=(w;(i,d)).
Let u:=fun z:J=>(z.1;fst z.2):U.
Let v:=fun z:J=>(z.1;snd z.2):V.
Let r:Pushout u v->X:=@Pushout_rec _ _ _ u v X pr1 pr1 (fun z=>idpath z.1).
Context (ts:GroupIsomorphism (Pi1[X,w]) BinaryOctahedral.BinaryOctahedral.group).
Record diagram:= {
 js:GroupIsomorphism (Pi1[J,j]) BinaryOctahedral.BinaryOctahedral.common;
 us:GroupIsomorphism (Pi1[U,u j]) BinaryOctahedral.BinaryOctahedral.q16;
 vs:GroupIsomorphism (Pi1[V,v j]) BinaryOctahedral.BinaryOctahedral.dic3;
 axis_square:forall g,us(pm u j g)=BinaryOctahedral.BinaryOctahedral.common_q16(js g);
 diag_square:forall g,vs(pm v j g)=BinaryOctahedral.BinaryOctahedral.common_dic3(js g);
 axis_project:forall g,(us g).1=ts(pm pr1 (u j) g);
 diag_project:forall g,(vs g).1=ts(pm pr1 (v j) g)
}.
Context (m:diagram){L:Type}(l:Pushout u v->L).
Let base:=pushl' u v (u j).
Context (ls:GroupIsomorphism (Pi1 [L,l base]) OctahedralRelations.OctahedralRelations.sign_group)
 (ax:forall g,ls(pm (l o pushl) (u j) g)=OctahedralRelations.OctahedralRelations.axial_character(us m g)).
Local Opaque BinaryOctahedral.BinaryOctahedral.q16 BinaryOctahedral.BinaryOctahedral.dic3 BinaryOctahedral.BinaryOctahedral.common BinaryOctahedral.BinaryOctahedral.group.
Definition complete:LowerOrbitTests.LowerOrbitTests.group_coordinates u v j l r.
Proof.
 refine (C.charts u v j l r (js m)(us m)(vs m) ls ts _ _ _ _ _).
 - intro g. exact (ap (us m) (S.strict_pi u j g) @ axis_square m g).
 - intro g. exact (ap (vs m) (S.strict_pi v j g) @ diag_square m g).
 - intro g. exact (ap ls (S.on_left u v j l g) @ ax g).
 - intro g. exact (ap ts (S.on_left u v j r g) @ (axis_project m g)^).
 - intro g. exact (ap ts (S.right_family A D j g) @ (diag_project m g)^).
Defined.
End Data.
End SubgroupDiagramData.
