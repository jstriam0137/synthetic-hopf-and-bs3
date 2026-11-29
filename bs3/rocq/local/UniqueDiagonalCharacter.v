Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require BinaryCharacterCoordinates.
Local Open Scope path_scope.
Module UniqueDiagonalCharacter.
Module C:=BinaryCharacterCoordinates.BinaryCharacterCoordinates.
Module S:=C.S.
Definition signs:AbGroup.
Proof. refine(Build_AbGroup S.sign_group _). intros [] [];reflexivity. Defined.
Definition detect `{Funext} (A:AbGroup)(f g:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 A)
 (e:forall a:BinaryOctahedral.BinaryOctahedral.common,f(BinaryOctahedral.BinaryOctahedral.common_dic3 a)=g(BinaryOctahedral.BinaryOctahedral.common_dic3 a)):f=g.
Proof.
 pose(t:=OctahedralAbelianization.OctahedralAbelianization.diagonal_characters A).
 refine((eisretr t f)^ @ ap t _ @ eisretr t g).
 apply equiv_path_grouphomomorphism. exact e.
Defined.
Section Square.
Context `{Funext}{J U V L:Group}(ju:GroupHomomorphism J U)(jv:GroupHomomorphism J V)
 (lu:GroupHomomorphism U L)(lv:GroupHomomorphism V L)(js:GroupIsomorphism J BinaryOctahedral.BinaryOctahedral.common)
 (us:GroupIsomorphism U BinaryOctahedral.BinaryOctahedral.q16)(vs:GroupIsomorphism V BinaryOctahedral.BinaryOctahedral.dic3)(ls:GroupIsomorphism L S.sign_group)
 (jsu:forall x,us(ju x)=BinaryOctahedral.BinaryOctahedral.common_q16(js x))(jsv:forall x,vs(jv x)=BinaryOctahedral.BinaryOctahedral.common_dic3(js x))
 (axial:forall x,ls(lu x)=S.axial_character(us x))(meet:forall x,lu(ju x)=lv(jv x)).
Definition diagonal (x:V):ls(lv x)=S.diagonal_character(vs x).
Proof.
 pose(f:=grp_homo_compose ls (grp_homo_compose lv (grp_iso_inverse vs))).
 assert(e:forall p:BinaryOctahedral.BinaryOctahedral.common,f(BinaryOctahedral.BinaryOctahedral.common_dic3 p)=S.diagonal_character(BinaryOctahedral.BinaryOctahedral.common_dic3 p)).
 { intro p. pose(q:=(grp_iso_inverse js) p).
   pose(a:=jsv q @ ap BinaryOctahedral.BinaryOctahedral.common_dic3 (eisretr js p)).
   refine((ap (fun t:V=>ls(lv t)) ((eissect vs (jv q))^ @ ap (grp_iso_inverse vs) a))^ @ _).
   exact(ap ls (meet q)^ @ axial (ju q) @ ap S.axial_character (jsu q) @
    S.signs_agree(js q) @ ap (fun b=>S.diagonal_character(BinaryOctahedral.BinaryOctahedral.common_dic3 b)) (eisretr js p)). }
 pose(h:=detect signs f S.diagonal_character e).
 exact((ap (fun t:V=>ls(lv t)) (eissect vs x))^ @ ap (fun t:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 signs=>t(vs x)) h).
Defined.
End Square.
End UniqueDiagonalCharacter.
