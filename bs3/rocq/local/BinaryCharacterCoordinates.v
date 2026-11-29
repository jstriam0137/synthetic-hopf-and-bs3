Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require OrbitCharacterSpan.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module BinaryCharacterCoordinates.
Module C:=OrbitCharacterSpan.OrbitCharacterSpan.
Module S:=C.R.
Section Algebra.
Context {J U V L T:Group}(ju:GroupHomomorphism J U)(jv:GroupHomomorphism J V)
 (lu:GroupHomomorphism U L)(lv:GroupHomomorphism V L)
 (ru:GroupHomomorphism U T)(rv:GroupHomomorphism V T).
Record coordinates:Type:={
 j_iso:GroupIsomorphism J BinaryOctahedral.BinaryOctahedral.common; u_iso:GroupIsomorphism U BinaryOctahedral.BinaryOctahedral.q16;
 v_iso:GroupIsomorphism V BinaryOctahedral.BinaryOctahedral.dic3; l_iso:GroupIsomorphism L S.sign_group; t_iso:GroupIsomorphism T BinaryOctahedral.BinaryOctahedral.group;
 ju_square:forall x,u_iso(ju x)=BinaryOctahedral.BinaryOctahedral.common_q16(j_iso x);
 jv_square:forall x,v_iso(jv x)=BinaryOctahedral.BinaryOctahedral.common_dic3(j_iso x);
 lu_square:forall x,l_iso(lu x)=S.axial_character(u_iso x);
 lv_square:forall x,l_iso(lv x)=S.diagonal_character(v_iso x);
 ru_square:forall x,t_iso(ru x)=(u_iso x).1;
 rv_square:forall x,t_iso(rv x)=(v_iso x).1
}.
Definition lifting:=
 forall (A:AbGroup)(a:GroupHomomorphism U A)(b:GroupHomomorphism V A),
 (forall x:J,a(ju x)=b(jv x))->
 merely {p:GroupHomomorphism L A * GroupHomomorphism T A &
 prod (forall x:U,a x=fst p(lu x)*snd p(ru x))
 (forall x:V,b x=fst p(lv x)*snd p(rv x))}.
Context `{Funext}.
Definition lift (d:coordinates):lifting.
Proof.
 intros A a b h. pose(Ui:=u_iso d). pose(Vi:=v_iso d). pose(Ji:=j_iso d).
 pose(au:=grp_homo_compose a (grp_iso_inverse Ui)). pose(bv:=grp_homo_compose b (grp_iso_inverse Vi)).
 assert(eqv:forall x:BinaryOctahedral.BinaryOctahedral.common,au(BinaryOctahedral.BinaryOctahedral.common_q16 x)=bv(BinaryOctahedral.BinaryOctahedral.common_dic3 x)).
 { intro x. pose(y:=(grp_iso_inverse Ji) x).
   assert(l:Ui(ju y)=BinaryOctahedral.BinaryOctahedral.common_q16 x) by exact(ju_square d y @ ap BinaryOctahedral.BinaryOctahedral.common_q16 (eisretr Ji x)).
   assert(r:Vi(jv y)=BinaryOctahedral.BinaryOctahedral.common_dic3 x) by exact(jv_square d y @ ap BinaryOctahedral.BinaryOctahedral.common_dic3 (eisretr Ji x)).
   exact((ap a ((eissect Ui (ju y))^ @ ap (grp_iso_inverse Ui) l))^ @ h y @
    ap b ((eissect Vi (jv y))^ @ ap (grp_iso_inverse Vi) r)). }
 pose(input:=((au,bv);eqv):C.compatible A). pose(e:=C.orbit_character_restriction A).
 pose(z:=e^-1 input). pose(hh:=eisretr e input).
 apply tr. exists(grp_homo_compose (fst z)(l_iso d),grp_homo_compose (snd z)(t_iso d)). split.
 - intro x. refine((ap a (eissect Ui x))^ @ (ap (fun t:C.compatible A=>fst t.1 (Ui x)) hh)^ @ _).
   exact(ap011 sg_op (ap (fst z)(lu_square d x)^)(ap (snd z)(ru_square d x)^)).
 - intro x. refine((ap b (eissect Vi x))^ @ (ap (fun t:C.compatible A=>snd t.1 (Vi x)) hh)^ @ _).
   exact(ap011 sg_op (ap (fst z)(lv_square d x)^)(ap (snd z)(rv_square d x)^)).
Defined.
End Algebra.
End BinaryCharacterCoordinates.
