Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group Subgroup.
Require Import WindingPushout.
Require LowerOrbitTests MarkedDiagramSquares SmallPointedCoordinates.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module SmallOrbitDiagram.
Module K:=LowerOrbitTests.LowerOrbitTests.
Module C:=K.B.
Module S:=C.S.
Module P:=SmallPointedCoordinates.SmallPointedCoordinates.
Module M:=MarkedDiagramSquares.MarkedDiagramSquares.
Local Notation pi:=CharacterPushout.CharacterPushout.pi.
Definition flag_group:Group@{Set}:=BinaryOctahedral.BinaryOctahedral.common.
Definition axial_group:Group@{Set}:=BinaryOctahedral.BinaryOctahedral.q16.
Definition diagonal_group:Group@{Set}:=BinaryOctahedral.BinaryOctahedral.dic3.
Definition sign_group:Group@{Set}:=S.sign_group@{Set Set Set}.
Definition common:GroupHomomorphism@{Set Set} flag_group diagonal_group:=BinaryOctahedral.BinaryOctahedral.common_dic3.
Definition sign:GroupHomomorphism@{Set Set} axial_group sign_group:=S.axial_character.
Definition forget:GroupHomomorphism@{Set Set} axial_group BinaryOctahedral.BinaryOctahedral.group:=@subgroup_incl BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.q16.

(** Membership in these finite subgroups is given by Boolean equations.
    Repacking a member keeps the element of 2O and can lower the universe
    of the subgroup predicate. *)
Definition repack {G:Group@{Set}} (P:Subgroup G)(Q:Subgroup@{Set Set} G)
  (to:forall x,P x->Q x)(back:forall x,Q x->P x):GroupIsomorphism P (subgroup_group@{Set Set Set} Q).
Proof.
  unshelve refine (Build_GroupIsomorphism _ _
    (@Build_GroupHomomorphism P (subgroup_group@{Set Set Set} Q) (fun x=>(x.1;to x.1 x.2)) _) _).
  all: first [solve [intros x y; apply path_sigma_hprop; reflexivity]
             | refine (isequiv_adjointify _ (fun y=>(y.1;back y.1 y.2)) _ _);
               intro z; apply path_sigma_hprop; reflexivity].
Defined.
Definition literal_path@{u v} {A:Set}{x y:A}(p:@paths@{u} A x y):@paths@{v} A x y.
Proof. destruct p. reflexivity. Defined.
Definition small_flag@{g p q a b c d +}:GroupIsomorphism@{g Set}
  (subgroup_group@{g g Set} BinaryOctahedral.BinaryOctahedral.common@{g p q a b c d}) flag_group:=
  repack BinaryOctahedral.BinaryOctahedral.common@{g p q a b c d} BinaryOctahedral.BinaryOctahedral.common@{Set Set Set Set Set Set Set}
    (fun _ s=>(literal_path (fst s),literal_path (snd s)))
    (fun _ s=>(literal_path (fst s),literal_path (snd s))).
Definition small_axis@{g p a b +}:GroupIsomorphism@{g Set}
  (subgroup_group@{g p Set} BinaryOctahedral.BinaryOctahedral.q16@{p a b}) axial_group:=
  repack BinaryOctahedral.BinaryOctahedral.q16@{p a b} BinaryOctahedral.BinaryOctahedral.q16@{Set Set Set} (fun _ s=>literal_path s) (fun _ s=>literal_path s).
Definition small_diagonal@{g p a b +}:GroupIsomorphism@{g Set}
  (subgroup_group@{g p Set} BinaryOctahedral.BinaryOctahedral.dic3@{p a b}) diagonal_group:=
  repack BinaryOctahedral.BinaryOctahedral.dic3@{p a b} BinaryOctahedral.BinaryOctahedral.dic3@{Set Set Set} (fun _ s=>literal_path s) (fun _ s=>literal_path s).
Definition small_sign@{g p q +}:GroupIsomorphism@{g Set} S.sign_group@{g p q} sign_group:=
  @Build_GroupIsomorphism@{g Set} S.sign_group@{g p q} sign_group
    (@Build_GroupHomomorphism@{g Set} S.sign_group@{g p q} sign_group (fun x:Bool=>x) (fun _ _=>idpath))
    (isequiv_idmap Bool).
Definition small_binary@{g +}:GroupIsomorphism@{g Set} BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.group:=
  @Build_GroupIsomorphism@{g Set} BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.group
    (@Build_GroupHomomorphism@{g Set} BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.group (fun x:BinaryOctahedral.BinaryOctahedral.form=>x) (fun _ _=>idpath))
    (isequiv_idmap BinaryOctahedral.BinaryOctahedral.form).
Record charts (J U V L T:pType@{Set})(v:J->*V)(h:U->*L)(k:U->*T):Type:={
  js:GroupIsomorphism@{Set Set} (Pi1@{Set} J) flag_group;
  us:GroupIsomorphism@{Set Set} (Pi1@{Set} U) axial_group;
  vs:GroupIsomorphism@{Set Set} (Pi1@{Set} V) diagonal_group;
  ls:GroupIsomorphism@{Set Set} (Pi1@{Set} L) sign_group;
  ts:GroupIsomorphism@{Set Set} (Pi1@{Set} T) BinaryOctahedral.BinaryOctahedral.group;
  diagonal_square:forall x,vs(pi v x)=common(js x);
  axis_square:forall x,ls(pi h x)=sign(us x);
  forget_square:forall x,ts(pi k x)=forget(us x)
}.
Section Change.
Context `{Funext}{J U V L T:Type}(u:J->U)(v:J->V)(j:J).
Let E:=Pushout u v.
Let b:=pushl' u v (u j).
Context (l:E->L)(r:E->T)(sj:IsSmall@{Set _} J)(su:IsSmall@{Set _} U)
  (sv:IsSmall@{Set _} V)(sl:IsSmall@{Set _} L)(st:IsSmall@{Set _} T).
Let Jp:=[J,j]. Let Up:=[U,u j]. Let Vp:=[V,v j]. Let Lp:=[L,l b]. Let Tp:=[T,r b].
Let h:=l o pushl' u v. Let k:=r o pushl' u v.
Context (c:K.group_coordinates u v j l r).
Let ej:=grp_iso_compose small_flag (C.j_iso _ _ _ _ _ _ c).
Let eu:=grp_iso_compose small_axis (C.u_iso _ _ _ _ _ _ c).
Let ev:=grp_iso_compose small_diagonal (C.v_iso _ _ _ _ _ _ c).
Let el:=grp_iso_compose small_sign (C.l_iso _ _ _ _ _ _ c).
Let et:=grp_iso_compose small_binary (C.t_iso _ _ _ _ _ _ c).
Definition transfer:charts (P.model Jp sj) (P.model Up su) (P.model Vp sv) (P.model Lp sl) (P.model Tp st)
   (P.small_map v j sj sv) (P.small_map h (u j) su sl) (P.small_map k (u j) su st).
Proof.
  refine (Build_charts _ _ _ _ _ _ _ _ (P.read Jp sj ej) (P.read Up su eu)
    (P.read Vp sv ev) (P.read Lp sl el) (P.read Tp st et) _ _ _).
  - apply (P.square v j sj sv ej ev common). intro x.
    refine (ap ev (M.strict_pi v j x)^ @ ap small_diagonal (C.jv_square _ _ _ _ _ _ c x) @ _).
    apply path_sigma_hprop. reflexivity.
  - apply (P.square h (u j) su sl eu el sign). intro x.
    exact (ap el (M.on_left u v j l x)^ @ C.lu_square _ _ _ _ _ _ c x).
  - apply (P.square k (u j) su st eu et forget). intro x.
    exact (ap et (M.on_left u v j r x)^ @ C.ru_square _ _ _ _ _ _ c x).
Defined.
End Change.
End SmallOrbitDiagram.
