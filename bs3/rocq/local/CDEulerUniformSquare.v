Require CDNormalizerProjectivePoles.
From HoTT Require Import Basics Types Pointed Cubical.PathSquare.
From HoTT.Homotopy Require Import Join Join.TriJoin Suspension.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane.
Require CDProjectiveRotations WindingClutch CDCanonicalPanel.
From Octonionic Require Import BRDiamondNaturality.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDEulerUniformSquare.
Module R:=CDProjectiveRotations.CDProjectiveRotations.
Module D:=CDCanonicalPanel.CDCanonicalPanel.
Local Notation J:=Join@{Set Set Set}.
Local Notation O2:=two_point_origin@{Set Set Set _}.
Local Definition arc {A:Type@{Set}}(q:A):@joinl Bool A true=joinl false:=zigzag true false q.
Local Definition arc_flip {A B:Type@{Set}}(u:A->B)(q:A):
  ap (functor_join negb u) (arc q)=(arc (u q))^.
Proof. unfold arc,zigzag. rewrite ap_pp,ap_V,!functor_join_beta_jglue,inv_pp,inv_V. reflexivity. Defined.

Section Transverse.
Context `{Univalence} (B:Type@{Set}).
Local Notation Q:=(J Bool B).
Local Notation Y:=(J Bool Q).
Let bool_part:=ltac:(pose (w:=R.Xsweep O2); let t:=type of w in
  let t':=eval hnf in t in lazymatch t' with forall x:?S,_ => unify S (J Bool (J Bool Bool)) end; exact w).
Let raw:Bool->Bool:=ltac:(let v:=type of bool_part in let t':=eval hnf in v in
  lazymatch t' with forall x,functor_join ?f _ x = _ => exact f end).
Let sign:raw=negb:=R.origin_flip.
Let X(f:Bool->Bool):Y->Y:=functor_join f (functor_join f idmap).
Definition sweep (x:Y):X raw x=x.
Proof.
  exact (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.sweep Bool raw (R.square_sweep O2 false) B x).
Defined.
Let move (y:Y):X negb y=y :=
  ap (fun f:Bool->Bool=>X f y) sign^ @ sweep y.
Let via (f:Bool->Bool)(i:Bool):X f (joinl i)=joinl i:=
  jglue (f i) (@joinl Bool B i) @ (jglue i (joinl i))^.
Local Definition assoc_edge (i j:Bool):
  ap (join_assoc Bool Bool B) (jglue i (@joinl Bool B j))=ap joinl (jglue i j).
Proof.
  let f:=constr:(functor_join (idmap:Bool->Bool) (join_sym Bool B)) in
  let g:=constr:(trijoin_twist Bool B Bool) in let h:=constr:(join_sym B (J Bool Bool)) in
  change (ap (h o g o f) (jglue i (joinl j))=ap joinl (jglue i j));
  rewrite (ap_compose f (h o g)), functor_join_beta_jglue, (ap_compose g h).
  change (ap (join_sym B (J Bool Bool)) (ap (trijoin_rec (trijoin_twist_recdata Bool B Bool)) (join13 i j))=ap joinl (jglue i j)).
  rewrite trijoin_rec_beta_join13.
  exact (ap_compose (@joinr B (J Bool Bool)) (join_sym B (J Bool Bool)) (jglue i j))^.
Defined.
Local Definition selected_pole (i:Bool):sweep (joinl i)=via raw i.
Proof.
  exact (CDNormalizerProjectivePoles.CDNormalizerProjectivePoles.left Bool raw (R.square_sweep O2 false) B i i 1).
Defined.
Local Definition moved_pole (i:Bool):move (joinl i)=via negb i.
Proof.
  unfold move. refine (whiskerL _ (selected_pole i) @ _).
  change (ap (fun f:Bool->Bool=>X f (joinl i)) sign^ @ via raw i=via negb i).
  generalize sign. generalize raw. intros f eq. destruct eq. apply concat_1p.
Defined.
Local Definition at_north:(move (joinl true))^=arc (@joinl Bool B true).
Proof. rewrite moved_pole. unfold via,arc,zigzag. rewrite inv_pp,inv_V. reflexivity. Defined.
Local Definition at_south:(move (joinl false))^=(arc (@joinl Bool B false))^ :=
  ap inverse (moved_pole false).
Let mirror:=functor_join negb (idmap:B->B).
Definition native (q:Q):
  PathSquare (arc (@joinl Bool B true)) (arc (@joinl Bool B false))^
    (arc q) (arc (mirror q))^.
Proof.
  apply sq_path.
  refine ((at_north^ @@ (arc_flip mirror q)^) @ _).
  refine ((concat_Ap (fun y=>(move y)^) (arc q))^ @ _).
  exact (ap_idmap (arc q) @@ at_south).
Defined.
End Transverse.

Section Longitude.
Context `{Univalence} (A B:Type@{Set})(e:A<~>B).
Local Notation Q:=(J Bool B).
Local Notation Y:=(J Bool Q).
Let read:Q->Susp A:=functor_susp e^-1 o join_to_susp B.
Let rd:Y->Susp (Susp A):=functor_susp read o join_to_susp Q.
Let read2_edge (i:Bool)(z:Q) :
  ap rd (jglue i z)=(if i as b return rd(joinl b)=rd(joinr z)
    then merid (read z) else 1).
Proof.
  refine (ap_compose (join_to_susp Q) (functor_susp read) _ @ _).
  unfold join_to_susp. rewrite Join_rec_beta_jglue. destruct i.
  - apply functor_susp_beta_merid.
  - reflexivity.
Defined.
Let edge (q:Q):ap rd (arc q)=merid (read q).
Proof.
  unfold arc,zigzag. rewrite ap_pp,ap_V,!read2_edge.
  apply concat_p1.
Defined.
Let input (s:Susp A):Q:=susp_to_join B (functor_susp e s).
Local Definition input_read (s:Susp A):read (input s)=s.
Proof.
  pose (f:=functor_susp e).
  refine (ap (functor_susp e^-1) (eisretr (equiv_join_susp B) (f s)) @ _).
  refine ((functor_susp_compose e e^-1 s)^ @ _).
  exact (functor2_susp (eissect e) s @ functor_susp_idmap s).
Defined.
Let mirror:=functor_join negb (idmap:B->B).
Local Definition reflected (q:Q):read (mirror q)=susp_neg A (read q) :=
  ap (functor_susp e^-1) (WindingClutch.join_flip_neg B q) @
  (susp_neg_natural e^-1 (join_to_susp B q))^.
Definition longitude (s:Susp A):D.square s :=
  map_oriented_square rd (edge (joinl true)) (edge (joinl false))
    (edge (input s) @ ap merid (input_read s))
    (edge (mirror (input s)) @ ap merid (reflected _ @ ap (susp_neg _) (input_read s)))
    (native B (input s)).
End Longitude.
End CDEulerUniformSquare.
