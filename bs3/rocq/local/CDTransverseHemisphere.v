Require CDNormalizerProjectivePoles.
From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Join.TriJoin Suspension.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane.
Require CDProjectiveRotations.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDTransverseHemisphere.
Module R:=CDProjectiveRotations.CDProjectiveRotations.
Section Sweep.
Context `{Univalence}.
Local Notation t:=two_point_origin.
Local Notation J:=Join@{Set Set Set}.
Let T:=J Bool (J Bool Bool).
Let disk:=J Bool (J Bool Unit).
Let axis (w:Bool):T:=joinr(joinr w).
Let tip:disk:=joinr(joinr tt).
Let embed (w:Bool):disk->T:=functor_join idmap (functor_join idmap (fun _=>w)).
Let sweep:=ltac:(pose (w:=R.Xsweep t); let v:=type of w in
  let t':=eval hnf in v in lazymatch t' with forall x:?X,_ => unify X T end; exact w).
Let flip:Bool->Bool:=ltac:(let s:=type of sweep in let v:=eval hnf in s in
  lazymatch v with forall x, (functor_join ?f _) x = _ => exact f end).
Let mirror:J Bool Bool->J Bool Bool:=functor_join flip idmap.
Let halfT:T->T:=functor_join flip mirror.
Let half:disk->disk:=functor_join flip (functor_join flip idmap).
Definition transverse (b:Bool)(x:T):halfT x=x.
Proof.
  apply (equiv_inj (join_assoc Bool Bool Bool)).
  refine (join_assoc_nat flip flip idmap x @ _).
  refine (functor2_join (R.square_sweep t b) (fun _=>1) _ @ functor_join_idmap _).
Defined.
Definition assoc_edge (i j:Bool):
  ap (join_assoc Bool Bool Bool) (jglue i (@joinl Bool Bool j))=ap joinl (jglue i j).
Proof.
  let f:=constr:(functor_join (idmap:Bool->Bool) (join_sym Bool Bool)) in
  let g:=constr:(trijoin_twist Bool Bool Bool) in let h:=constr:(join_sym Bool (J Bool Bool)) in
  change (ap (h o g o f) (jglue i (joinl j))=ap joinl (jglue i j));
  rewrite (ap_compose f (h o g)), functor_join_beta_jglue, (ap_compose g h).
  change (ap (join_sym Bool (J Bool Bool)) (ap (trijoin_rec (trijoin_twist_recdata Bool Bool Bool)) (join13 i j))=ap joinl (jglue i j)).
  rewrite trijoin_rec_beta_join13.
  exact (ap_compose (@joinr Bool (J Bool Bool)) (join_sym Bool (J Bool Bool)) (jglue i j))^.
Defined.
Let via (i j:Bool):halfT (joinl i)=joinl i:=
  jglue (flip i) (@joinl Bool Bool j) @ (jglue i (joinl j))^.
Definition transverse_pole (b i:Bool):
  transverse b (joinl i)=via i (if b then flip i else i).
Proof.
  apply (equiv_inj (equiv_ap (join_assoc Bool Bool Bool) _ _)).
  change (ap (join_assoc Bool Bool Bool) (transverse b (joinl i))=
    ap (join_assoc Bool Bool Bool) (via i (if b then flip i else i))).
  unfold transverse. rewrite ap_equiv_inj.
  change (1 @ (ap joinl (zigzag (flip i) i (if b then flip i else i)) @ 1)=
    ap (join_assoc Bool Bool Bool) (via i (if b then flip i else i))).
  rewrite concat_1p,concat_p1.
  unfold via,zigzag. rewrite !ap_pp, !ap_V, !assoc_edge. reflexivity.
Defined.
Let longitude:=functor_susp Bool_to_S0 o join_to_susp Bool.
Let read:=functor_susp longitude o join_to_susp (J Bool Bool).
Local Definition read_edge (i:Bool)(q:J Bool Bool):
  ap read (jglue i q)=(if i as s return read(joinl s)=read(joinr q)
    then merid (longitude q) else 1).
Proof.
  refine (ap_compose (join_to_susp (J Bool Bool)) (functor_susp longitude) _ @ _).
  unfold join_to_susp. rewrite Join_rec_beta_jglue.
  destruct i; [apply functor_susp_beta_merid | reflexivity].
Defined.
Let flip_is_negb:flip=negb:=R.origin_flip.
Let south_value:=ap (fun s:Bool=>read(joinl s)) (ap10 flip_is_negb true).
Definition forward_north (b:Bool):North=South:>Sphere 2:=
  ap read (transverse b (joinl true))^ @ south_value.
Definition forward_longitude (b:Bool):
  forward_north b=merid (if b then South else North).
Proof.
  unfold forward_north. rewrite transverse_pole. unfold via,south_value,halfT,mirror.
  generalize flip_is_negb. generalize flip. intros f equal. destruct equal^.
  destruct b; rewrite ap_V,ap_pp,ap_V,!read_edge; cbn; hott_simpl.
  all: rewrite (path_ishprop (ap10 equal true) 1); apply concat_p1.
Defined.
Definition selected_pole (i:Bool):sweep (joinl i)=via i i.
Proof.
  exact (CDNormalizerProjectivePoles.CDNormalizerProjectivePoles.left Bool flip (R.square_sweep t false) Bool i i 1).
Defined.
Definition selected_forward:
  ap read (sweep (joinl true))^ @ south_value=merid North.
Proof.
  refine (_ @ forward_longitude false).
  exact (ap (fun p:halfT (joinl true)=joinl true=>ap read p^ @ south_value)
    (selected_pole true @ (transverse_pole false true)^)).
Defined.
Local Instance inner_contr:Contr (Join Bool Unit) :=
  contr_equiv (Join Unit Bool) (equiv_join_sym Unit Bool).
Local Instance disk_contr:Contr disk :=
  contr_equiv (Join (Join Bool Unit) Bool) (equiv_join_sym (Join Bool Unit) Bool).
Let inner (w:Bool)(x:J Bool Unit):
  mirror (functor_join idmap (fun _=>w) x)=
  functor_join idmap (fun _=>w) (functor_join flip idmap x):=
  (functor_join_compose idmap (fun _=>w) flip idmap x)^ @
  functor_join_compose flip idmap idmap (fun _=>w) x.
Let half_embed (w:Bool)(x:disk):halfT (embed w x)=embed w (half x):=
  (functor_join_compose idmap (functor_join idmap (fun _=>w)) flip mirror x)^ @
  functor2_join (fun _=>1) (inner w) x @
  functor_join_compose flip (functor_join flip idmap)
    idmap (functor_join idmap (fun _=>w)) x.
(** The transverse half-turn fixes its two axis points, including the
    specified path supplied by the join associator. *)
Definition stationary (w:Bool):sweep (axis w)=1.
Proof.
  exact (CDNormalizerProjectivePoles.CDNormalizerProjectivePoles.axis Bool flip (R.square_sweep t false) Bool w).
Defined.
Let inside (x:disk):half x=x:=path_contr _ _.
(** The entire sweep restricts to either closed hemisphere. This is an
    equality with the path actually used in the Euler multiplication. *)
Definition preserves (w:Bool)(x:disk):
  sweep (embed w x)=half_embed w x @ ap (embed w) (inside x).
Proof.
  destruct (path_contr tip x).
  assert (at_tip:inside tip=1) by apply path_ishprop.
  rewrite at_tip. exact (stationary w).
Defined.
End Sweep.
End CDTransverseHemisphere.
