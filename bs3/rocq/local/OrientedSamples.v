From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Require TriangleIntegration FrameOrientation FlagTopCochains FlagCoboundary.
Local Open Scope path_scope.

Module OrientedSamples.
Module O:=FrameOrientation.FrameOrientation.
Module T:=TriangleIntegration.TriangleIntegration.
Module G:=FlagTopCochains.FlagTopCochains.
Module B:=FlagCoboundary.FlagCoboundary.
Section Orientations.
Context `{Funext}.
Definition acts {X Y:Type}(e:X<~>Y):O.orientation X->O.orientation Y :=
 Trunc_functor 0 (fun c=>e oE c).
Definition compose {X Y Z:Type}(g:Y<~>Z)(f:X<~>Y)(a:O.orientation X):acts (g oE f) a=acts g (acts f a).
Proof. revert a. snapply Trunc_ind. 1:intro;exact _. intro c. apply (ap tr),path_equiv,path_forall. reflexivity. Defined.
Definition along {X}(P:X->Type)(ori:forall x,O.orientation (P x)){x y:X}(p:x=y):
 acts (equiv_transport P p) (ori x)=ori y.
Proof. destruct p. generalize (ori x). snapply Trunc_ind. 1:intro;exact _. intro c. apply (ap tr),path_equiv,path_forall;reflexivity. Defined.
Definition same `{Univalence}{X Y:Type}(f:X<~>Y)(x:Circle<~>X)(y:Circle<~>Y)
 (p:acts f (tr x)=tr y):merely (forall b:Circle,y^-1 (f (x b))=b).
Proof.
 change (@tr 0 _ (f oE x)=tr y) in p.
 refine (Trunc_functor (-1) _ ((equiv_path_Tr (n:=-1) _ _)^-1 p)).
 intro e. destruct e. apply eissect.
Defined.
End Orientations.
Section Samples.
Context `{Univalence}{I:Type}(P:I->FlagPresentation)(Q:forall t,flag_realization (P t)->Type)
 (ori:forall t x,O.orientation (Q t x))(fc:G.region_charts P Q)(ec:B.edge_charts P Q)
 (fo:forall i:G.regions P,tr(fc i)=ori i.1 (pushr i.2))
 (eo:forall i:B.edge_indices P,tr(ec i)=ori i.1 (pushl (coeq (flag_tgt (P i.1) i.2)))).
Context (i:I)(d:flag_triangle (P i)).
Local Notation F:=(P i).
Local Notation qg:=(fun x=>Q i (pushl x)).
Local Notation so:=(fun x=>ori i (pushl x)).
Local Notation a:=(flag_first F d).
Local Notation b:=(flag_last F d).
Local Notation c:=(flag_long F d).
Local Notation start:=((pglue' (FlagCells.boundary_loop F) (@fst (flag_triangle F) Circle) (d,base))^).
Local Notation edge_step e:=(@cglue _ _ (flag_src F) (flag_tgt F) e) (only parsing).
Local Notation C:=(@coeq _ _ (flag_src F) (flag_tgt F)).
Local Notation path1:=(edge_step a).
Local Notation before2:=(path1 @ ap C (flag_12 F d)).
Local Notation path3:=(before2 @ edge_step b @ ap C (flag_23 F d)).
Local Definition initial:=equiv_transport (Q i) start.
Local Definition at_start:acts initial (tr (fc (i;d)))=so (C(flag_src F a)) :=
 ap (acts initial) (fo(i;d)) @ along (Q i) (ori i) start.
Local Definition sample (e:flag_edge F)(w:C(flag_src F a)=C(flag_tgt F e)):
 merely (forall b:Circle,(ec(i;e))^-1 (transport qg w (initial (fc(i;d)b)))=b).
Proof.
 apply (same (equiv_transport qg w oE initial) (fc(i;d)) (ec(i;e))).
 refine (compose _ _ _ @ ap (acts (equiv_transport qg w)) at_start @ _).
 exact (along qg so w @ (eo(i;e))^).
Defined.
Definition first:=sample a path1.
Definition middle:merely (forall x:Circle, (ec(i;b))^-1
  (transport qg (edge_step b) (transport qg before2 (initial (fc(i;d)x))))=x).
Proof.
 refine (Trunc_functor (-1) _ (sample b (before2 @ edge_step b))).
 intros n x. exact (ap (ec(i;b))^-1 (transport_pp qg before2 (edge_step b) _)^ @ n x).
Defined.
Definition last:=sample c path3.
End Samples.
End OrientedSamples.
