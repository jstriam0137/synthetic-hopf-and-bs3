(** Evaluate the actual two-variable join diagram after the Hopf projection. *)
From HoTT Require Import Basics Types Homotopy.Join.Core.
From Octonionic Require Import JoinRec2Naturality JoinRec2Reversal BRPinnedDiagram.
Require HopfStage CDProjectiveHopfWeyl.
From HoTT Require Import Pointed Homotopy.HSpace.Core Homotopy.HSpaceS1 Spaces.Spheres.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDProjectedJoinDiagram.
Section Post.
Context {A B P Q:Type} (f:P->Q).
Local Definition row (u:JoinRecData A B P):JoinRecData A B Q:=
  Build_JoinRecData (f o jl u) (f o jr u) (fun a b=>ap f (jg u a b)).
Local Definition edge {u v:JoinRecData A B P}(h:JoinRecPath u v):JoinRecPath (row u) (row v):=
  Build_JoinRecPath _ _ _ (row u) (row v) (fun a=>ap f (hl h a)) (fun b=>ap f (hr h b))
    (fun a b=>(ap_pp f _ _)^ @ ap (ap f) (hg h a b) @ ap_pp f _ _).
Local Definition trivial {x y:P}(p:x=y):
  (ap_pp f p 1)^ @ ap (ap f) (equiv_p1_1q (idpath p)) @ ap_pp f 1 p
    =equiv_p1_1q (idpath (ap f p)).
Proof. destruct p. reflexivity. Defined.
Local Definition edge_id `{Funext} (u:JoinRecData A B P):edge (row_id u)=row_id (row u).
Proof.
  refine (ap (fun k=>Build_JoinRecPath _ _ _ (row u) (row u) (fun _=>1) (fun _=>1) k) _).
  funext a b. apply trivial.
Defined.
Local Definition edge_path `{Funext} {u v:JoinRecData A B P}(h:JoinRecPath u v):
  ap row (row_to_path h)=row_to_path (edge h).
Proof.
  revert v h. srapply row_path_ind.
  exact (ap (ap row) (row_to_path_id u) @ (row_to_path_id _)^ @ ap row_to_path (edge_id u)^).
Defined.
Local Definition evaluates_row (u:JoinRecData A B P)(x:Join A B):f (join_rec u x)=join_rec (row u) x.
Proof.
  revert x. snapply Join_ind_FFlFr; try reflexivity. intros a b. apply equiv_p1_1q.
  exact (ap (ap f) (join_rec_beta_jg u a b) @ (join_rec_beta_jg (row u) a b)^).
Defined.
End Post.

Definition postcompose `{Funext} {A B C D P Q:Type} (f:P->Q)(r:Join2Data A B C D P)
  (x:Join A B)(y:Join C D):f (evaluate_join2 r x y)=evaluate_join2 (postcompose_join2 r f) x y.
Proof.
  refine (ap f (evaluate_by_rows r x y) @ evaluates_row f _ y @ _ @
    (evaluate_by_rows (postcompose_join2 r f) x y)^).
  apply (ap (fun w=>join_rec w y)). revert x. snapply Join_ind_FFlFr; try reflexivity.
  intros a b. apply equiv_p1_1q.
  exact (ap (ap (row f)) (rows_of_join2_beta r a b) @ edge_path f (row_square r a b) @
    (rows_of_join2_beta (postcompose_join2 r f) a b)^).
Defined.

Section Projection.
Context `{Univalence}.
Local Notation C:=(Sphere@{Set} 1).
Local Notation J:=(Join@{Set Set Set} C C).
Let draw:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture C C sgop_s1
  (fun u:C=>isequiv_hspace_right_op u).
Definition projected_diagram:=postcompose_join2 (data_of_diagram packed_br_diagram) draw.
Definition computes (a x:J):
  evaluate_join2 projected_diagram a x=draw (@hspace_op (pjoin (psphere 1) (psphere 1)) HopfStage.join_circle_hspace a x).
Proof.
  refine ((postcompose draw (data_of_diagram packed_br_diagram) a x)^ @ _).
  exact (ap draw (br_diagram_computes a x)).
Defined.
End Projection.
End CDProjectedJoinDiagram.
