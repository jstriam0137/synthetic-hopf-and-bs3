(** A square of the two join variables has four longitude labels. Each
    edge depends on three of the four complex phases. *)
From HoTT Require Import Basics Types Pointed Cubical.PathSquare
  Homotopy.Join.Core Homotopy.Suspension Homotopy.HSpace Homotopy.HSpaceS1 Spaces.Spheres.
From Octonionic Require Import BRDiagrams BRMiddleDiamond BRPinnedDiagram BRPhaseAutomorphism
  JoinRec2Naturality BRDiagramReversal BRImaginaryDiamond.
Require CDNormalizerProjectedDiamond CDProjectedJoinDiagram HopfStage.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDLongitudeDiagram.
Module N:=CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.
Module J2:=CDProjectedJoinDiagram.CDProjectedJoinDiagram.
Local Notation C:=(Sphere@{Set} 1).
Local Notation J:=(Join@{Set Set Set} C C).
Definition labels:=br_corner*(C*(C*C))->C.
Definition angles (l:labels)(a b c d:C):N.angles:=
  ((l (AC,(a,(b,c))),l (BD,(a,(b,d)))),(l (BC,(a,(c,d))),l (AD,(b,(c,d))))).
Definition diagram:={l:labels & forall a b c d,N.square_at (angles l a b c d)}.
Definition frame (u:diagram)(a b c d:C):N.framed:=(angles u.1 a b c d;u.2 a b c d).
Definition data (u:diagram):Join2Data C C C C (Susp C):=
  Build_Join2Data (fun _ _=>North) (fun _ _=>South) (fun _ _=>South) (fun _ _=>North)
    (fun a c d=>merid (u.1 (BC,(a,(c,d))))) (fun b c d=>(merid (u.1 (AD,(b,(c,d)))))^)
    (fun c a b=>merid (u.1 (AC,(a,(b,c))))) (fun d a b=>(merid (u.1 (BD,(a,(b,d)))))^)
    (fun a b c d=>(sq_path^-1 (u.2 a b c d))^).

Section Descent.
Context `{Univalence} (u v:diagram) (h:forall a b c d,frame u a b c d=frame v a b c d).
Let move a b c d:angles u.1 a b c d=angles v.1 a b c d:=(h a b c d)..1.
Let at_label (w:br_corner*(C*(C*C))) :u.1 w=v.1 w.
Proof.
  destruct w as [[| | |] [x [y z]]].
  - exact (ap (corner_component AC) (move x y z North)).
  - exact (ap (corner_component BD) (move x y North z)).
  - exact (ap (corner_component BC) (move x North y z)).
  - exact (ap (corner_component AD) (move North x y z)).
Defined.
Let base:=path_forall u.1 v.1 at_label.
Local Definition component {l r:labels}(p:l=r)(a b c d:C)(k:br_corner):
  ap (corner_component k) (ap (fun l=>angles l a b c d) p)=
    match k as e return corner_component e (angles l a b c d)=corner_component e (angles r a b c d) with
    | AC=>apD10 p (AC,(a,(b,c))) | BD=>apD10 p (BD,(a,(b,d)))
    | BC=>apD10 p (BC,(a,(c,d))) | AD=>apD10 p (AD,(b,(c,d))) end.
Proof. destruct p,k; reflexivity. Defined.
Let fixed (a b c d:C):ap (fun l=>angles l a b c d) base=move a b c d.
Proof.
  apply BRDiagrams.four_paths_equal. intro k. refine (component base a b c d k @ _).
  destruct k; refine (apD10_path_forall u.1 v.1 at_label _ @ _).
  - exact (@BRDiagrams.circle_to_set_constant (u.1 (AC,(a,(b,c)))=v.1 (AC,(a,(b,c)))) _
      (fun z=>ap (corner_component AC) (move a b c z)) d).
  - exact (@BRDiagrams.circle_to_set_constant (u.1 (BD,(a,(b,d)))=v.1 (BD,(a,(b,d)))) _
      (fun z=>ap (corner_component BD) (move a b z d)) c).
  - exact (@BRDiagrams.circle_to_set_constant (u.1 (BC,(a,(c,d)))=v.1 (BC,(a,(c,d)))) _
      (fun z=>ap (corner_component BC) (move a z c d)) b).
  - exact (@BRDiagrams.circle_to_set_constant (u.1 (AD,(b,(c,d)))=v.1 (AD,(b,(c,d)))) _
      (fun z=>ap (corner_component AD) (move z b c d)) a).
Defined.
Local Definition at_cell {l r:labels}(p:l=r)(k:forall a b c d,N.square_at (angles l a b c d))(a b c d:C):
  transport (fun l=>forall a b c d,N.square_at (angles l a b c d)) p k a b c d=
    transport N.square_at (ap (fun l=>angles l a b c d) p) (k a b c d).
Proof. destruct p. reflexivity. Defined.
(** Changing all four phase coordinates at once descends to the individual
    edges because each unused phase is connected and longitude paths form sets. *)
Definition equal:u=v.
Proof.
  apply path_sigma' with base. funext a b c d.
  exact (at_cell base u.2 a b c d @ ap (fun p=>transport N.square_at p (u.2 a b c d))
    (fixed a b c d) @ (h a b c d)..2).
Defined.
End Descent.

Section Project.
Variable t:C->C->C.
Definition read_labels (l:br_labels):labels.
Proof.
  intros [[| | |] [x [y z]]].
  - exact (t (l (AC,(x,z))) (l (BC,(y,z)))).
  - exact (t (l (BD,(y,z))) (l (AD,(x,z)))).
  - exact (t (l (AC,(x,y))) (l (AD,(x,z)))).
  - exact (t (l (BD,(x,z))) (l (BC,(x,y)))).
Defined.
Definition read (v:br_diagram):diagram:=
  (read_labels v.1;fun a b c d=>(N.read_square t (labels_at v.1 a b c d;v.2 a b c d)).2).
Definition read_data `{Funext} (v:br_diagram):
  postcompose_join2 (data_of_diagram v) (N.draw t)=data (read v).
Proof.
  unfold data_of_diagram,postcompose_join2,post_join2_action,data. cbn beta iota zeta.
  srapply rebase_join2_data.
  - intros a c d. exact (N.edge t (v.1 (AC,(a,c))) (v.1 (AD,(a,d)))).
  - intros b c d. exact (ap_V (N.draw t) _ @ ap inverse (N.edge t (v.1 (BD,(b,d))) (v.1 (BC,(b,c))))).
  - intros c a b. exact (N.edge t (v.1 (AC,(a,c))) (v.1 (BC,(b,c)))).
  - intros d a b. exact (ap_V (N.draw t) _ @ ap inverse (N.edge t (v.1 (BD,(b,d))) (v.1 (AD,(a,d))))).
  - intros a b c d. exact (BRPhaseAutomorphism.postlabel_cell (N.draw t) _ _ _ _ (v.2 a b c d)).
Defined.
End Project.

Section Actual.
Context `{Univalence}.
Let t:=N.F.P.angle C C sgop_s1 (fun u:C=>isequiv_hspace_right_op u).
Definition cayley_dickson:=read t packed_br_diagram.
Definition factor (a b c d:C):
  frame cayley_dickson a b c d=
    N.send (sgop_s1 (HopfStage.complex_conj (N.F.outer a b)))
      (N.read_square (fun u v=>t (HopfStage.complex_neg u) v)
        (packed_phase (sgop_s1 (HopfStage.complex_conj (N.F.inner a b)) (t c d)))):=
  N.factor a b c d.
Definition computes (a x:J):
  evaluate_join2 (data cayley_dickson) a x=
  N.draw t (@hspace_op (pjoin (psphere 1) (psphere 1)) HopfStage.join_circle_hspace a x).
Proof.
  refine (ap (fun r=>evaluate_join2 r a x) (read_data t packed_br_diagram)^ @ _).
  exact (J2.computes a x).
Defined.
End Actual.
End CDLongitudeDiagram.
