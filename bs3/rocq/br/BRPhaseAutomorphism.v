(** Continuous rotation of the second complex coordinate of the
    quaternionic join is multiplicative for the concrete BR product. *)
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Homotopy.Suspension
  Homotopy.Join.Core Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.CayleyDickson Spaces.Spheres.
From Octonionic Require Import QuaternionicImaginaroid JoinRec2Naturality
  BRDiamond BRDiamondNaturality BRMiddleDiamond BRDiamondSymmetry BRDiamondComposition
  BRDiagrams BRDiagramReversal BRPinnedDiagram BRMiddleAssociativity BRImaginaryDiamond
  BRImaginaryActions JoinLabelCompositions.
Local Open Scope path_scope.
Local Notation C := (Sphere 1).
Local Notation J := (Join C C).

Definition postlabel_diagram (f g:C->C) (d:br_diagram) : br_diagram.
Proof.
  refine (exist _ (fun w=>let '(k,_) := w in
     match k with AC|BD=>f (d.1 w) | BC|AD=>g (d.1 w) end) _).
  exact (fun a b c e=>diamond_map f g (d.2 a b c e)).
Defined.

Local Definition postlabel_cell {X Y} (f:X->Y) {x x' y y':X}
  {p:x=y} {q:x'=y'} {r:x=y'} {s:x'=y}
  {p':f x=f y} {q':f x'=f y'} {r':f x=f y'} {s':f x'=f y}
  (bp:ap f p=p') (bq:ap f q=q') (br:ap f r=r') (bs:ap f s=s')
  (w:PathSquare p q^ r s^) :
  rebase_polygon br (ap_V f s @ ap inverse bs) bp (ap_V f q @ ap inverse bq)
     ((ap_pp f r q^)^ @ ap (ap f) (sq_path^-1 w)^ @ ap_pp f p s^)
    = (sq_path^-1 (map_oriented_square f bp bq br bs w))^.
Proof.
  destruct bp,bq,br,bs. revert x' x y' y q p s r w.
  srapply reverse_edges_ind. reflexivity.
Defined.

Definition postlabel_data `{Funext} (f g:C->C) (d:br_diagram)
  : postcompose_join2 (data_of_diagram d) (functor_join f g)
      = data_of_diagram (postlabel_diagram f g d).
Proof.
  unfold data_of_diagram, postcompose_join2, post_join2_action. cbn beta iota zeta.
  srapply rebase_join2_data.
  - intros. exact (functor_join_beta_jglue f g _ _).
  - intros. exact (ap_V _ _ @ ap inverse (functor_join_beta_jglue f g _ _)).
  - intros. exact (functor_join_beta_jglue f g _ _).
  - intros. exact (ap_V _ _ @ ap inverse (functor_join_beta_jglue f g _ _)).
  - intros a b c e. exact (postlabel_cell (functor_join f g) _ _ _ _ (d.2 a b c e)).
Defined.

Definition generic_labels (d:br_diagram) : join_labels C C C C C C :=
  Build_join_labels (fun a c=>d.1 (AC,(a,c))) (fun b e=>d.1 (BD,(b,e)))
    (fun b c=>d.1 (BC,(b,c))) (fun a e=>d.1 (AD,(a,e))) d.2.

Definition postlabel_evaluates `{Univalence} (f g:C<~>C) (d:br_diagram) (x y:J)
  : functor_join f g (evaluate_join2 (data_of_diagram d) x y) =
       evaluate_join2 (data_of_diagram (postlabel_diagram f g d)) x y
  := label_evaluate_post f g (generic_labels d) x y.

Definition br_complex_left_overlap `{Univalence} (u a:C) (z:J)
    (star:=conjugate_susp (Sphere 0) (susp_neg Empty)) :
  evaluate_join2_precompose_r (data_of_diagram packed_br_diagram)
    (phase_times_left a) (phase_times_left (star a)) (joinl u) z =
  postlabel_evaluates (phase_times_left u) (phase_times_left (star u)) packed_br_diagram (joinl a) z :=
  label_pre_on_left (generic_labels packed_br_diagram) _ _ u z @
    unary_compositions_agree (phase_times_left u) (phase_times_left (star u))
      (phase_times_left a) (phase_times_left (star a)) z @
    (label_evaluate_on_left (phase_times_left u) (phase_times_left (star u))
       (generic_labels packed_br_diagram) a z)^.

Section Rotation.
  Context `{Univalence}.
  Local Notation m := sgop_s1.
  Local Notation j := (conjugate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation Z := (phase_parameter circle_imaginaroid).
  Local Definition switch (x y t:C) : m x (m y t)=m y (m x t) :=
    associative_sgop_s1 _ _ _ @ ap (fun u=>m u t) (commutative_sgop_s1 x y)
       @ (associative_sgop_s1 _ _ _)^.

  Local Definition cancel_last (v d b:C) : m (m v d) (m b (j v))=m d b.
  Proof.
    refine ((associative_sgop_s1 _ _ _)^ @ switch _ _ _ @ ap (m d) _).
    exact (switch v b (j v) @ ap (m b) (commutative_sgop_s1 v (j v)
       @ @cdi_susp_conjug_left_inv _ circle_imaginaroid v) @ rightidentity_s1 b).
  Defined.

  Definition rotation_parameter (v a b c d:C) : Z a (m v b) c (m v d)=Z a b c d.
  Proof.
    refine (ap (m _) (@cdi_susp_conjug_distr _ circle_imaginaroid v b) @ _).
    exact ((associative_sgop_s1 _ _ _)^ @ ap (m _) (cancel_last v d (j b))
       @ associative_sgop_s1 _ _ _).
  Defined.

  Definition phase_rotation (v:C) : J<~>J := equiv_functor_join (equiv_idmap C) (phase_times_left v).
  Definition rotation_packed_square (v a b c d:C) :
    packed_map idmap (m v) (packed_attached a b c d) = packed_attached a (m v b) c (m v d).
  Proof.
    pose (u:=phase_times_left v).
    refine (ap (packed_map idmap (m v)) (BRImaginaryDiamond.attach_phase a b c d)^
       @ packed_map_compose (equiv_idmap C) u _ _ _ @ _ @ BRImaginaryDiamond.attach_phase _ _ _ _).
    refine (ap (fun g=>packed_map (first_phase_equiv a c) g (packed_phase (Z a b c d)))
       (path_forall _ _ (fun t=>switch v c _ @ ap (m c) (switch v t b))) @ _).
    exact (ap (fun t=>packed_map (first_phase_equiv a c) (second_phase_equiv (m v b) c)
                (packed_phase t)) (rotation_parameter v a b c d)^).
  Defined.

  Local Notation D := packed_br_diagram.
  Definition rotated_diagram (v:C) : postlabel_diagram idmap (m v) D =
    relabel_right (relabel_left D idmap (m v)) idmap (m v) :=
    descend_diagram _ _ _ _ (fun a b c d=>(rotation_packed_square v a b c d)..1)
                            (fun a b c d=>(rotation_packed_square v a b c d)..2).

  Local Notation mul := (@hspace_op (pjoin (psphere 1) (psphere 1)) quaternionic_join_product).
  Definition phase_rotation_multiplicative (v:C) (x y:J) :
    phase_rotation v (mul x y) = mul (phase_rotation v x) (phase_rotation v y).
  Proof.
    pose (u:=phase_times_left v). pose (E:=data_of_diagram D).
    refine (ap (phase_rotation v) (br_diagram_computes x y)^
      @ postlabel_evaluates (equiv_idmap C) u D x y
      @ ap (fun k=>evaluate_join2 (data_of_diagram k) x y) (rotated_diagram v) @ _).
    refine ((evaluate_join2_precompose_r (reindex_join2_l E idmap u) (equiv_idmap C) u x y)^
      @ (evaluate_join2_precompose_l E (equiv_idmap C) u x (phase_rotation v y))^ @ _).
    exact (br_diagram_computes (phase_rotation v x) (phase_rotation v y)).
  Defined.
End Rotation.
