(** The circled vertex-and-diamond description evaluates to the pinned
    Buchholtz--Rijke operation. *)
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Homotopy.Suspension
  Homotopy.Join.Core Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.CayleyDickson
  Spaces.Spheres.
From Octonionic Require Import QuaternionicImaginaroid BRDiamond BRDiamondNaturality
  BRMiddleDiamond BRDiagrams JoinRec2Naturality.
Local Open Scope path_scope.

Local Notation C := (Sphere 1).
Local Notation J := (Join C C).
Definition data_of_diagram (v:br_diagram) : Join2Data C C C C J :=
  let l := v.1 in
  Build_Join2Data
    (fun a c=>joinl (l (AC,(a,c)))) (fun a d=>joinr (l (AD,(a,d))))
    (fun b c=>joinr (l (BC,(b,c)))) (fun b d=>joinl (l (BD,(b,d))))
    (fun a c d=>jglue _ _) (fun b c d=>(jglue _ _)^)
    (fun c a b=>jglue _ _) (fun d a b=>(jglue _ _)^)
    (fun a b c d=>(sq_path^-1 (v.2 a b c d))^).

Definition br_label_functions : br_labels :=
  fun e => let '(k,(x,y)):=e in
    let j:=conjugate_susp (Sphere 0) (susp_neg Empty) in
    let n:=negate_susp (Sphere 0) (susp_neg Empty) in
    match k with AC=>sgop_s1 x y | BD=>sgop_s1 (n y) (j x)
    | BC=>sgop_s1 y x | AD=>sgop_s1 (j x) y end.
Definition packed_br_diagram `{Univalence} : br_diagram :=
  (br_label_functions; br_corner_square).

(** Fusion of the two successive side replacements in the upstream
    formula. This is a path of squares in the untruncated join. *)
Local Definition fuse_sides {X} {x y z t:X}
  {p p':x=y} {q q' q'':z=t} {r r':x=z} {s s' s'':y=t}
  (a:p=p') (b:q'=q'') (c:r=r') (d:s'=s'') (e:q=q') (f:s=s') (w:PathSquare p q r s)
  : sq_GGGG a b c d (sq_cGcG e f w) = sq_GGGG a (e@b) c (f@d) w.
Proof. destruct a,b,c,d,e,f. reflexivity. Defined.

Local Definition pinned_map {A B X Y:Type} (f:A->X) (g:B->Y)
  {a a':A} {b b':B} (s:Diamond a a' b b') : Diamond (f a) (f a') (g b) (g b').
Proof.
  refine (sq_GGGG _ _ _ _ _).
  2,4: apply ap.
  1,2,3,4: srapply (Join_rec_beta_jglue _ _ (fun u v=>jglue (f u) (g v))).
  refine (sq_cGcG _ _ _).
  1,2: exact (ap_V _ (jglue _ _)).
  exact (sq_ap (functor_join f g) s).
Defined.
Local Definition pinned_map_comparison {A B X Y:Type} (f:A->X) (g:B->Y)
  {a a':A} {b b':B} (s:Diamond a a' b b') : pinned_map f g s = diamond_map f g s
  := fuse_sides _ _ _ _ _ _ _.

Local Definition attach_rewrites {X Y:Type} {x x' u u':X} {y y' w w':Y}
  (p:x=u) (q:x'=u') (r:y=w) (s:y'=w') (v:Diamond x x' y y') : Diamond u u' w w'.
Proof. rewrite <- p, <- q, <- r, <- s. exact v. Defined.
Local Definition attach_comparison {X Y:Type} {x x' u u':X} {y y' w w':Y}
  (p:x=u) (q:x'=u') (r:y=w) (s:y'=w') (v:Diamond x x' y y')
  : attach_rewrites p q r s v = transport (@corner_diamond X Y)
      (path_prod' (path_prod' p q) (path_prod' r s)) v.
Proof. destruct p,q,r,s. reflexivity. Defined.

Section Upstream.
  Context `{Univalence}.
  Local Notation m := sgop_s1.
  Local Notation j := (conjugate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation n := (negate_susp (Sphere 0) (susp_neg Empty)).
  Local Definition detailed_square (a b c d:C) : corner_diamond (br_corners a b c d) :=
    attach_rewrites (lemma1 circle_imaginaroid a c)
      (lemma2 circle_imaginaroid associative_sgop_s1 a b c d)
      (lemma3 circle_imaginaroid b c) (lemma4 circle_imaginaroid associative_sgop_s1 a b c d)
      (pinned_map (fun u=>m a (m c (n u))) (fun v=>m c (m v b))
        (br_diamond (Sphere 0) (phase_parameter circle_imaginaroid a b c d))).

  Local Definition upstream_diagram : br_diagram := (br_label_functions; detailed_square).
  Definition evaluates_upstream (x y:J) :
    evaluate_join2 (data_of_diagram upstream_diagram) x y =
    @hspace_op (pjoin (psphere 1) (psphere 1)) quaternionic_join_product x y
    := idpath.

  Local Definition detailed_square_path (a b c d:C) :
    detailed_square a b c d = br_corner_square a b c d.
  Proof.
    unfold detailed_square.
    refine (attach_comparison _ _ _ _ _ @ _).
    exact (ap (transport (@corner_diamond C C) (BRMiddleDiamond.attach a b c d))
      (pinned_map_comparison (fun u=>m a (m c (n u))) (fun v=>m c (m v b))
        (br_diamond (Sphere 0) (phase_parameter circle_imaginaroid a b c d)))).
  Defined.
  Definition packed_diagram_upstream : upstream_diagram = packed_br_diagram.
  Proof.
    apply path_sigma' with 1. apply path_forall; intro a. apply path_forall; intro b.
    apply path_forall; intro c. apply path_forall; intro d. apply detailed_square_path.
  Defined.
  Definition br_diagram_computes (x y:J) :
    evaluate_join2 (data_of_diagram packed_br_diagram) x y =
    @hspace_op (pjoin (psphere 1) (psphere 1)) quaternionic_join_product x y :=
    ap (fun s=>evaluate_join2 (data_of_diagram s) x y) packed_diagram_upstream^
      @ evaluates_upstream x y.
End Upstream.
