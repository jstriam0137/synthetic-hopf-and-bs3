(** Descent of four-corner comparisons to the vertices of a product of
    joins. Each corner depends on two of the four circle coordinates.
    Its path space is a set, so a path between two corner values varies
    constantly in the other two coordinates. *)
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Truncations
  Homotopy.HSpaceS1 Homotopy.Join.Core Homotopy.Suspension Cubical.DPath Spaces.Spheres.
From Octonionic Require Import BRMiddleDiamond.
Local Open Scope path_scope.

Inductive br_corner := AC | BD | BC | AD.
Definition corner_component {X:Type} (k:br_corner) (u:four_corners X X) : X :=
  match k with AC=>fst (fst u) | BD=>snd (fst u) | BC=>fst (snd u) | AD=>snd (snd u) end.

Local Definition nested_fst {A B T:Type} (f:A->T) {u v:A*B} (p:u=v)
  : ap f (ap fst p) = ap (fun q=> f (fst q)) p.
Proof. destruct p. reflexivity. Defined.
Local Definition nested_snd {A B T:Type} (f:B->T) {u v:A*B} (p:u=v)
  : ap f (ap snd p) = ap (fun q=> f (snd q)) p.
Proof. destruct p. reflexivity. Defined.
Local Definition pair_paths_equal {A B:Type} {u v:A*B} (p q:u=v)
  (l:ap fst p=ap fst q) (r:ap snd p=ap snd q) : p=q
  := (eta_path_prod p)^ @ ap011 (path_prod u v) l r @ eta_path_prod q.
Local Definition four_paths_equal {X} {u v:four_corners X X} (p q:u=v)
  (h:forall k, ap (corner_component k) p=ap (corner_component k) q) : p=q.
Proof.
  refine (pair_paths_equal _ _ (pair_paths_equal _ _ _ _) (pair_paths_equal _ _ _ _)).
  - exact (nested_fst fst p @ h AC @ (nested_fst fst q)^).
  - exact (nested_fst snd p @ h BD @ (nested_fst snd q)^).
  - exact (nested_snd fst p @ h BC @ (nested_snd fst q)^).
  - exact (nested_snd snd p @ h AD @ (nested_snd snd q)^).
Defined.

Local Notation C := (Sphere 1).
Definition br_labels := br_corner * (C*C) -> C.
Definition labels_at (l:br_labels) (a b c d:C) : four_corners C C :=
  ((l (AC,(a,c)),l (BD,(b,d))),(l (BC,(b,c)),l (AD,(a,d)))).
Definition filled_labels (l:br_labels) := forall a b c d:C, corner_diamond (labels_at l a b c d).
Definition br_diagram := { l:br_labels & filled_labels l }.

Local Definition circle_to_set_constant {X:Type} `{IsHSet X}
  (f:C->X) : forall x:C, f North = f x.
Proof. refine (Sph1_ind (fun x=>f North=f x) 1 _). srapply dp_ishprop. Defined.
Local Definition spectator_paths {X:Type} `{IsHSet X} (f:C->C->X) (x y:C)
  : f North North=f x y :=
  circle_to_set_constant (fun t=>f t North) x @ circle_to_set_constant (f x) y.

Section Descent.
  Context `{Univalence} (l r:br_labels)
    (moves:forall a b c d:C, labels_at l a b c d=labels_at r a b c d).
  Local Definition descended (s:br_corner*(C*C)) : l s=r s.
  Proof.
    destruct s as [[| | |] [x y]].
    - exact (ap (corner_component AC) (moves x North y North)).
    - exact (ap (corner_component BD) (moves North x North y)).
    - exact (ap (corner_component BC) (moves North x y North)).
    - exact (ap (corner_component AD) (moves x North North y)).
  Defined.
  Definition descend_corners : l=r := path_forall _ _ descended.
  Local Definition evaluate_label_path {i t:br_labels} (p:i=t) (k:br_corner) (a b c d:C)
    : ap (corner_component k) (ap (fun w=>labels_at w a b c d) p)
      = match k as h return corner_component h (labels_at i a b c d)
          =corner_component h (labels_at t a b c d) with
        | AC=>apD10 p (AC,(a,c)) | BD=>apD10 p (BD,(b,d))
        | BC=>apD10 p (BC,(b,c)) | AD=>apD10 p (AD,(a,d)) end.
  Proof. destruct p,k; reflexivity. Defined.

  Definition descend_corners_beta (a b c d:C)
    : ap (fun w=>labels_at w a b c d) descend_corners = moves a b c d.
  Proof.
    apply four_paths_equal. intro k.
    refine (evaluate_label_path descend_corners k a b c d @ _).
    destruct k.
    - refine (apD10_path_forall l r descended (AC,(a,c)) @ _).
      exact (@spectator_paths (l (AC,(a,c))=r (AC,(a,c))) _
        (fun x y=>ap (corner_component AC) (moves a x c y)) b d).
    - refine (apD10_path_forall l r descended (BD,(b,d)) @ _).
      exact (@spectator_paths (l (BD,(b,d))=r (BD,(b,d))) _
        (fun x y=>ap (corner_component BD) (moves x b y d)) a c).
    - refine (apD10_path_forall l r descended (BC,(b,c)) @ _).
      exact (@spectator_paths (l (BC,(b,c))=r (BC,(b,c))) _
        (fun x y=>ap (corner_component BC) (moves x b c y)) a d).
    - refine (apD10_path_forall l r descended (AD,(a,d)) @ _).
      exact (@spectator_paths (l (AD,(a,d))=r (AD,(a,d))) _
        (fun x y=>ap (corner_component AD) (moves a x y d)) b c).
  Defined.
End Descent.

Local Definition transport_fill {l r:br_labels} (p:l=r) (v:filled_labels l) (a b c d:C)
  : transport filled_labels p v a b c d =
    transport corner_diamond (ap (fun w=>labels_at w a b c d) p) (v a b c d).
Proof. destruct p. reflexivity. Defined.

Definition descend_diagram `{Univalence} (l r:br_labels) (v:filled_labels l) (w:filled_labels r)
  (moves:forall a b c d:C, labels_at l a b c d=labels_at r a b c d)
  (cube:forall a b c d:C, transport corner_diamond (moves a b c d) (v a b c d) = w a b c d)
  : (l;v) = (r;w) :> br_diagram.
Proof.
  apply path_sigma' with (descend_corners l r moves).
  apply path_forall; intro a. apply path_forall; intro b.
  apply path_forall; intro c. apply path_forall; intro d.
  refine (transport_fill _ _ _ _ _ _ @ _).
  refine (ap (fun p=>transport corner_diamond p (v a b c d))
      (descend_corners_beta l r moves a b c d) @ cube a b c d).
Defined.
