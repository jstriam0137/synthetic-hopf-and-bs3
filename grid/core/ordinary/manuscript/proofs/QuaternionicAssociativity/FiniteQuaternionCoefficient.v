(** The associativity extension problem on S^3 has a single top cell.
    Extract its boundary using the universal property of the pointed sphere.
    Translation in an H-space removes the base value of an unpointed map. *)
From HoTT Require Import Basics Types Pointed Truncations.
From HoTT Require Import Homotopy.HSpace.Core Homotopy.Suspension Spaces.Spheres.
From HoTT Require Import Classes.interfaces.canonical_names.
Unset Allow StrictProp.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope trunc_scope.
Local Opaque pmap_from_psphere_iterated_loops.

Section SplitSphereMappingSpace.
  Context `{Funext} (Y : pType) (M : IsHSpace Y).
  Local Existing Instance M.
  Context (translations : forall y : Y, IsEquiv (hspace_op y)).

  Local Definition translation (y : Y) : Y <~> Y
    := Build_Equiv _ _ (hspace_op y) (translations y).

  Local Definition based_part (f : Sphere 3 -> Y) : psphere 3 ->* Y.
  Proof.
    refine (Build_pMap ((translation (f North))^-1 o f) _).
    exact (ap (translation (f North))^-1 (hspace_right_identity (f North))^
           @ eissect (translation (f North)) pt).
  Defined.

  Definition sphere3_coefficient (f : Sphere 3 -> Y) : iterated_loops 3 Y
    := pmap_from_psphere_iterated_loops 3 Y (based_part f).

  Definition sphere3_detect {f g : Sphere 3 -> Y}
    (v : f North = g North) (c : sphere3_coefficient f = sphere3_coefficient g)
    : f = g.
  Proof.
    assert (q : based_part f = based_part g).
    { apply (equiv_inj (pmap_from_psphere_iterated_loops 3 Y)). exact c. }
    apply path_forall. intro x.
    refine ((eisretr (translation (f North)) (f x))^ @ _).
    refine (_ @ eisretr (translation (g North)) (g x)).
    exact (ap011 (@hspace_op Y M) v (ap (fun h : psphere 3 ->* Y => h x) q)).
  Qed.
End SplitSphereMappingSpace.
Local Opaque sphere3_coefficient.

Section Associator.
  Context `{Univalence}.
  Local Notation Q := (psphere 3).
  Local Notation L3 := (iterated_loops 3 Q).
  Local Notation L6 := (iterated_loops 6 Q).
  Context (M : IsHSpace Q).
  Local Existing Instance M.
  Local Instance q_connected : IsConnected 0 Q
    := @is0connected_isconnected 0 Q (isconnected_sn 1).
  Local Definition coeff0 := sphere3_coefficient Q M
    (isequiv_hspace_left_op (A:=Q)).
  Local Definition coeff3 := sphere3_coefficient L3 ishspace_loops
    (fun p => isequiv_concat_l p _).
  Local Definition coeff6 := sphere3_coefficient L6 ishspace_loops
    (fun p => isequiv_concat_l p _).

  Definition quaternionic_top_coefficient (f : Q -> Q -> Q -> Q)
    : iterated_loops 9 Q
    := coeff6 (fun x => coeff3 (fun y => coeff0 (f x y))).

  Local Notation mul := (@hspace_op Q M).
  Local Definition right_associated (x y z : Q) := mul x (mul y z).
  Local Definition left_associated (x y z : Q) := mul (mul x y) z.

  Definition quaternionic_associator_boundary :=
    quaternionic_top_coefficient right_associated
    = quaternionic_top_coefficient left_associated.

  Definition boundary_of_quaternionic_associator (a : Associative mul)
    : quaternionic_associator_boundary.
  Proof.
    refine (ap quaternionic_top_coefficient
             (x:=right_associated) (y:=left_associated) _).
    funext x y z. apply a.
  Defined.

  Definition quaternionic_associator_of_boundary
    (c : quaternionic_associator_boundary) : Associative mul.
  Proof.
    pose (fx := fun x => coeff3 (fun y => coeff0 (right_associated x y))).
    pose (gx := fun x => coeff3 (fun y => coeff0 (left_associated x y))).
    assert (cx : fx = gx).
    { apply (sphere3_detect L6 ishspace_loops (fun p => isequiv_concat_l p _)).
      2: exact c.
      refine (ap coeff3 (x:=fun y => coeff0 (right_associated North y))
                        (y:=fun y => coeff0 (left_associated North y)) _).
      funext y. refine (ap coeff0 (x:=right_associated North y)
                                 (y:=left_associated North y) _). funext z.
      exact (hspace_left_identity _ @ (ap (fun t => mul t z) (hspace_left_identity y))^). }
    intros x.
    assert (cy : (fun y => coeff0 (right_associated x y))
                  = (fun y => coeff0 (left_associated x y))).
    { apply (sphere3_detect L3 ishspace_loops (fun p => isequiv_concat_l p _)).
      2: exact (ap10 cx x).
      refine (ap coeff0 (x:=right_associated x North)
                        (y:=left_associated x North) _). funext z.
      exact (ap (mul x) (hspace_left_identity z)
             @ (ap (fun t => mul t z) (hspace_right_identity x))^). }
    intro y.
    apply ap10.
    apply (sphere3_detect Q M (isequiv_hspace_left_op (A:=Q))).
    2: exact (ap10 cy y).
    exact (ap (mul x) (hspace_right_identity y) @ (hspace_right_identity _)^).
  Defined.
  Definition quaternionic_associator_defect : iterated_loops 9 Q :=
    (quaternionic_top_coefficient right_associated)^ @
     quaternionic_top_coefficient left_associated.

  Local Definition difference_null {A : Type} {x y : A} (p q : x = y)
    (h : p = q) : p^ @ q = idpath.
  Proof. destruct h. exact (concat_Vp p). Defined.

  Local Definition equal_of_difference_null {A : Type} {x y : A} (p q : x = y)
    (h : p^ @ q = idpath) : p = q.
  Proof.
    refine ((concat_p1 p)^ @ ap (concat p) h^ @ _).
    exact ((concat_pp_p p p^ q)^ @ whiskerR (concat_pV p) q @ concat_1p q).
  Defined.

  Definition quaternionic_defect_null_of_associator (a : Associative mul)
    : quaternionic_associator_defect = idpath :=
    difference_null _ _ (boundary_of_quaternionic_associator a).

  Definition quaternionic_associator_of_defect_null (h : quaternionic_associator_defect = idpath)
    : Associative mul :=
    quaternionic_associator_of_boundary (equal_of_difference_null _ _ h).
End Associator.
