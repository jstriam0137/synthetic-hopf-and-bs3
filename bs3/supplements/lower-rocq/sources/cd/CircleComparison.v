(** Unital operations on the circle give the same clutching family. *)
From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Cubical Require Import DPath.
From HoTT.Homotopy Require Import HSpace HSpaceS1 Hopf Join Suspension.
From HoTT.Spaces Require Import Spheres.
From LowerCD Require Import LowerCayleyDickson.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section CircleOperations.
  Context `{Univalence}.
  Context (m : IsHSpace (psphere 1)).

  Let mul := @hspace_op _ m.
  Local Definition coherent_circle :=
    @iscohhspace_hspace (psphere 1) m (@isequiv_hspace_left_op _ _ m _).
  Let right := @hspace_right_identity _ (@ishspace_cohhspace _ coherent_circle).
  Let left := @hspace_left_identity _ m.
  Local Definition center_comparison :
    left North @ (leftidentity_s1 North)^ = right North @ (rightidentity_s1 North)^.
  Proof.
    refine (whiskerR (@iscoherent _ _ (iscoherent_cohhspace _ coherent_circle)) _ @ _).
    reflexivity.
  Defined.

  Local Definition origin_comparison (y : Sphere 1) :
    mul North y = sgop_s1 North y := left y @ (leftidentity_s1 y)^.
  Local Definition axis_comparison (x : Sphere 1) :
    mul x North = sgop_s1 x North := right x @ (rightidentity_s1 x)^.

  Definition circle_operation_homotopy (x y : Sphere 1) : mul x y = sgop_s1 x y.
  Proof.
    revert x; srapply Sph1_ind.
    - exact (origin_comparison y).
    - revert y; srapply Sph1_ind.
      + change (DPath (fun x => mul x North = sgop_s1 x North)
                  (merid North @ (merid South)^) (origin_comparison North) (origin_comparison North)).
        assert (q : origin_comparison North = axis_comparison North) by exact center_comparison.
        rewrite q. exact (apD axis_comparison _).
      + srapply dp_ishprop.
  Defined.
End CircleOperations.

Definition doubled_circle_agrees `{Univalence} :
  @hspace_op _ doubled_circle = sgop_s1.
Proof. funext x y; exact (circle_operation_homotopy doubled_circle x y). Defined.

Definition hopf_family_from_equal_operations `{Univalence} (A : pType)
  (m n : IsHSpace A)
  (em : forall x, IsEquiv (@hspace_op _ m x))
  (en : forall x, IsEquiv (@hspace_op _ n x))
  (p : @hspace_op _ m = @hspace_op _ n) :
  @hopf_construction _ A m em = @hopf_construction _ A n en.
Proof.
  destruct m as [mu l r], n as [nu l' r']. cbn in p; destruct p.
  assert (q : em = en) by apply path_ishprop.
  destruct q; reflexivity.
Defined.

Definition standard_circle_family `{Univalence} : pFam (psphere 2) :=
  @hopf_construction _ (psphere 1) hspace_s1 (@isequiv_hspace_left_op _ _ hspace_s1 _).

Definition doubled_circle_hopf_family_agrees `{Univalence} :
  circle_family = standard_circle_family :=
  hopf_family_from_equal_operations (psphere 1) doubled_circle hspace_s1 _ _ doubled_circle_agrees.

(** Use the same pointed total-space identification to compare the advertised
    sphere maps, including their point-preservation paths. *)
Definition hopf_projection_at_coordinates `{Univalence} (A Y : pType)
  (coordinates : pjoin A A <~>* Y) (m : IsHSpace A)
  (l : forall x, IsEquiv (@hspace_op _ m x))
  (r : forall y, IsEquiv (fun x => @hspace_op _ m x y)) : Y ->* psusp A.
Proof.
  refine (_ o* (coordinates o*E @pequiv_hopf_total_join _ A m l r)^-1*).
  exact (@Build_pMap (psigma (@hopf_construction _ A m l)) (psusp A) pr1 1).
Defined.

Definition hopf_projections_from_equal_operations `{Univalence} (A Y : pType)
  (c : pjoin A A <~>* Y) (m n : IsHSpace A)
  (lm : forall x, IsEquiv (@hspace_op _ m x)) (ln : forall x, IsEquiv (@hspace_op _ n x))
  (rm : forall y, IsEquiv (fun x => @hspace_op _ m x y))
  (rn : forall y, IsEquiv (fun x => @hspace_op _ n x y))
  (p : @hspace_op _ m = @hspace_op _ n) :
  hopf_projection_at_coordinates A Y c m lm rm = hopf_projection_at_coordinates A Y c n ln rn.
Proof.
  destruct m as [mu l r], n as [nu l' r']. cbn in p; destruct p.
  assert (q : lm = ln) by apply path_ishprop. destruct q.
  assert (q : rm = rn) by apply path_ishprop. destruct q; reflexivity.
Defined.

Definition standard_circle_projection `{Univalence} : psphere 3 ->* psphere 2 :=
  hopf_projection_at_coordinates (psphere 1) (psphere 3) circle_join_sphere hspace_s1
    (@isequiv_hspace_left_op _ _ hspace_s1 _) (@isequiv_hspace_right_op _ _ hspace_s1 _).

Definition doubled_circle_projection_agrees `{Univalence} :
  circle_projection = standard_circle_projection :=
  hopf_projections_from_equal_operations (psphere 1) (psphere 3) circle_join_sphere
    doubled_circle hspace_s1 _ _ _ _ doubled_circle_agrees.
