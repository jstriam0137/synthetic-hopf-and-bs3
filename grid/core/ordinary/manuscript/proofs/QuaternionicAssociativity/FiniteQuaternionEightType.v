(** The quaternionic operation is associative on its eighth Postnikov
    section. The ninth coefficient is the first one this argument can see.
    The three unit faces alone suffice after passing to the 8-type. *)
From HoTT Require Import Basics Types Pointed Truncations
  Homotopy.HSpace.Core Homotopy.Suspension Spaces.Spheres.
From HoTT Require Import Classes.interfaces.canonical_names.
Require Import QuaternionicAssociativity.FiniteQuaternionCoefficient.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope trunc_scope.
Local Opaque sphere3_coefficient.

Section EightType.
  Context `{Univalence}.
  Local Notation S := (psphere 3).
  Local Notation Y := (pTr 8 S).

  Definition quaternion_truncated_product (M:IsHSpace S) (x y:Y) : Y :=
    Trunc_rec (fun a:S => Trunc_rec (fun b:S => tr (@hspace_op S M a b)) y) x.

  Definition quaternion_truncated_hspace (M:IsHSpace S) : IsHSpace Y.
  Proof.
    refine (@Build_IsHSpace Y (quaternion_truncated_product M) _ _).
    - refine (Trunc_ind _ _). intro y. exact (ap tr (@hspace_left_identity S M y)).
    - refine (Trunc_ind _ _). intro x. exact (ap tr (@hspace_right_identity S M x)).
  Defined.

  Local Instance connected_sphere3 : IsConnected 0 S :=
    @is0connected_isconnected 0 S (isconnected_sn 1).

  Section Faces.
    Context (M:IsHSpace S).
    Local Existing Instance quaternion_truncated_hspace.
    Local Notation L3 := (iterated_loops 3 Y).
    Local Notation L6 := (iterated_loops 6 Y).
    Local Definition coeff0 := sphere3_coefficient Y (quaternion_truncated_hspace M)
      (@isequiv_hspace_left_op _ Y (quaternion_truncated_hspace M)
        (isconnected_trunc 0 8)).
    Local Definition coeff3 := sphere3_coefficient L3 ishspace_loops
      (fun p=>isequiv_concat_l p _).

    Definition eight_type_detect (f g:S->S->S->Y)
      (l:forall y z,f North y z=g North y z) (m:forall x z,f x North z=g x North z)
      (r:forall x y,f x y North=g x y North) : forall x y z, f x y z=g x y z.
    Proof.
      assert (h : (fun x=>coeff3 (fun y=>coeff0 (f x y))) =
                  (fun x=>coeff3 (fun y=>coeff0 (g x y)))).
      { apply (sphere3_detect L6 ishspace_loops (fun p=>isequiv_concat_l p _)).
        - apply (ap coeff3). apply path_forall. intro y. apply (ap coeff0).
          exact (path_forall _ _ (l y)).
        - assert (c:Contr (iterated_loops 9 Y)).
          { exact (equiv_istrunc_contr_iterated_loops 9 Y _ (point Y)). }
          apply path_contr. }
      intro x.
      assert (k:(fun y=>coeff0 (f x y))=(fun y=>coeff0 (g x y))).
      { apply (sphere3_detect L3 ishspace_loops (fun p=>isequiv_concat_l p _)).
        - apply (ap coeff0). exact (path_forall _ _ (m x)).
        - exact (ap10 h x). }
      intros y z. refine (ap10 _ z).
      apply (sphere3_detect Y (quaternion_truncated_hspace M)
        (@isequiv_hspace_left_op _ Y (quaternion_truncated_hspace M) (isconnected_trunc 0 8))).
      - exact (r x y).
      - exact (ap10 k y).
    Defined.
  End Faces.

  Definition eight_type_associative (M:IsHSpace S) : Associative (quaternion_truncated_product M).
  Proof.
    refine (Trunc_ind _ _). intro x. refine (Trunc_ind _ _). intro y.
    refine (Trunc_ind _ _). intro z.
    set (op:= @hspace_op S M).
    refine (eight_type_detect M (fun a b c=>tr (op a (op b c)))
        (fun a b c=>tr (op (op a b) c)) _ _ _ x y z).
    - intros b c. apply ap.
      exact (@hspace_left_identity S M _ @ (ap (fun u=>op u c) (@hspace_left_identity S M b))^).
    - intros a c. apply ap.
      exact (ap (op a) (@hspace_left_identity S M c)
              @ (ap (fun u=>op u c) (@hspace_right_identity S M a))^).
    - intros a b. apply ap.
      exact (ap (op a) (@hspace_right_identity S M b) @ (@hspace_right_identity S M _)^).
  Defined.

  Definition eight_type_associative_on_generators (M : IsHSpace S) (x y z : S)
    : tr (n:=8) (@hspace_op S M x (@hspace_op S M y z))
      = tr (n:=8) (@hspace_op S M (@hspace_op S M x y) z) :=
    eight_type_associative M (tr x) (tr y) (tr z).
End EightType.
