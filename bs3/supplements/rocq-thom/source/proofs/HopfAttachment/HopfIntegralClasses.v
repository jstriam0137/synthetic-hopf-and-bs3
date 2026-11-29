(** Integral classes using the ordinary cohomology representation by K(Z,n). *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Colimits.Pushout
  Homotopy.Suspension Modalities.ReflectiveSubuniverse
  Spaces.Int Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z Homotopy.EMSpace.
Require Import HopfAttachment.HopfAttachment.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Classes.
  Context `{Univalence}.
  Definition reduced_integral_classes (n : nat) (X : pType) : Type :=
    Tr 0 (X ->* K(abgroup_Z, n)).

  Definition sphere_integral_representatives (n : nat) :
      (psphere@{Set} n ->* K(abgroup_Z, n)) <~> Int :=
    (pequiv_loops_em_g abgroup_Z n)^-1%equiv
      oE (pmap_from_psphere_iterated_loops n K(abgroup_Z, n)).

  Definition sphere_integral_classes (n : nat) :
    reduced_integral_classes n (psphere@{Set} n) <~> Int :=
    (equiv_tr 0 Int)^-1%equiv oE Trunc_functor_equiv 0 (sphere_integral_representatives n).

  Definition connected_fiber_truncations (n : trunc_index) {G : Type}
    (s : IsConnected (Tr (trunc_S n)) G) (g : G)
    (Q : G -> Type) : Tr n (Q g) <~> Tr n {b : G & Q b}.
  Proof.
    refine (_ oE Trunc_functor_equiv n (equiv_contr_sigma (fun _ : Unit => Q g))^-1%equiv).
    pose (k := functor_sigma (P:=fun _ : Unit => Q g) (Q:=Q) (unit_name g)
      (fun _ => idmap)).
    assert (ck : IsConnMap (Tr n) k).
    { exact (@conn_map_functor_sigma (Tr n) Unit G (fun _ => Q g) Q (unit_name g)
        (fun _ => idmap) (fun _ => @conn_map_isequiv (Tr n) _ _ idmap _)
        (@conn_point_incl _ n G g s)). }
    exact (Build_Equiv _ _ (Trunc_functor n k) (@O_inverts_conn_map (Tr n) _ _ k ck)).
  Defined.

End Classes.
