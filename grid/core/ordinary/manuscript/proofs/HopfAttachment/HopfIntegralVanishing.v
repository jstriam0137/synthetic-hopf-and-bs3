(** The remaining positive degrees and reduced degree zero. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Spaces.Int Spaces.Nat.Core
  Homotopy.EMSpace Homotopy.HomotopyGroup Modalities.ReflectiveSubuniverse
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From HoTT.WildCat Require Import Core Equiv.
Require Import SyntheticHopf.Spheres.Hopf.
Require Import HopfAttachment.HopfAttachment HopfAttachment.HopfIntegralClasses HopfAttachment.HopfIntegralGroups.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section OtherDegrees.
  Context `{Univalence}.
  Definition sphere_class_loops (k n : nat) :
    reduced_integral_classes n (psphere@{Set} k) <~> Tr 0 (iterated_loops k K(abgroup_Z,n)) :=
    Trunc_functor_equiv 0 (sphere_map_as_loops k K(abgroup_Z,n)).

  Definition lower_both_indices (k n : nat) :
    reduced_integral_classes (S n) (psphere@{Set} (S k)) <~>
    reduced_integral_classes n (psphere@{Set} k) :=
    (sphere_class_loops k n)^-1%equiv oE
    Trunc_functor_equiv 0 ((emap (iterated_loops k) (pequiv_loops_em_em abgroup_Z n)^-1*)
      o*E unfold_iterated_loops' k K(abgroup_Z,S n)) oE
    sphere_class_loops (S k) (S n).

  Fixpoint loops_of_contraction (k : nat) (Y : pType) (c : Contr Y) :
    Contr (iterated_loops k Y) :=
    match k with
    | O => c
    | S l => @contr_paths_contr _ (loops_of_contraction l Y c) (point _) (point _)
    end.

  Definition positive_sphere_discrete (k : nat) :
    Contr (reduced_integral_classes 0 (psphere@{Set} (S k))).
  Proof.
    pose (shift := Trunc_functor_equiv 0 (unfold_iterated_loops' k K(abgroup_Z,0))
      oE sphere_class_loops (S k) 0).
    refine (@contr_equiv' _ _ shift^-1%equiv _).
    exact (@isconnected_contr (Tr 0) _ (loops_of_contraction k (loops K(abgroup_Z,0))
      (contr_inhabited_hprop _ idpath))).
  Defined.

  Fixpoint sphere_off_degree (k : nat) : forall n : nat, (k = n -> Empty) ->
    Contr (reduced_integral_classes n (psphere@{Set} k)).
  Proof.
    destruct k as [|k]; intros [|n] diff.
    - exact (Empty_rec (diff idpath)).
    - exact (@contr_equiv' _ _ (sphere_class_loops 0 (S n))^-1%equiv
        (is0connected_em (G:=abgroup_Z) n)).
    - exact (positive_sphere_discrete k).
    - exact (@contr_equiv' _ _ (lower_both_indices k n)^-1%equiv
        (sphere_off_degree k n (fun p => diff (ap S p)))).
  Defined.

  Definition lower_off_degree (n : nat) (t : IsTrunc 14 K(abgroup_Z,n)) (h : 8%nat = n -> Empty) :
    Contr (reduced_integral_classes n based_attachment) :=
    @contr_equiv' _ _ (Trunc_functor_equiv 0 (pointed_bottom_restriction K(abgroup_Z,n) t))^-1%equiv
      (sphere_off_degree 8 n h).

  Definition upper_off_degree (n : nat) (c : IsConnected (Tr 1) (psphere@{Set} 8 ->* K(abgroup_Z,n)))
    (h : 16%nat = n -> Empty) : Contr (reduced_integral_classes n based_attachment).
  Proof.
    pose (top := Trunc_functor_equiv 0 (repoint_suspension (psphere@{Set} 15) K(abgroup_Z,n))
      oE (@high_cone_classes H (Sphere@{Set} 15) pUnit (const_tt _) K(abgroup_Z,n) _)^-1%equiv
      oE @high_cone_classes H (Sphere@{Set} 15) (psphere@{Set} 8)
        octonionic_projection K(abgroup_Z,n) c).
    exact (@contr_equiv' _ _ top^-1%equiv (sphere_off_degree 16 n h)).
  Defined.

  Definition high_connected (k : nat) :
    IsConnected (Tr 1) (psphere@{Set} 8 ->* K(abgroup_Z,S (nat_add 9 k))) :=
    connected_sphere_maps 8 1 K(abgroup_Z,S (nat_add 9 k))
      (connected_iterated_loops 8 1 K(abgroup_Z,S (nat_add 9 k))
        (@isconnected_O_leq (Tr 9) (Tr (nat_add 9 k)) (@O_leq_Tr_leq (nat_add 9 k) 9 tt)
          _ (isconnected_em (G:=abgroup_Z) (nat_add 9 k)))).

  Definition all_off_degrees (n : nat) (not8 : 8%nat = n -> Empty) (not16 : 16%nat = n -> Empty) :
    Contr (reduced_integral_group n based_attachment).
  Proof.
    simple refine (@contr_equiv' _ _ (group_class_equiv n based_attachment)^-1%equiv _).
    do 10 (destruct n as [|n]; [exact (lower_off_degree _ _ not8)|]).
    exact (upper_off_degree _ (high_connected n) not16).
  Defined.

  Definition constant_on_attachment (Y : pType) (t : IsTrunc 7 Y) :
    [octonionic_attachment -> Y, fun _ => point Y] <~>* Y.
  Proof.
    pose (on_sphere := @equiv_const_isconnected_inO (Tr 7) _ (Sphere@{Set} 8)
      (isconnected_sn 6) Y t).
    refine ((Build_pEquiv' on_sphere idpath : Y <~>* [Sphere@{Set} 8 -> Y, fun _ => point Y])^-1* o*E _).
    exact (Build_pEquiv' (bottom_restriction Y (@istrunc_leq 7 14 tt _ t)) idpath).
  Defined.
  Definition degree0 :
    GroupIsomorphism (integral_group 0 based_attachment) abgroup_Z :=
    grp_iso_compose (grp_iso_inverse (equiv_g_pi_n_em abgroup_Z 0))
      (groupiso_pi_functor 0 (constant_on_attachment K(abgroup_Z,1) _)).

  Definition positive_off (k : nat) (not8 : 8%nat = S k -> Empty)
    (not16 : 16%nat = S k -> Empty) : Contr (integral_group (S k) based_attachment).
  Proof.
    destruct k as [|k].
    - pose (e := groupiso_pi_functor 0 (constant_on_attachment K(abgroup_Z,2) _)).
      refine (@contr_equiv' _ _ (Build_Equiv _ _ (grp_iso_inverse e) _) _).
      exact (@isconnected_paths H 0 K(abgroup_Z,2) (isconnected_em (G:=abgroup_Z) 1) (point _) (point _)).
    - pose (hc := @isconnected_O_leq (Tr 2) (Tr (S (S k)))
        (@O_leq_Tr_leq (S (S k)) 2 tt) _ (isconnected_em (G:=abgroup_Z) (S (S k)))).
      pose (e := forget_basepoint_group (S (S k)) based_attachment hc).
      exact (@contr_equiv' _ _ (Build_Equiv _ _ e _) (all_off_degrees _ not8 not16)).
  Defined.
End OtherDegrees.
