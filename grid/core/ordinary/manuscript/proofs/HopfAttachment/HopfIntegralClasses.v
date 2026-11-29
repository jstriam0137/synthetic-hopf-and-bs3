(** Integral classes using the ordinary cohomology representation by K(Z,n). *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Colimits.Pushout
  Homotopy.Suspension Modalities.ReflectiveSubuniverse
  Spaces.Int Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z Homotopy.EMSpace.
Require Import HopfAttachment.HopfAttachment.
Require Import SyntheticHopf.Spheres.Hopf.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Classes.
  Context `{Univalence}.
  Definition based_attachment : pType :=
    [octonionic_attachment, bottom8 (point (psphere@{Set} 8))].

  Definition reduced_integral_classes (n : nat) (X : pType) : Type :=
    Tr 0 (X ->* K(abgroup_Z, n)).

  Definition sphere_integral_representatives (n : nat) :
      (psphere@{Set} n ->* K(abgroup_Z, n)) <~> Int :=
    (pequiv_loops_em_g abgroup_Z n)^-1%equiv
      oE (pmap_from_psphere_iterated_loops n K(abgroup_Z, n)).

  Definition sphere_integral_classes (n : nat) :
    reduced_integral_classes n (psphere@{Set} n) <~> Int :=
    (equiv_tr 0 Int)^-1%equiv oE Trunc_functor_equiv 0 (sphere_integral_representatives n).

  Definition pointed_bottom_restriction (Z : pType) (t : IsTrunc 14 Z)
    : (based_attachment ->* Z) <~> (psphere@{Set} 8 ->* Z).
  Proof.
    refine (issig_pmap _ _ oE _ oE (issig_pmap _ _)^-1%equiv).
    exact (equiv_functor_sigma_pb (Q:= fun g => g (point (psphere@{Set} 8)) = point Z)
      (bottom_restriction Z t)).
  Defined.

  Definition lower_integral_classes : reduced_integral_classes 8 based_attachment <~> Int.
  Proof.
    refine (sphere_integral_classes 8 oE Trunc_functor_equiv 0 (pointed_bottom_restriction _ _)).
  Defined.

  Definition cone_fillings {A : Type} {B : pType} (f : A -> B) {Y : pType}
    (g : B ->* Y) := {h : Unit -> Y & forall a : A, h tt = g (f a)}.

  Definition based_cone_maps {A : Type} {B : pType} (f : A -> B) (Y : pType)
    : ([Pushout (const_tt A) f, pushr (point B)] ->* Y)
    <~> {g : B ->* Y & cone_fillings f g}.
  Proof.
    refine (_ oE equiv_functor_sigma_pb
      (Q:=fun d => snd d.1 (point B) = point Y)
      (equiv_pushout_unrec (const_tt A) f Y) oE
      (issig_pmap [Pushout (const_tt A) f, pushr (point B)] Y)^-1%equiv).
    srefine (equiv_adjointify _ _ _ _).
    - intros [[[h g] l] u]; exact (Build_pMap g u; (h; l)).
    - intros [[g u] [h l]]; exact (((h,g); l);u).
    - intros [[g u] [h l]]; reflexivity.
    - intros [[[h g] l] u]; reflexivity.
  Defined.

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

  Definition cone_truncations (n : trunc_index) {A : Type} {B : pType} (f : A -> B) (Y : pType)
    (c : IsConnected (Tr (trunc_S n)) (B ->* Y)) :
    Tr n ([Pushout (const_tt A) f, pushr (point B)] ->* Y)
      <~> Tr n {h : Unit -> Y & forall a : A, h tt = point Y} :=
    (connected_fiber_truncations n c (@pconst B Y) (cone_fillings f))^-1%equiv
      oE Trunc_functor_equiv n (based_cone_maps f Y).

  Definition high_cone_classes {A : Type} {B : pType} (f : A -> B) (Y : pType)
    (c : IsConnected (Tr 1) (B ->* Y)) :
    Tr 0 ([Pushout (const_tt A) f, pushr (point B)] ->* Y)
      <~> Tr 0 {h : Unit -> Y & forall a : A, h tt = point Y}.
  Proof.
    exact (cone_truncations 0 f Y c).
  Defined.

  Definition repoint_suspension (A Y : pType) :
    ([Susp A, South] ->* Y) <~> ([Susp A, North] ->* Y).
  Proof.
    refine (issig_pmap _ _ oE _ oE (issig_pmap _ _)^-1%equiv).
    exact (equiv_functor_sigma_id (fun g : Susp A -> Y =>
      equiv_concat_l (ap g (merid (point A))) (point Y))).
  Defined.

  Definition sphere_map_as_loops (n : nat) (Y : pType) :
    (psphere@{Set} n ->* Y) <~> iterated_loops n Y :=
    pmap_from_psphere_iterated_loops n Y.
  Local Opaque sphere_map_as_loops.

  Definition connected_sphere_maps (n : nat) (d : trunc_index) (Y : pType)
    (c : IsConnected (Tr d) (iterated_loops n Y)) :
    IsConnected (Tr d) (psphere@{Set} n ->* Y) :=
    @isconnected_equiv' (Tr d) (iterated_loops n Y) (psphere@{Set} n ->* Y)
      (sphere_map_as_loops n Y)^-1%equiv c.

  Fixpoint raise_connectivity (n : nat) (d : trunc_index) : trunc_index :=
    match n with O => d | S k => raise_connectivity k (trunc_S d) end.

  Fixpoint connected_iterated_loops (n : nat) (d : trunc_index) (Y : pType) :
    IsConnected (Tr (raise_connectivity n d)) Y ->
    IsConnected (Tr d) (iterated_loops n Y) :=
    match n with
    | O => fun c => c
    | S k => fun c => @isconnected_paths H d (iterated_loops k Y)
      (connected_iterated_loops k (trunc_S d) Y c) (point _) (point _)
    end.

  Definition connected_eight_sphere_maps (Y : pType) (c : IsConnected (Tr 15) Y) :
    IsConnected (Tr 1) (psphere@{Set} 8 ->* Y) :=
    connected_sphere_maps 8 1 Y
      (@isconnected_pred_add 4 1 (iterated_loops 8 Y) (connected_iterated_loops 8 7 Y c)).

  Definition high_bottom_connected :=
    connected_eight_sphere_maps K(abgroup_Z,16) (isconnected_em (G:=abgroup_Z) 15).

  Definition upper_integral_classes : reduced_integral_classes 16 based_attachment <~> Int.
  Proof.
    refine (sphere_integral_classes 16 oE
      Trunc_functor_equiv 0 (repoint_suspension (psphere@{Set} 15) K(abgroup_Z, 16)) oE _).
    refine ((@high_cone_classes (Sphere@{Set} 15) pUnit (const_tt _) K(abgroup_Z,16) _)^-1%equiv oE _).
    exact (@high_cone_classes (Sphere@{Set} 15) (psphere@{Set} 8)
      octonionic_projection K(abgroup_Z, 16) high_bottom_connected).
  Defined.

  Definition lower_one : reduced_integral_classes 8 based_attachment :=
    lower_integral_classes^-1 1%int.
  Definition upper_one : reduced_integral_classes 16 based_attachment :=
    upper_integral_classes^-1 1%int.
  Definition lower_one_coordinate : lower_integral_classes lower_one = 1%int :=
    eisretr lower_integral_classes _.
  Definition upper_one_coordinate : upper_integral_classes upper_one = 1%int :=
    eisretr upper_integral_classes _.
End Classes.
