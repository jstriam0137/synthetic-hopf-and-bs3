(** Brunerie's convention for the folded Whitehead product of the identities.
    On the edge of the join, the word is the second suspension unit followed
    by the first.  The path-coordinate model of the wedge fibre reverses
    its second coordinate, hence the inversion in [signed_unit_join]. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber Homotopy.Join.Core
  Homotopy.Wedge Homotopy.Suspension Spaces.Spheres Spaces.Nat.Core.
From JamesStage Require Import JoinConnectivity.
From WhiteheadCell Require Import WhiteheadFiber WhiteheadCommutator WhiteheadSphere.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Word.
  Context (A : pType).
  Local Notation T := (psusp A).
  Local Notation u := (loop_susp_unit A).
  Local Notation fold := (wedge_rec (@pmap_idmap T) (@pmap_idmap T)).
  Local Notation F := (fold o whitehead_join (X:=T) (Y:=T) (point T,point T)).

  Definition signed_unit_join : pjoin A A ->* pjoin (loops T) (loops T) :=
    Build_pMap (functor_join u (inverse o u)) (ap joinl (point_eq u)).

  Definition brunerie_word : pjoin A A ->* T :=
    Build_pMap (Join_rec (fun _ => point T) (fun _ => point T) (fun a b => u b @ u a)) 1.

  Definition signed_fold_word :
    (fold o* universal_whitehead) o* signed_unit_join ==* brunerie_word.
  Proof.
    snapply Build_pHomotopy.
    - snapply (Join_ind_FFlFr signed_unit_join F brunerie_word).
      1,2: reflexivity.
      intros a b. cbn beta. rewrite concat_1p, concat_p1.
      change (ap F (ap (functor_join u (inverse o u)) (jglue a b)) =
        ap (Join_rec (fun _ : A => point T) (fun _ : A => point T) (fun a b => u b @ u a)) (jglue a b)).
      rewrite functor_join_beta_jglue, Join_rec_beta_jglue.
      refine (whitehead_fold_edge (u a) (u b)^ @ _). rewrite inv_V.
      reflexivity.
    - cbn. rewrite !concat_p1.
      change (1 = ap F (ap joinl (point_eq u))). symmetry.
      refine ((ap_compose joinl F (point_eq u))^ @ _).
      apply ap_const.
  Defined.
End Word.

Section Critical.
  Context `{Univalence} (k : nat).
  Local Notation r := ((k+k.+2)%nat).
  Local Notation A := (psphere k.+1).
  Local Notation T := (psphere k.+2).

  Definition brunerie_sphere_lift : psphere (S r) ->* pfiber (wedge_incl T T) :=
    pointed_join_wedge_fiber o* (signed_unit_join A o* whitehead_sphere_join k).

  Definition brunerie_sphere_square : psphere (S r) ->* T :=
    brunerie_word A o* whitehead_sphere_join k.

  Definition brunerie_lift_boundary :
    (wedge_rec (@pmap_idmap T) (@pmap_idmap T) o* pfib (wedge_incl T T)) o* brunerie_sphere_lift
    ==* brunerie_sphere_square.
  Proof.
    unfold brunerie_sphere_lift, brunerie_sphere_square.
    refine (_ @* pmap_prewhisker _ (signed_fold_word A)).
    refine (_ @* (pmap_compose_assoc _ _ _)^*).
    refine (_ @* pmap_prewhisker _ (pmap_postwhisker _
              (@join_wedge_fiber_projection T T))).
    refine (pmap_compose_assoc _ _ _ @* _ @* (pmap_compose_assoc _ _ _)^*).
    exact (pmap_postwhisker _ (pmap_compose_assoc _ _ _)^*).
  Defined.

  Definition brunerie_lift_connected : IsConnMap (Tr r) brunerie_sphere_lift.
  Proof.
    set (u := loop_susp_unit A).
    set (iv := functor_join (idmap : loops T -> loops T) (inverse : loops T -> loops T)).
    assert (ci : IsConnMap (Tr r) (signed_unit_join A)).
    { apply (conn_map_homotopic _ (iv o functor_join u u)).
      - intro x. exact (functor_join_compose u u idmap inverse x)^.
      - refine (@conn_map_compose _ _ _ _ (functor_join u u) iv (join_sphere_unit_conn k) _).
    }
    exact (@conn_map_compose (Tr r) _ _ _ (signed_unit_join A o whitehead_sphere_join k)
      (@pointed_join_wedge_fiber T T)
      (@conn_map_compose (Tr r) _ _ _ (whitehead_sphere_join k) (signed_unit_join A)
         (@conn_map_isequiv (Tr r) _ _ _ (@pointed_isequiv _ _ (whitehead_sphere_join k))) ci)
      (@conn_map_isequiv (Tr r) _ _ _ (@pointed_isequiv _ _ (@pointed_join_wedge_fiber T T)))).
  Defined.
End Critical.
