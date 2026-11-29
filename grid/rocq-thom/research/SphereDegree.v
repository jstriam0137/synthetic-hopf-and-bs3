(** A degree isomorphism from the universal integral sphere classes. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Spaces.Int
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z
  Homotopy.HomotopyGroup Homotopy.EMSpace.
From HopfResearch Require Import IntegralCup.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Degree.
  Context `{Univalence}.
  Local Notation ZK n := K(abgroup_Z, n).

  Definition sphere_class_universal (k : nat)
    : IsEquiv (fun c : ZK (S k) ->* ZK (S k) => c o* sphere_class k) :=
    isequiv_homotopic (sphere_class_restriction k (ZK (S k)) _)
      (sphere_class_restriction_beta k (ZK (S k)) _).

  Definition sphere_class_truncation (k : nat) : pTr (S k) (psphere (S k)) <~>* ZK (S k).
  Proof.
    pose (a := sphere_class k).
    pose (f := pTr_rec (S k) a).
    pose (r := sphere_class_restriction k (pTr (S k) (psphere (S k))) _).
    pose (g := r^-1 ptr).
    assert (b : g o* a = ptr).
    { exact ((sphere_class_restriction_beta k _ _ _)^ @ eisretr r ptr). }
    assert (fg : f o* g = pmap_idmap).
    { apply (equiv_inj (Build_Equiv _ _ (fun c => c o* a) (sphere_class_universal k))).
      exact (path_pforall (pmap_compose_assoc f g a) @ ap (fun h => f o* h) b
        @ pTr_rec_beta_path (S k) a @ (path_pforall (pmap_postcompose_idmap a))^). }
    assert (gf : g o* f = pmap_idmap).
    { apply (equiv_inj (@pequiv_ptr_rec _ (S k) (psphere (S k)) (pTr (S k) (psphere (S k))) _)).
      exact (path_pforall (pmap_compose_assoc g f ptr) @ ap (fun h => g o* h) (pTr_rec_beta_path _ a)
        @ b @ (path_pforall (pmap_postcompose_idmap ptr))^). }
    refine (Build_pEquiv f _). exact (isequiv_adjointify f g (phomotopy_path fg) (phomotopy_path gf)).
  Defined.

  Definition sphere_class_connected (k : nat) : IsConnMap (Tr (S k)) (sphere_class k).
  Proof.
    refine (conn_map_homotopic (Tr (S k)) _ _ (phomotopy_path (pTr_rec_beta_path _ (sphere_class k))) _).
    exact (@conn_map_compose (Tr (S k)) _ _ _ (@ptr (S k) (psphere (S k)))
      (sphere_class_truncation k) _ (@conn_map_isequiv (Tr (S k)) _ _ (sphere_class_truncation k) _)).
  Defined.

  Context (k : nat).
  Local Notation d := (S k).
  Local Notation SK := (psphere@{Set} d).

  Definition sphere_degree : GroupIsomorphism (Pi d SK) abgroup_Z :=
    grp_iso_compose (grp_iso_inverse (equiv_g_pi_n_em abgroup_Z k))
      (grp_iso_compose (groupiso_pi_functor k (sphere_class_truncation k)) (grp_iso_pi_Tr k SK)).

  Definition sphere_generator : Pi d SK := grp_iso_inverse sphere_degree 1%int.

  Definition sphere_degree_decomposition (x : Pi d SK) :
    grp_pow sphere_generator (sphere_degree x) = x.
  Proof.
    refine ((grp_pow_natural (grp_iso_inverse sphere_degree) _ 1%int)^ @ _).
    refine (ap (grp_iso_inverse sphere_degree) (abgroup_Z_ab_mul _ _ @ int_mul_1_r _) @ _).
    exact (eissect sphere_degree x).
  Defined.
End Degree.
