From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Spaces Require Import Spheres.
From HoTT.Homotopy Require Import EMSpace HomotopyGroup PinSn.

Local Open Scope pointed_scope.

(** The standard rank-one torus source in the sphere model. *)
Definition torus_source@{u +} `{Univalence}
  : K(abgroup_Z, 2) <~>* pTr 2 (psphere@{u} 2).
Proof.
  refine (@pequiv_em_connected_truncated _ (pTr 2 (psphere 2)) 1
    (@isconnected_trunc (psphere 2) 1 2 (isconnected_sn 0))
    (istrunc_truncation _ _) o*E _).
  apply pequiv_em_group_iso.
  exact (grp_iso_compose (grp_iso_pi_Tr 1 (psphere 2)) (grp_iso_inverse pi2_s2)).
Defined.
