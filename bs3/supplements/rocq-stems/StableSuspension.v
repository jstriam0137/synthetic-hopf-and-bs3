From HoTT Require Import Basics Types Pointed Truncations Spaces.Int Spaces.Spheres
  Spaces.Nat.Core Homotopy.HomotopyGroup Homotopy.Hopf Homotopy.HSpace Algebra.Groups.Group.
From HoTT.WildCat Require Import Core Equiv.
From HopfResearch Require Import SuspensionKernel BrunerieTheorem.

Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope wc_iso_scope.

Local Definition grp_pow_one {G : Group} (x : G) : grp_pow x 1%int = x.
Proof.
  exact (grp_pow_succ 0%int x @ grp_unit_r x).
Defined.

(** For stem s and k further suspensions, n = k + s + 2. *)
Local Definition stable_index (s k t : nat) :
  ((nat_to_trunc_index k).-2 +2+ nat_to_trunc_index (t+s).+2)%trunc =
  (nat_to_trunc_index (k+s) +2+ nat_to_trunc_index t)%trunc.
Proof.
  induction k as [|k IH].
  - rewrite (trunc_index_add_comm (nat_to_trunc_index (0+s)) (nat_to_trunc_index t)).
    induction t as [|t IHt].
    + reflexivity.
    + exact (ap trunc_S IHt).
  - exact (ap trunc_S IH).
Defined.

Section Suspension.
  Context `{Univalence}.

  Definition stable_suspension (s k : nat) :
    GroupIsomorphism (Pi ((k+s)+s).+2 (psphere (k+s).+2))
                     (Pi ((k+s)+s).+3 (psphere (k+s).+3)).
  Proof.
    refine ((groupiso_pi_loops ((k+s)+s).+1 (psphere (k+s).+3))^-1$ $oE _).
    snapply (grp_iso_pi_connmap _ (loop_susp_unit (psphere (k+s).+2))).
    apply (isconnmap_pred_add k.-2).
    rewrite stable_index.
    exact (@conn_map_loop_susp_unit _ (k+s)%nat (psphere (k+s).+2) (isconnected_sn (k+s)%nat)).
  Defined.

  Definition stable_suspension_map (s k : nat) (x : Pi ((k+s)+s).+2 (psphere (k+s).+2)) :
    stable_suspension s k x =
    (pi_loops ((k+s)+s).+2 (psphere (k+s).+3))^-1*
      (fmap (pPi ((k+s)+s).+2) (loop_susp_unit (psphere (k+s).+2)) x)
    := idpath.

  (** Iteration from the start of the stable range. *)
  Definition stabilize (s k : nat) :
    GroupIsomorphism (Pi (s+s).+2 (psphere s.+2))
                     (Pi ((k+s)+s).+2 (psphere (k+s).+2)).
  Proof.
    induction k as [|k IH].
    - exact grp_iso_id.
    - exact (grp_iso_compose (stable_suspension s k) IH).
  Defined.

  Definition stabilize_step (s k : nat) (x : Pi (s+s).+2 (psphere s.+2)) :
    stabilize s (S k) x = stable_suspension s k (stabilize s k x) := idpath.

  (** For an H-space sphere of dimension d = k + 2, the suspension at
      degree 2d − 1 is already an isomorphism. Only the proof of
      invertibility needs reindexing. Keep the forward map unchanged. *)
  Definition critical_hspace (k : nat) (m : IsHSpace (psphere k.+2)) :
    GroupIsomorphism (Pi (k+k.+2).+1 (psphere k.+2)) (Pi (k+k.+2).+2 (psphere k.+3)).
  Proof.
    refine ((groupiso_pi_loops (k+k.+2) (psphere k.+3))^-1$ $oE _).
    refine (Build_GroupIsomorphism _ _ (fmap (Pi (k+k.+2).+1) (loop_susp_unit (psphere k.+2))) _).
    rewrite nat_add_succ_r.
    exact (@isequiv_Pi_connected_hspace _ k.+1 (psphere k.+2) (isconnected_sn k) m).
  Defined.

  Definition critical_hspace_map (k : nat) (m : IsHSpace (psphere k.+2))
    (x : Pi (k+k.+2).+1 (psphere k.+2)) :
    critical_hspace k m x = critical_suspension k x := idpath.

  (** The square lies in the suspension kernel on every sphere of
      dimension at least two. Injectivity suffices to kill it already
      on the original H-space sphere. *)
  Definition whitehead_killed (k : nat) :
    critical_suspension k (whitehead_square_class k) = point _.
  Proof.
    refine ((brunerie_suspension_kernel k (whitehead_square_class k))^-1 _).
    exact (tr (1%int; grp_pow_one (whitehead_square_class k))).
  Defined.

  Definition whitehead_hspace_null (k : nat) (m : IsHSpace (psphere k.+2)) :
    whitehead_square_class k = point _.
  Proof.
    refine (equiv_inj (critical_hspace k m) _).
    exact (critical_hspace_map k m (whitehead_square_class k)
      @ whitehead_killed k @ (grp_homo_unit (critical_hspace k m))^).
  Defined.
End Suspension.
