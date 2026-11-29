(** The pushout projection in the integer-flag manuscript and the clutching
    family agree over the suspension.  This includes their path constructors. *)
From HoTT Require Import Basics Types Tactics HFiber.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Suspension Join.Core.
From OctonionicHopf Require Import AlternateHeterogeneousHopf824.
Local Open Scope path_scope.
Set Universe Polymorphism.

Section HeterogeneousProjection.
Context `{Univalence} (A B C : Type) (pairing : A -> B -> C)
  (left_equiv : forall a, IsEquiv (pairing a)).
Local Notation descent := (hetero_descent824 A B C pairing left_equiv).
Local Notation flat := (equiv_pod_flatten descent).
Local Notation proj := (hetero_raw_projection824 A B C pairing).

Definition hetero_flatten_reindex :
  Pushout (fun u : {a : A & B} => (tt; u.2) : {z : Unit & Unit_ind B z})
    (fun u : {a : A & B} => (tt; pairing u.1 u.2) : {z : Unit & Unit_ind C z})
    <~> hetero_raw_total824 A B C pairing.
Proof.
  snapply equiv_pushout.
  - exact (equiv_sigma_prod0 A B).
  - exact (equiv_contr_sigma (Unit_ind B)).
  - exact (equiv_contr_sigma (Unit_ind C)).
  - intros [a b]; reflexivity.
  - intros [a b]; reflexivity.
Defined.

Definition hetero_reindex_meridian (a : A) (b : B) :
  ap proj (ap hetero_flatten_reindex (pglue (a;b))) = merid a.
Proof.
  refine (ap (ap proj) (@equiv_pushout_pglue _ _ _
    (fun u : {a : A & B} => (tt; u.2) : {z : Unit & Unit_ind B z})
    (fun u : {a : A & B} => (tt; pairing u.1 u.2) : {z : Unit & Unit_ind C z})
    _ _ _ (hetero_span_left824 A B) (hetero_span_right824 A B C pairing)
    (equiv_sigma_prod0 A B) (equiv_contr_sigma (Unit_ind B))
    (equiv_contr_sigma (Unit_ind C)) (fun u => 1) (fun u => 1) (a;b)) @ _).
  refine (ap (ap proj) (concat_p1 _ @ concat_1p _) @ _).
  apply hetero_raw_projection_glue824.
Defined.

Definition hetero_unflatten_meridian (a : A) (b : B) :
  ap pr1 (ap flat^-1 (pglue (a;b))) = merid a.
Proof.
  refine (ap (ap pr1) (@Pushout_rec_beta_pglue _ _ _
    (fun u : {a : A & B} => (tt; u.2) : {z : Unit & Unit_ind B z})
    (fun u : {a : A & B} => (tt; pairing u.1 u.2) : {z : Unit & Unit_ind C z})
    (sig (hetero_family824 A B C pairing left_equiv))
    (fun z => (pushl z.1; z.2)) (fun z => (pushr z.1; z.2))
    (fun u => @flatten_pod_glue H _ _ _ _ _ descent u.1 u.2 (pairing u.1 u.2) 1)
    (a;b)) @ _).
  exact (@ap_pr1_path_sigma (Susp A) (hetero_family824 A B C pairing left_equiv)
    (@exist (Susp A) (hetero_family824 A B C pairing left_equiv) North b)
    (@exist (Susp A) (hetero_family824 A B C pairing left_equiv) South (pairing a b))
    (merid a)
    (hetero_forward_transport824 A B C pairing left_equiv a b @ 1)).
Defined.

Definition hetero_flatten_square :
  forall t, proj (hetero_flatten_reindex t) = (flat^-1 t).1.
Proof.
  srapply Pushout_ind.
  1, 2: intros [[] y]; reflexivity.
  intros [a b].
  rewrite (transport_paths_FlFr (f:=fun w => proj (hetero_flatten_reindex w))
              (g:=fun w => (flat^-1 w).1)).
  apply moveR_Vp_p_inv; apply equiv_p1_1q.
  rewrite (ap_compose hetero_flatten_reindex proj), (ap_compose flat^-1 pr1).
  exact (hetero_reindex_meridian a b @ (hetero_unflatten_meridian a b)^).
Defined.

Definition hetero_flatten_over_base (u : sig (hetero_family824 A B C pairing left_equiv)) :
  proj (hetero_flatten824 A B C pairing left_equiv u) = u.1 :=
  hetero_flatten_square (flat u) @ ap pr1 (eissect flat u).

Definition hetero_raw_fiber (x : Susp A) :
  hetero_family824 A B C pairing left_equiv x <~> hfiber proj x :=
  @equiv_functor_hfiber _ _ _ _ pr1 proj
    (hetero_flatten824 A B C pairing left_equiv) (equiv_idmap (Susp A))
    (fun u => (hetero_flatten_over_base u)^) x
    oE hfiber_fibration x (hetero_family824 A B C pairing left_equiv).
End HeterogeneousProjection.
