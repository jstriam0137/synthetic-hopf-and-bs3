(** ROUND84 / source-only: heterogeneous clutching, manuscript Section 2.
    The pairing and BOTH translation-equivalence proofs are explicit inputs.
    No unit, associativity, q, q-inverse, or connectedness is required.
    The family, its forward transport, raw pushout projection and total-join
    equivalence are constructed below. The geometric integer-flag pairing is
    NOT constructed by this file. The raw-to-family equivalence is presently
    unpointed; its comparison OVER the base is not asserted here. *)
From HoTT Require Import Basics Types Tactics.
Require Import HoTT.Colimits.Pushout.
Require Import HoTT.Homotopy.Suspension HoTT.Homotopy.Join.Core.
Require Import HoTT.HFiber.
Local Open Scope path_scope.
Set Universe Polymorphism.
Set Default Timeout 180.

Section HeterogeneousHopf824.
Context `{Univalence} (A B C : Type) (pairing : A -> B -> C).

(** This raw span and its forward projection use no translation inverse. *)
Definition hetero_span_left824 (ab : A * B) : B := snd ab.
Definition hetero_span_right824 (ab : A * B) : C := pairing (fst ab) (snd ab).
Definition hetero_raw_total824 : Type :=
  Pushout hetero_span_left824 hetero_span_right824.
Definition hetero_raw_north824 (b : B) : hetero_raw_total824 := pushl b.
Definition hetero_raw_south824 (c : C) : hetero_raw_total824 := pushr c.
Definition hetero_raw_glue824 (a : A) (b : B)
  : hetero_raw_north824 b = hetero_raw_south824 (pairing a b) := pglue (a,b).
Definition hetero_raw_projection824 : hetero_raw_total824 -> Susp A :=
  @Pushout_rec (A * B) B C hetero_span_left824 hetero_span_right824
    (Susp A) (fun _ : B => North) (fun _ : C => South)
    (fun ab : A * B => merid (fst ab)).
Definition hetero_raw_projection_north824 (b : B)
  : hetero_raw_projection824 (hetero_raw_north824 b) = North := 1.
Definition hetero_raw_projection_south824 (c : C)
  : hetero_raw_projection824 (hetero_raw_south824 c) = South := 1.
Definition hetero_raw_projection_glue824 (a : A) (b : B)
  : ap hetero_raw_projection824 (hetero_raw_glue824 a b) = merid a :=
  @Pushout_rec_beta_pglue (A * B) B C hetero_span_left824 hetero_span_right824
    (Susp A) (fun _ : B => North) (fun _ : C => South)
    (fun ab : A * B => merid (fst ab)) (a,b).

Context (left_equiv : forall a : A, IsEquiv (pairing a)).
Definition hetero_descent824 : poDescent (const_tt A) (const_tt A) :=
  @Build_poDescent A Unit Unit (const_tt A) (const_tt A)
    (Unit_ind B) (Unit_ind C)
    (fun a => Build_Equiv B C (pairing a) (left_equiv a)).
Definition hetero_family824 : Susp A -> Type := fam_podescent hetero_descent824.
Definition hetero_family_north824 : hetero_family824 North = B := 1.
Definition hetero_family_south824 : hetero_family824 South = C := 1.
Definition hetero_forward_transport824 (a : A) (b : B)
  : transport hetero_family824 (merid a) b = pairing a b :=
  transport_fam_podescent_pglue hetero_descent824 a b.
Definition hetero_family_projection824 : sig hetero_family824 -> Susp A := pr1.
Definition hetero_family_north_fiber824
  : B <~> hfiber hetero_family_projection824 North :=
  hfiber_fibration North hetero_family824.

(** The existing flattening theorem, followed by the THREE indicated span
    equivalences, not by an assumption identifying arbitrary pushouts. *)
Definition hetero_flatten824 : sig hetero_family824 <~> hetero_raw_total824.
Proof.
  refine (_ oE equiv_pod_flatten hetero_descent824).
  snapply equiv_pushout.
  - exact (equiv_sigma_prod0 A B).
  - exact (equiv_contr_sigma (Unit_ind B)).
  - exact (equiv_contr_sigma (Unit_ind C)).
  - intros [a b]; reflexivity.
  - intros [a b]; reflexivity.
Defined.

Context (right_equiv : forall b : B, IsEquiv (fun a => pairing a b)).
Definition hetero_sigma_shear824 : {a : A & B} <~> (B * C).
Proof.
  refine (equiv_sigma_prod0 B C oE _ oE equiv_sigma_symm0 A B).
  snapply equiv_functor_sigma_id.
  intro b.
  exact (Build_Equiv A C (fun a => pairing a b) (right_equiv b)).
Defined.
Definition hetero_shear824 : (A * B) <~> (B * C) :=
  hetero_sigma_shear824 oE (equiv_sigma_prod0 A B)^-1.
Definition hetero_shear_forward824 (a : A) (b : B)
  : hetero_shear824 (a,b) = (b,pairing a b) := 1.
Definition hetero_raw_total_join824 : hetero_raw_total824 <~> Join B C.
Proof.
  snapply equiv_pushout.
  - exact hetero_shear824.
  - exact (equiv_idmap B).
  - exact (equiv_idmap C).
  - intros [a b]; reflexivity.
  - intros [a b]; reflexivity.
Defined.
Definition hetero_family_total_join824 : sig hetero_family824 <~> Join B C :=
  hetero_raw_total_join824 oE hetero_flatten824.
End HeterogeneousHopf824.

(** Full signatures expose the remaining inputs; a small global axiom list
    cannot certify that an integer-flag multiplication has been supplied. *)
Check @hetero_raw_projection_glue824.
Check @hetero_forward_transport824.
Check @hetero_family_north_fiber824.
Check @hetero_flatten824.
Check @hetero_shear_forward824.
Check @hetero_family_total_join824.
Print Typing Flags.
Unset Default Timeout.
