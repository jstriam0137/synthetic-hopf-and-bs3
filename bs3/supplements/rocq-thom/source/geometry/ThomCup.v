(** The cup product of relative representatives on a cofiber factors through
    restriction of the first representative to the bottom.  The proof uses
    the right-zero homotopy of the coefficient pairing on the cone point. *)
From HoTT Require Import Basics Types Pointed Colimits.Pushout.

Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition cone_pointed {A B : Type} (p : A -> B) : pType :=
  [Pushout (const_tt A) p, pushl tt].

Section Cup.
  Context {A B X : Type} {Y Z : pType} (p : A -> B).
  Context (m : X -> (Y ->* Z)).

  (** Relative cup action of a class represented on the bottom on a
      representative trivialized at the cone point. *)
  Definition cofiber_cup_action (a : B -> X) (u : cone_pointed p ->* Y)
    : cone_pointed p ->* Z.
  Proof.
    refine (Build_pMap (Pushout_rec Z (fun _ => point Z)
      (fun b => m (a b) (u (pushr b))) _) 1).
    intro x.
    exact ((point_eq (m (a (p x))))^ @ ap (m (a (p x)))
      ((point_eq u)^ @ ap u (pglue x))).
  Defined.

  Definition cofiber_cup (v : cone_pointed p -> X) (u : cone_pointed p ->* Y)
    : cone_pointed p ->* Z :=
    Build_pMap (fun t => m (v t) (u t))
      (ap (m (v (point (cone_pointed p)))) (point_eq u)
       @ point_eq (m (v (point (cone_pointed p))))).

  Local Definition cup_glue {D : Type} {s t : D} (q : s = t)
    (v : D -> X) (u : D -> Y) (z : u s = point Y)
    : ap (fun d => m (v d) (u d)) q
      = (ap (m (v s)) z @ point_eq (m (v s)))
        @ ((point_eq (m (v t)))^ @ ap (m (v t)) (z^ @ ap u q)).
  Proof.
    destruct q. cbn.
    rewrite concat_p1, ap_V.
    hott_simpl. rewrite ap_V, concat_pV. reflexivity.
  Defined.

  Definition cofiber_cup_restriction (v : cone_pointed p -> X)
    (u : cone_pointed p ->* Y)
    : cofiber_cup v u == cofiber_cup_action (v o pushr) u.
  Proof.
    snapply Pushout_ind.
    - intros []; exact (point_eq (cofiber_cup v u)).
    - intros b; reflexivity.
    - intro x. transport_paths FlFr.
      unfold cofiber_cup_action. cbn beta.
      rewrite Pushout_rec_beta_pglue.
      rewrite concat_p1.
      exact (cup_glue (pglue x) v u (point_eq u)).
  Defined.

  Definition cofiber_cup_restriction_pointed (v : cone_pointed p -> X)
    (u : cone_pointed p ->* Y)
    : cofiber_cup v u ==* cofiber_cup_action (v o pushr) u.
  Proof.
    srapply Build_pHomotopy.
    { exact (cofiber_cup_restriction v u). }
    symmetry. apply concat_p1.
  Defined.
End Cup.

Definition cofiber_thom_square {A B : Type} {Y Z : pType} (p : A -> B)
  (m : Y -> (Y ->* Z)) (u : cone_pointed p ->* Y)
  : cofiber_cup p m u u ==* cofiber_cup_action p m (u o pushr) u :=
  cofiber_cup_restriction_pointed p m u u.
