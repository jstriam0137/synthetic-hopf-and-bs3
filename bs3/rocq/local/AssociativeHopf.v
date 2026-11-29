From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy Require Import HSpace Hopf Suspension.
From HoTT.Spaces Require Import Spheres.
Require Import HopfStage HopfObstruction.

Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Section AssociativeHopf.
  Context `{Univalence} (A : pType) `{IsHSpace A}.

  (** A frame identifies the standard pointed fiber with the fiber pointed
      at any chosen element. *)
  Local Definition Frames (U : Type) := forall x : U, A <~>* [U, x].

  (** Ordinary homotopies suffice for comparing frames. At each x the
      first frame transports the H-space structure to [P b, x], where
      homotopies of pointed maps can be made pointed. *)
  Local Definition frame_transport {B : Type} (P : B -> Type) {b c : B}
    (p : b = c) (v : Frames (P b)) (w : Frames (P c))
    (natural : forall x z, transport P p (v x z) = w (transport P p x) z)
    : transport (fun y => Frames (P y)) p v = w.
  Proof.
    destruct p. apply path_forall. intro x. apply path_pequiv.
    apply (@hspace_phomotopy_from_homotopy _ _ _
             (ishspace_equiv_hspace (v x)^-1*)).
    exact (natural x).
  Defined.

  Context `{forall a : A, IsEquiv (a *.)}.
  Context (assoc : Associative (@hspace_op A _)).

  Local Definition translation_frames : Frames A :=
    fun x => pequiv_hspace_left_op x.

  Definition associative_hopf_charts (b : psusp A) :
    forall x : hopf_construction A b, [hopf_construction A b, x] <~>* A.
  Proof.
    assert (frames : forall y : psusp A, Frames (hopf_construction A y)).
    { snapply Susp_ind.
      1,2: exact translation_frames.
      intro a.
      apply (frame_transport (hopf_construction A)).
      intros x z.
      change (transport (hopf_construction A) (merid a) (x * z) =
                transport (hopf_construction A) (merid a) x * z).
      rewrite !transport_hopf_construction.
      exact (assoc a x z). }
    exact (fun x => (frames b x)^-1*).
  Defined.
End AssociativeHopf.

Definition associative_quaternionic_charts `{Univalence}
  (assoc : Associative (@hspace_op (psphere 3) sphere3_hspace))
  (b : psphere 4) (x : quaternionic_hopf b) :
  [quaternionic_hopf b, x] <~>* psphere 3 :=
  associative_hopf_charts (psphere 3) assoc b x.

(** Conversely, even an arbitrary choice of pointed charts forces the
    original multiplication to be homotopy associative.  The north and
    south charts may initially differ.  Naturality across the meridian
    of the unit identifies them, and the other meridians then determine
    every chart from the chart at the unit. *)
Section ChartsToAssociativity.
  Context `{Univalence} (A : pType) `{IsHSpace A}
          `{forall a : A, IsEquiv (a *.)}.
  Let P := hopf_construction A.
  Context (charts : forall b (x : P b), [P b,x] <~>* A).

  Local Definition frame (b : psusp A) (x : P b) : A <~> P b :=
    (charts b x)^-1%equiv.

  Local Definition frame_along {b c : psusp A} (p : b = c) (x : P b) (u : A)
    : transport P p (frame b x u) = frame c (transport P p x) u.
  Proof. destruct p. reflexivity. Defined.

  Local Definition meridian_frame (z x u : A)
    : z * frame North x u = frame South (z * x) u.
  Proof.
    pose proof (frame_along (merid z) x u) as h.
    unfold P in h. rewrite !transport_hopf_construction in h. exact h.
  Defined.

  Local Definition pole_frames_agree (x u : A) :
    frame North x u = frame South x u :=
    (left_identity _)^ @ meridian_frame pt x u @
    ap (fun y => frame South y u) (left_identity x).

  Local Definition south_from_unit (x u : A) :
    x * frame North pt u = frame South x u :=
    meridian_frame x pt u @ ap (fun y => frame South y u) (right_identity x).

  Definition associativity_from_hopf_charts : Associative (@hspace_op A _).
  Proof.
    intros z x.
    apply (equiv_ind (frame North pt)). intro u.
    refine (ap (fun v => z * v) (south_from_unit x u @ (pole_frames_agree x u)^) @ _).
    exact (meridian_frame z x u @ (south_from_unit (z * x) u)^).
  Defined.
End ChartsToAssociativity.

(** These implications concern specified witnesses, before any
    propositional or set truncation of the obstruction. *)
Definition quaternionic_associativity_iff_obstruction_vanishes `{Univalence} :
  Associative (@hspace_op (psphere 3) sphere3_hspace) <->
    (hopf_chart_obstruction = point (iterated_loops 9 (psphere 3))).
Proof.
  split.
  - intro assoc.
    exact (fst hopf_charts_iff_obstruction_vanishes (associative_quaternionic_charts assoc)).
  - intro vanishes.
    exact (associativity_from_hopf_charts (psphere 3)
      (snd hopf_charts_iff_obstruction_vanishes vanishes)).
Defined.
