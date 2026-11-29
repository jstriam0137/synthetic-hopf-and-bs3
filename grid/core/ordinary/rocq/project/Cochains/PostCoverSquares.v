(** Explicit coefficient squares avoid re-expanding the height-17 action
    merely to recognize its already checked restriction equations. *)
From HoTT Require Import Basics Types Limits.Pullback.
From SyntheticHopf Require Import Cochains.SectionRestriction Cochains.SectionPost
  Cochains.RegionCovers Cochains.RestrictionCoherence Cochains.SuspensionMeridians.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Opaque post17.

Definition naturality_conjugation {I A : Type} {f g : I -> A}
  (h : forall i, f i = g i) {i j : I} (p : i = j)
  : (h i)^ @ ap f p @ h j = ap g p.
Proof. destruct p. hott_simpl. Defined.

Definition path_pullback_square {A B C : Type} (i : A -> C) (j : B -> C)
  {a a' : A} {b b' : B} (p : a = a') (q : b = b')
  (m : i a = j b) (m' : i a' = j b')
  (square : m @ ap j q = ap i p @ m')
  : (a;b;m) = (a';b';m') :> Pullback i j.
Proof.
  destruct p,q. apply (path_sigma' _ 1), (path_sigma' _ 1).
  exact ((concat_p1 m)^ @ square @ concat_1p m').
Defined.

Definition coefficient_square_pasting {A : Type} {a b c d e f : A}
  (p : a = b) (q : c = d) (l : b = e) (r : d = f)
  (top : a = c) (bottom : e = f) (pl : a = e) (qr : c = f)
  (cl : p @ l = pl) (cr : q @ r = qr)
  (square : pl^ @ top @ qr = bottom)
  : ((p^ @ top) @ (q^)^) @ r = l @ bottom.
Proof.
  destruct cl, cr. destruct p, q, l, r. cbn in *.
  hott_simpl.
Defined.

Section Covers.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    {X Y : Type0} (f : X -> Y).
  Local Notation Reg := (DecidableRegion le).
  Local Notation sec A U := (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank A U : Type0).
  Local Definition post (U : Reg) : sec X U -> sec Y U :=
    post17 pr le weak rank (region_member U) f.
  Local Definition resX {U V : Reg} (j : region_inclusion U V) : sec X V -> sec X U :=
    restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X j.
  Local Definition resY {U V : Reg} (j : region_inclusion U V) : sec Y V -> sec Y U :=
    restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank Y j.
  Local Notation rp A := (restriction_path@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank A).
  Local Notation sq A := (cover_square@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank A).

  Definition coefficient_restriction {U V : Reg} (j : region_inclusion U V)
    (s : sec X V) : post U (resX j s) = resY j (post V s) :=
    post_restrict17 pr le weak rank j f s.

  Definition coefficient_restriction_path {U V : Reg}
    (j k : region_inclusion U V) (s : sec X V)
    : (coefficient_restriction j s)^ @ ap (post U) (rp X j k s)
        @ coefficient_restriction k s = rp Y j k (post V s).
  Proof.
    unfold restriction_path.
    refine (ap (fun q => (coefficient_restriction j s)^ @ q @ coefficient_restriction k s)
      (ap_compose (fun i => resX i s) (post U) (path_predicate_inclusion j k))^ @ _).
    exact (naturality_conjugation (fun i => coefficient_restriction i s)
      (path_predicate_inclusion j k)).
  Defined.

  Definition coefficient_restriction_compose {U V W : Reg}
    (j : region_inclusion U V) (k : region_inclusion V W) (s : sec X W)
    : coefficient_restriction j (resX k s) @ ap (resY j) (coefficient_restriction k s)
      = coefficient_restriction (fun p u => k p (j p u)) s.
  Proof. reflexivity. Defined.

  Definition coefficient_cover_map {U : Reg} (W : BinaryRegionCover U) :
    Pullback (resX (cover_il W)) (resX (cover_ir W)) ->
    Pullback (resY (cover_il W)) (resY (cover_ir W)) :=
    functor_pullback (resX (cover_il W)) (resX (cover_ir W))
      (resY (cover_il W)) (resY (cover_ir W))
      (post (cover_overlap W)) (post (cover_left W)) (post (cover_right W))
      (fun s => (coefficient_restriction (cover_il W) s)^)
      (fun s => (coefficient_restriction (cover_ir W) s)^).

  Definition coefficient_cover_natural {U : Reg} (W : BinaryRegionCover U) (s : sec X U)
    : coefficient_cover_map W (pullback_corec (sq X W) s)
      = pullback_corec (sq Y W) (post U s).
  Proof.
    apply (path_pullback_square (resY (cover_il W)) (resY (cover_ir W))
      (coefficient_restriction (cover_lu W) s)
      (coefficient_restriction (cover_ru W) s)).
    cbn [coefficient_cover_map functor_pullback functor_sigma pullback_corec pr1 pr2].
    exact (coefficient_square_pasting
      (coefficient_restriction (cover_il W) (resX (cover_lu W) s))
      (coefficient_restriction (cover_ir W) (resX (cover_ru W) s))
      (ap (resY (cover_il W)) (coefficient_restriction (cover_lu W) s))
      (ap (resY (cover_ir W)) (coefficient_restriction (cover_ru W) s))
      (ap (post (cover_overlap W)) (sq X W s)) (sq Y W (post U s))
      (coefficient_restriction (fun p u => cover_lu W p (cover_il W p u)) s)
      (coefficient_restriction (fun p u => cover_ru W p (cover_ir W p u)) s)
      (coefficient_restriction_compose (cover_il W) (cover_lu W) s)
      (coefficient_restriction_compose (cover_ir W) (cover_ru W) s)
      (coefficient_restriction_path
        (fun p u => cover_lu W p (cover_il W p u))
        (fun p u => cover_ru W p (cover_ir W p u)) s)).
  Defined.
End Covers.

