From HoTT Require Import Basics Types Pointed.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Cofiber Suspension.
From HoTT.Spaces Require Import Spheres.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module CayleyPlane.
(** Collapsing the included base of an attaching map leaves the suspension
    of its domain. Pushout associativity implements these two collapses. *)
Section Quotient.
Context {A Y:Type}(f:A->Y).
Let collapsed:=Pushout (const_tt Y) (idmap:Y->Y).
Let collapse:collapsed <~> Unit :=
  (Build_Equiv _ _ (pushl' (const_tt Y) (idmap:Y->Y)) _)^-1%equiv.
Definition line_quotient : Cofiber (cofib f) <~> Susp A.
Proof.
  refine (_ oE (equiv_pushout_assoc (const_tt Y) (idmap:Y->Y) f (const_tt A))^-1 oE pushout_sym).
  apply (equiv_pushout (equiv_idmap A) collapse (equiv_idmap Unit)).
  - intros a. apply path_contr.
  - reflexivity.
Defined.

Definition pointed_quotient :
  [Cofiber (cofib f), cf_apex (cofib f)] <~>* [Susp A, North].
Proof.
  snapply Build_pEquiv'.
  - exact line_quotient.
  - change (pushl' (const_tt A) (const_tt A) (collapse (pushl tt)) = pushl tt).
    apply ap. apply path_contr.
Defined.
End Quotient.

Section OctonionicAttachment.
Context (projection:psphere 15 ->* psphere 8).
Definition plane : pType := [Cofiber projection, cofib projection (point (psphere 8))].
Definition line : psphere 8 ->* plane := Build_pMap (cofib projection) 1.
Definition attaching_cone (x:psphere 15) : line (projection x) = cf_apex projection :=
  cfglue projection x.
Definition quotient_by_line : [Cofiber line, cf_apex line] <~>* psphere 16 :=
  pointed_quotient projection.
End OctonionicAttachment.
End CayleyPlane.
