(** Projecting the coefficient action to height ten commutes with
    postcomposition, preserving equality of complete cochains. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction Cochains.SectionPost.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Section Projection.
  Context `{Funext}.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rk : C -> nat)
    (U : C -> Type0) (X Y : Type0) (f : X -> Y).
  Local Notation sec A := (cochain17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rk U A).
  Local Notation project s := (s.1.1.1.1.1.1.1).
  Local Notation post := (post17 pr le weak rk U f).
  Local Notation action := (post10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rk U f).
  Definition coefficient_projection10 (s : sec X) : action (project s) = project (post s) := idpath.
  Definition coefficient_equality10 (s : sec X) (t : sec Y) (h : post s = t) :
    action (project s) = project t := coefficient_projection10 s @ ap (fun z : sec Y => project z) h.
End Projection.
