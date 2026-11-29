From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import HSpace.
From HoTT.Spaces Require Import Spheres.
Require HopfStage OctonionicHopf.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDHopfFromAgreement.
Local Notation A:=(psphere@{Set} 3).
Local Notation mul:=(@hspace_op A HopfStage.sphere3_hspace).
Section Construction.
Context `{Univalence} {B:pType} (e:A <~>* loops B).
Definition preserves_product:=forall x y:A,e (mul x y)=e x @ e y.

Definition associator (p:preserves_product):Associative mul.
Proof.
  intros x y z. apply (equiv_inj (pointed_equiv_equiv e)).
  exact (p x (mul y z) @ whiskerL (e x) (p y z) @ concat_p_pp (e x) (e y) (e z)
    @ (p (mul x y) z @ whiskerR (p x y) (e z))^).
Defined.

(** The equality in the package records which Hopf construction gives
    its projection. The fiber equivalence refers to that same map. *)
Definition package:=
  {p:preserves_product & {a:Associative mul & {f:psphere@{Set} 15 ->* psphere@{Set} 8 &
    (f=OctonionicHopf.OctonionicHopf.projection e HopfStage.sphere3_hspace p a)
    * (pfiber f <~>* psphere@{Set} 7)}}}%type.
Definition build (p:preserves_product)(a:Associative mul):package:=
  (p; a; OctonionicHopf.OctonionicHopf.projection e HopfStage.sphere3_hspace p a;
     (1,OctonionicHopf.OctonionicHopf.fiber e HopfStage.sphere3_hspace p a)).
Definition from_mere_associativity (p:preserves_product)(h:merely (Associative mul)):merely package:=
  Trunc_functor (-1) (build p) h.
Definition from_comparison (p:preserves_product):package:=build p (associator p).
End Construction.
End CDHopfFromAgreement.
