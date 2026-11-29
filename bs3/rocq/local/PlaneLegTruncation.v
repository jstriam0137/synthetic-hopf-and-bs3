From HoTT Require Import Basics Types Truncations HFiber.
Local Open Scope path_scope.

(** A geometric leg factors through the map on total spaces induced by
    its map on marks and the equivalences on its fibers. *)
Module PlaneLegTruncation.
Section Marks.
Context {B K L:Type}(X A:B->Type)(Y:K->Type)
  (b:forall t,A t->K)(e:forall t a,X t<~>Y (b t a))(p:sig Y<~>L).
Let mark:={w:sig X & A w.1}.
Local Definition swap:mark<~>{a:sig A & X a.1}.
Proof.
 refine (equiv_adjointify (fun w:mark=>((w.1.1;w.2);w.1.2))
   (fun w:{a:sig A & X a.1}=>((w.1.1;w.2);w.1.2)) _ _).
 - intros [[t a] x]. reflexivity.
 - intros [[t x] a]. reflexivity.
Defined.
Let base (a:sig A):=b a.1 a.2.
Let total:({a:sig A & X a.1})->sig Y:=functor_sigma base (fun a=>e a.1 a.2).
Definition bounded (h:IsTruncMap 1 base):
 IsTruncMap 1 (fun w:mark=>p (b w.1.1 w.2;e w.1.1 w.2 w.1.2)).
Proof.
 refine (@istruncmap_compose 1 _ _ _ swap (p o total) _ _).
 - refine (@istruncmap_compose 1 _ _ _ total p _ _).
   + intro y. apply istrunc_contr.
   + refine (@istruncmap_functor_sigma 1 _ _ _ _ _ _ h _).
     intros [t a] y. apply istrunc_contr.
 - intro y. apply istrunc_contr.
Defined.
End Marks.
End PlaneLegTruncation.
