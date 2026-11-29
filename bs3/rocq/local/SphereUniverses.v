From HoTT Require Import Basics Types Pointed.
From HoTT.Colimits Require Import Pushout.
From HoTT.Spaces Require Import Spheres.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SphereUniverses.

(** Both presentations of the zero-sphere map to the same two-element
    type.  Suspension then carries each pointed comparison to the next
    pair of sphere presentations, preserving the north pole. *)
Definition resize@{u v +} (n:nat) : psphere@{u} n <~>* psphere@{v} n.
Proof.
  induction n as [|n smaller].
  - exact (pequiv_S0_Bool^-1* o*E pequiv_S0_Bool).
  - snapply Build_pEquiv'.
    + exact (equiv_pushout smaller (equiv_idmap Unit) (equiv_idmap Unit)
        (fun _=>1) (fun _=>1)).
    + reflexivity.
Defined.

Definition three@{u +} : psphere@{Set} 3 <~>* psphere@{u} 3 := resize 3.
Definition in_base_universe@{u v +} {B:pType@{u}}
  (w:loops B <~>* psphere@{v} 3) : loops B <~>* psphere@{u} 3 :=
  resize 3 o*E w.
End SphereUniverses.
