Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group Subgroup.
Require BinaryRotationKernel AxialAbelianization.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module TwoElementCharacter.
Module X:=AxialAbelianization.AxialAbelianization.
Module C:=X.C.
Module R:=C.R.
Section Two.
Context (G:Group)(i:G<~>Bool).
Let z:=i^-1 (negb (i mon_unit)).
Local Definition ne:z<>mon_unit.
Proof. intro p. exact (not_fixed_negb _ ((eisretr i _)^ @ ap i p)). Defined.
Local Definition alternatives:=BinaryRotationKernel.exhaust_two i z mon_unit ne.
Local Definition zz:z*z=mon_unit.
Proof. destruct (alternatives (z*z)) as [p|p];[contradiction (ne ((@grp_cancelL1 G z z)^-1 p))|exact p]. Defined.
Let s:=C.from_sign z zz.
Local Definition bool_inv (x:G):Bool:=match alternatives x with inl _=>false | inr _=>true end.
Definition sign_isomorphism:GroupIsomorphism G R.sign_group.
Proof.
 apply grp_iso_inverse. refine (Build_GroupIsomorphism _ _ s _).
 refine (isequiv_adjointify s bool_inv _ _).
 - intro x. unfold bool_inv. destruct (alternatives x) as [p|p];exact p^.
 - intros [|]; unfold bool_inv; destruct (alternatives _) as [p|p]; try reflexivity.
   + contradiction (ne p^).
   + contradiction (ne p).
Defined.
End Two.
Section Detect.
Context `{Funext} (h:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 R.sign_group)
 (onto:forall b,merely(hfiber h b))(turn:h X.a=true).
Definition axis_character:forall g,h g=R.axial_character g.
Proof.
 pose proof (onto false) as u. strip_truncations. destruct u as [g p].
 assert (op:h X.u=false).
 { destruct (dec (h X.u=true)) as [q|q].
   - pose (k:=@grp_homo_const BinaryOctahedral.BinaryOctahedral.q16 R.sign_group).
     pose (same:=X.on_generators h k turn q).
     contradiction (false_ne_true (p^ @ ap (fun j:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 R.sign_group=>j g) same)).
   - destruct (h X.u);[contradiction (q idpath)|reflexivity]. }
 pose (eqv:=X.on_generators h R.axial_character turn op).
 exact (fun g=>ap (fun j:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 R.sign_group=>j g) eqv).
Defined.
End Detect.
End TwoElementCharacter.
