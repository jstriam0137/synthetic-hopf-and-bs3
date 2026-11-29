From HoTT Require Import Basics Types.
Local Open Scope path_scope.
Module InverseFoldAtPole.
Section Equivalences.
Context `{Funext}{A B:Type}(f g:A<~>B)(h:f==g).
Let p:f=g:=path_equiv (path_forall _ _ h).
Definition projection:ap equiv_fun p=path_forall _ _ h.
Proof.
 refine (_ @ eissect (equiv_path_equiv f g) _).
 exact (ap_compose (fun v:A<~>B=>(equiv_fun v;equiv_isequiv v)) pr1 p).
Defined.
Definition coordinate (x:A):ap (fun k:A<~>B=>k x) p=h x.
Proof.
 refine (_ @ (ap (fun z=>ap10 z x) projection @ apD10_path_forall _ _ _ x)).
 generalize p. intros q. destruct q. reflexivity.
Defined.
Definition inverting {u v:A<~>B}(q:u=v)(x:A):
 ap (fun e:A<~>B=>e^-1(u x)) q @ ap v^-1 (ap (fun e:A<~>B=>e x) q) @ eissect v x=eissect u x.
Proof. destruct q. cbn [ap]. apply concat_1p. Defined.
Definition at_point (x:A):
 ap (fun e:A<~>B=>e^-1(f x)) p @ ap g^-1 (h x) @ eissect g x=eissect f x.
Proof. rewrite <- coordinate. apply inverting. Defined.
End Equivalences.
End InverseFoldAtPole.
