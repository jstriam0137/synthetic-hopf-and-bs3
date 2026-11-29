From HoTT Require Import Basics Types HSet Pointed Truncations.
Require ChamberIntegral.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module TopKernelArithmetic.
Module K:=ChamberCollection.ChamberCollection.
Module W:=WeightFold.WeightFold.
Section Kernel.
Context `{Funext}(X:pType).
Local Notation A:=(K.S.weight X).
Local Notation add:=(K.plus X).
Local Notation neg:=(W.inverse X).
Definition times (n:nat)(a:A):A:=K.sumw X n (fun _=>a).
Definition plus n a b:times n (add a b)=add (times n a)(times n b):=W.split X n _ _.
Definition opp n a:times n(neg a)=neg(times n a).
Proof. induction n as [|n ih];[reflexivity|]. change(add (neg a)(times n(neg a))=neg(add a(times n a))).
 rewrite ih. symmetry. apply ChamberIntegral.ChamberIntegral.inv_plus.
Defined.
Definition sub (a b:A):add(add a b)(neg b)=a.
Proof. rewrite <-W.assoc,W.invr,W.unitr. reflexivity. Defined.
Definition kernel (a b:A)(h:times 4 a=times 3 b):
 {u:A & ((times 3 u=a)*(times 4 u=b))%type}.
Proof. exists(add b(neg a));split.
 - rewrite plus,opp,<-h. exact(sub a(times 3 a)).
 - rewrite plus,opp,h. exact(sub b(times 3 b)).
Defined.
End Kernel.
End TopKernelArithmetic.
