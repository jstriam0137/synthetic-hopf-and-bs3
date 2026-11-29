From HoTT Require Import Basics Types Truncations.
Require CapAnchorMonodromy.
Local Open Scope path_scope.
Module CommonAntipodalNode.
Module N:=CapAnchorMonodromy.CapAnchorMonodromy.
Section Nodes.
Context {D L:Type}(labels:D->L)(V X:L->Type)(draw:forall l,V l->X l)
 (Z:D->Type)(under:forall d,Z d->V(labels d)).
Let points:=fun d z=>draw _ (under d z).
Context {i j:D}(q:i=j)(p:labels i=labels j)(agreement:ap labels q=p).
Definition correction (A:L->Type)(u:A(labels i)):
 transport A p u=transport (fun d=>A(labels d)) q u:=
 ap (fun s=>transport A s u) agreement^ @ (transport_compose A labels q u)^.
Definition common (z:Z i):transport X p (points i z)=draw _ (transport V p (under i z)):=
 N.moving draw p (under i z).
Definition index (z:Z i):transport V p (under i z)=under j (transport Z q z):=
 correction V (under i z) @ N.moving under q z.
Definition coherent (z:Z i):
 correction X (points i z) @ N.moving points q z =
 common z @ ap (draw _) (index z).
Proof. unfold common,index,correction. destruct agreement,q. reflexivity. Defined.
End Nodes.
End CommonAntipodalNode.
