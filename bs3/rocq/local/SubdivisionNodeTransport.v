From HoTT Require Import Basics Types Truncations Colimits.Coeq.
Require Import EquatorSignChange.
Require CapAnchorMonodromy.
Local Open Scope path_scope.
Module SubdivisionNodeTransport.
Module N:=CapAnchorMonodromy.CapAnchorMonodromy.
Section Subdivision.
Context {D:Type}{V E C:D->Type}(f g:forall d,E d->V d)
 (sub:forall d,Coeq (f d) (g d)<~>C d).
Let ang:=fun (s:D)(v:V s)=>sub s (coeq v).

Definition along {s t:D}(p:s=t)(v:V s):
 transport_map (fun z=>sub z) p (coeq v) @ ap (sub t) (transport_graph f g p (coeq v)) =
 N.moving ang p v.
Proof. destruct p. reflexivity. Defined.
Definition at_vertex {s:D}(p:s=s)(v:V s):subdivision_flip f g sub s p (coeq v)=N.moving ang p v:=
 along p v.
End Subdivision.
End SubdivisionNodeTransport.
