From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require SharedAngularCode.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module AngularCodeAnchor.
Local Notation ray := IncidenceFans.IncidenceFans.ray.
Section Forward.
Context {V E W K D:Type}(l r:E->V)(s t:K->W)(edges:E<~>K)(nodes:V<~>W)
 (p:forall e,nodes(l e)=s(edges e))(q:forall e,nodes(r e)=t(edges e)).
Local Notation ix := (functor_coeq edges nodes p q).
Context (f:Coeq l r->Join Bool D)(g:Coeq s t->Join Bool D)(h:g o ix==f)
 (c:SharedAngularCode.SharedAngularCode.code l r f).
Local Notation pushed := (SharedAngularCode.SharedAngularCode.forward l r s t edges nodes p q f g h c).
Definition tag (v:V):(pushed (nodes v)).1=(c v).1 := ap (fun x=>(c x).1) (eissect nodes v).
Local Definition slide {u v:V}(w:u=v):
 (((ap (g o coeq) (ap nodes w))^ @ h (coeq u)) @ (c u).2) @
  ap ray (ap (fun x=>(c x).1) w) = h (coeq v) @ (c v).2.
Proof. destruct w. exact (concat_p1 _ @ whiskerR (concat_1p _) _). Defined.
Definition computes (v:V):
 (pushed (nodes v)).2 @ ap ray (tag v) = h (coeq v) @ (c v).2.
Proof. unfold SharedAngularCode.SharedAngularCode.forward,tag. rewrite (eisadj nodes v). apply slide. Defined.
End Forward.
End AngularCodeAnchor.
