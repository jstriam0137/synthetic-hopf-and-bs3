From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require IncidenceFans.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module PolygonSectorRays.
Section Sector.
Context {D:Type}(n:Bool).
Local Notation incl := (functor_join (fun _:Unit=>n) (idmap:D->D)).
Local Notation ray := (@IncidenceFans.IncidenceFans.ray D).
Local Notation ok := (@IncidenceFans.IncidenceFans.member D n).
Local Notation spoke := (@IncidenceFans.IncidenceFans.spoke D n).
Definition point (c:Bool+D) : Join Unit D :=
 match c with inl _=>joinl tt | inr d=>joinr d end.
Definition small_radius (c:Bool+D):joinl tt=point c.
Proof. destruct c as [b|v]; [exact 1|exact (jglue tt v)]. Defined.
Definition included (c:Bool+D)(w:ok c):incl (point c)=ray c.
Proof. destruct c as [b|d]; [exact (ap joinl w)|reflexivity]. Defined.
Definition aligns (c:Bool+D)(w:ok c):
 ap incl (small_radius c) @ included c w = spoke c w.
Proof.
 destruct c as [b|d]. 1: apply concat_1p.
 refine (concat_p1 _ @ functor_join_beta_jglue (fun _:Unit=>n) (idmap:D->D) tt d).
Defined.
Local Definition union_square {Y:Type}{o' a b x y:Y}(u:o'=a)(v:o'=b)
 (f:a=x)(g:b=y)(s:x=y)(w:(u @ f) @ s=v @ g):
 (u^ @ v) @ g=f @ s.
Proof. destruct u,v,f,g. exact w^. Defined.
Definition edge_beta `{Funext} (c d:Bool+D)(r:ok c)(s:ok d)(e:ray c=ray d)
 (ok_edge:spoke c r @ e=spoke d s)(lift:point c=point d):
 ap incl lift @ included d s = included c r @ e.
Proof.
 assert (co:Contr (Join Unit D)) by exact _.
 assert (h:lift=(small_radius c)^ @ small_radius d) by apply path_ishprop.
 refine (whiskerR (ap (ap incl) h @ ap_pp incl _ _ @ (ap_V incl _ @@ 1)) _ @ _).
 apply union_square. exact (whiskerR (aligns c r) _ @ ok_edge @ (aligns d s)^).
Defined.
End Sector.
End PolygonSectorRays.
