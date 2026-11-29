From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require ChamberCollection.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module ChamberCovers.
Module K:=ChamberCollection.ChamberCollection.
Module S:=K.S.
Section Lifts.
Context `{Funext} {F G:Type} `{DecidablePaths F} `{DecidablePaths G}
 (p:F->G)(pos:G->Bool)(X:pType)(r:G)(k:nat)(enum:Fin k<~>hfiber p r).
Local Notation W:=(S.weight X).
Definition lifts (i:Fin k):F:=(enum i).1.
Definition distinct (i j:Fin k):lifts i=lifts j-> i=j.
Proof.
 intro h. apply (equiv_inj enum). apply path_sigma_hprop. exact h.
Defined.
Definition copies (w:W): K.single pos X r w o p =
 K.stack (pos o p) X k lifts (fun _=>w) (fun _=>K.zero X).
Proof.
 apply path_forall;intro f. destruct (dec(p f=r)) as [h|h].
 - pose (i:=enum^-1 (f;h)). assert(a:lifts i=f) by exact(ap pr1 (eisretr enum (f;h))). rewrite <-a. apply path_forall;intro q.
   rewrite (K.inside _ _ _ _ _ _ distinct).
   unfold K.single,K.oriented,S.put. cbn beta. assert (m:p(lifts i)=r) by exact(enum i).2. rewrite m,S.test_self. reflexivity.
 - rewrite (K.outside _ _ _ _ _ _ _ (fun i b=>h ((ap p b)^ @ (enum i).2))).
   apply path_forall;intro q. unfold K.single,S.put. cbn beta.
   rewrite (K.test_other _ _ (fun b=>h b^)). reflexivity.
Defined.
End Lifts.
Section Push.
Context `{Funext} {F G:Type} `{DecidablePaths F} `{DecidablePaths G}
 (p:F->G)(pos:G->Bool)(X:pType)(T:Type)(realize:(F->S.weight X)->T)
 (root:F)(move:forall f w h,merely(realize(S.put (pos o p) X f w h)=realize(S.put (pos o p) X root w h))).
Definition restriction (r:G)(k:nat)(en:merely(Fin k<~>hfiber p r))(w:S.weight X):
 merely (realize(K.single pos X r w o p)=realize(K.single (pos o p) X root (K.sumw X k (fun _=>w)))).
Proof.
 strip_truncations. pose proof (K.collect (pos o p) X T realize root move k (lifts p r k en) (fun _=>w) (fun _=>K.zero X)) as h.
 strip_truncations. exact (tr (ap realize (copies p pos X r k en w) @ h)).
Defined.
End Push.
End ChamberCovers.
