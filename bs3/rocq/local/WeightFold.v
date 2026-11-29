From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require ChamberCollection.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module WeightFold.
Module K:=ChamberCollection.ChamberCollection.
Module S:=K.S.
Section Sum.
Context `{Funext}(X:pType).
Local Notation W:=(S.weight X).
Local Notation z:=(K.zero X).
Local Notation plus:=(K.plus X).
Local Notation sigma:=(K.sumw X).
Definition inverse(a:W):W:=fun q=>(a q)^.
Definition unitl (a:W):plus z a=a:=path_forall _ _ (fun q=>concat_1p(a q)).
Definition unitr (a:W):plus a z=a:=path_forall _ _ (fun q=>concat_p1(a q)).
Definition invr (a:W):plus a (inverse a)=z:=path_forall _ _ (fun q=>concat_pV(a q)).
Definition comm (a b:W):plus a b=plus b a:=path_forall _ _ (fun q=>eckmann_hilton _ _).
Definition assoc (a b c:W):plus a(plus b c)=plus(plus a b)c:=path_forall _ _ (fun q=>concat_p_pp _ _ _).
Definition medial (a b c d:W):plus (plus a b)(plus c d)=plus (plus a c)(plus b d).
Proof. rewrite <- !assoc. apply ap. rewrite assoc,(comm b c),<-assoc. reflexivity. Defined.
Definition split k (a b:Fin k->W):sigma k (fun i=>plus(a i)(b i))=plus (sigma k a)(sigma k b).
Proof. revert a b. induction k as [|k ih];intros a b;[reflexivity|]. cbn. rewrite ih. apply medial. Defined.
Definition zeros k:sigma k (fun _=>z)=z.
Proof. induction k as [|k ih];[reflexivity|]. cbn. rewrite ih. reflexivity. Defined.
Definition zeroed k (a:Fin k->W)(h:forall i,a i=z):sigma k a=z.
Proof. exact(ap(sigma k)(path_forall _ _ h) @ zeros k). Defined.
Definition one k (a:Fin k->W)(j:Fin k)(off:forall i,i<>j->a i=z):sigma k a=a j.
Proof.
 revert a j off. induction k as [|k ih];intros a j off;[destruct j|].
 destruct j as [j|[]];cbn.
 - rewrite (off (inr tt) (inr_ne_inl _ _)),unitl. apply (ih (fun i=>a(inl i)) j).
   intros i ne. apply off. intro p. exact(ne(path_sum_inl _ p)).
 - rewrite (zeroed _ _ (fun i=>off (inl i) (inl_ne_inr _ _))),unitr. reflexivity.
Defined.
Section Index.
Context {F:Type}`{DecidablePaths F}(k:nat)(enum:Fin k<~>F).
Definition indicator (u:F)(w:W)(f:F):W:=if S.test u f then w else z.
Definition sum_indicator u w:sigma k (fun i=>indicator u w (enum i))=w.
Proof.
 pose(j:=enum^-1 u).
 refine(one _ _ j _ @ _).
 - intros i ne. unfold indicator. assert (away:u<>enum i). { intro p. exact(ne (equiv_inj enum (p^ @ (eisretr enum u)^))). } rewrite(K.test_other _ _ away). reflexivity.
 - unfold indicator,j. rewrite eisretr,S.test_self. reflexivity.
Defined.
End Index.
End Sum.
End WeightFold.
