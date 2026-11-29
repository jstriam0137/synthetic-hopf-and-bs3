From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require ChamberSlides.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module ChamberCollection.
Module S:=ChamberSlides.ChamberSlides.
Section Collect.
Context `{Funext} {F:Type} `{DecidablePaths F}(pos:F->Bool)(X:pType).
Local Notation W:=(S.weight X).
Local Notation C:=(F->W).
Local Notation put:=(S.put pos X).
Local Notation Z:=(loops(loops X)).
Definition zero:W:=fun _=>1.
Definition plus (a b:W):W:=fun q=>a q @ b q.
Definition oriented (f:F)(w:W):W:=fun q=>S.orient X (pos f)(w q).
Local Definition inv_orient (b:Bool)(x:Z):S.orient X b (S.orient X b x)=x.
Proof. destruct b;cbn;hott_simpl. Defined.
Local Definition orient_plus (b:Bool)(x y:Z):S.orient X b (x@y)=S.orient X b x @ S.orient X b y.
Proof. destruct b;[reflexivity|]. cbn. exact (inv_pp x y @ eckmann_hilton _ _). Defined.
Local Definition exchange (x y z:Z):x@(y@z)=y@(x@z):=
 concat_p_pp _ _ _ @ whiskerR (eckmann_hilton x y) z @ concat_pp_p _ _ _.
Definition put_sum (f:F)(a b:W)(n:C):put f a (put f b n)=put f (plus a b) n.
Proof. apply path_forall;intro d; apply path_forall;intro q. unfold S.put,plus.
 destruct(S.test f d);[|reflexivity]. rewrite orient_plus. apply concat_p_pp.
Defined.
Definition put_commute (f g:F)(a b:W)(n:C):put f a (put g b n)=put g b (put f a n).
Proof. apply path_forall;intro d;apply path_forall;intro q. unfold S.put.
 destruct (S.test f d),(S.test g d);first [reflexivity|apply exchange].
Defined.
Definition put_null (f:F)(n:C):put f zero n = n.
Proof. apply path_forall;intro d;apply path_forall;intro q. unfold S.put,zero.
 destruct(S.test f d), (pos f);cbn;hott_simpl.
Defined.
Fixpoint stack (k:nat):(Fin k->F)->(Fin k->W)->C->C:=
 match k with
 | O=>fun _ _ h=>h
 | S k=>fun ys ws h=>stack k (fun i=>ys(inl i)) (fun i=>ws(inl i)) (put (ys(inr tt))(ws(inr tt))h)
 end.
Fixpoint sumw (k:nat):(Fin k->W)->W:=
 match k with O=>fun _=>zero|S k=>fun ws=>plus (ws(inr tt)) (sumw k (fun i=>ws(inl i))) end.
Definition test_other (u v:F)(a:u<>v):S.test u v=false.
Proof. unfold S.test. destruct (dec(u=v));[contradiction|reflexivity]. Defined.
Definition outside k (ys:Fin k->F) (ws:Fin k->W)(h:C)(v:F)
 (away:forall i,ys i<>v):stack k ys ws h v=h v.
Proof.
 revert ys ws h away. induction k as [|k ih];intros ys ws h away;[reflexivity|].
 cbn. rewrite (ih _ _ _ (fun i=>away (inl i))). apply path_forall;intro q.
 unfold S.put. rewrite (test_other _ _ (away(inr tt))). reflexivity.
Defined.
Definition inside k (ys:Fin k->F) (ws:Fin k->W)(h:C)
 (inj:forall a b,ys a=ys b->a=b)(i:Fin k)(q:Circle):
 stack k ys ws h (ys i) q=oriented (ys i)(ws i) q @ h(ys i)q.
Proof.
 revert ys ws h inj i. induction k as [|k ih]; intros ys ws h inj i;[destruct i|].
 destruct i as [i|[]];cbn.
 - rewrite (ih _ _ _ (fun a b p=>path_sum_inl _ (inj (inl a)(inl b) p))).
   unfold S.put. rewrite (test_other _ _ (fun p=>inr_ne_inl _ _ (inj (inr tt)(inl i)p))). reflexivity.
 - rewrite (outside _ _ _ _ _ (fun i p=>inl_ne_inr _ _ (inj (inl i)(inr tt)p))).
   unfold S.put. rewrite S.test_self. reflexivity.
Defined.
Section Realize.
Context (T:Type)(realize:C->T)(root:F)
 (move:forall f w h,merely(realize(put f w h)=realize(put root w h))).
Definition collect k (ys:Fin k->F) (ws:Fin k->W)(h:C):merely
 (realize(stack k ys ws h)=realize(put root (sumw k ws) h)).
Proof.
 revert ys ws h. induction k as [|k ih];intros ys ws h.
 - exact(tr(ap realize (put_null root h)^)).
 - pose proof (ih (fun i=>ys(inl i))(fun i=>ws(inl i))(put (ys(inr tt))(ws(inr tt))h)) as a.
   pose (v:=sumw k (fun i=>ws(inl i))). pose (f:=ys(inr tt)). pose(w:=ws(inr tt)).
   pose proof (move f w (put root v h)) as b. strip_truncations.
   exact(tr(a @ ap realize (put_commute root f v w h) @ b @ ap realize (put_sum root w v h))).
Defined.
Definition single (w:W):C:=put root w (fun _=>zero).
Definition generates (ff:Finite F)(n:C):merely {w:W & realize n=realize(single w)}.
Proof.
 pose proof (@merely_equiv_fin F ff) as en. strip_truncations.
 pose(e:=en^-1%equiv). pose (ws:=fun i=>oriented(e i)(n(e i))).
 pose proof (collect _ e ws (fun _=>zero)) as h. strip_truncations. apply tr. exists (sumw _ ws).
 refine (ap realize _ @ h). apply path_forall;equiv_intro e i;apply path_forall;intro q.
 rewrite (inside _ _ _ _ (fun i j=>equiv_inj e)). unfold ws,oriented,zero.
 rewrite inv_orient,concat_p1. reflexivity.
Defined.
End Realize.
End Collect.
End ChamberCollection.
