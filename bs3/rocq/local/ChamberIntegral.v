From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require WeightFold ChamberIncidences.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module ChamberIntegral.
Module W:=WeightFold.WeightFold.
Module K:=W.K.
Module S:=K.S.
Module D:=S.D.
Module C:=ChamberIncidences.ChamberIncidences.
Section Faces.
Context `{Funext}{F E:Type}`{DecidablePaths F}`{DecidablePaths E}
 (side:F->D.slot->E)(pos:F->Bool)(X:pType).
Local Notation WT:=(S.weight X).
Local Notation z:=(K.zero X).
Local Notation plus:=(K.plus X).
Local Notation put:=(S.put pos X).
Local Notation inv:=(W.inverse X).
Definition orient (u:F)(a:WT):=K.oriented pos X u a.
Definition total (k:nat)(en:Fin k<~>F)(a:F->WT):WT:=K.sumw X k (fun i=>orient(en i)(a(en i))).
Definition put_entry (a:F->WT)(u f:F)(w:WT):
 orient f (put u w a f) = plus (W.indicator X u w f) (orient f (a f)).
Proof.
 unfold orient,K.oriented,W.indicator,S.put. unfold S.test.
 destruct(dec(u=f)) as [p|n].
 - destruct p. apply path_forall;intro q. unfold K.plus. rewrite K.orient_plus,K.inv_orient. reflexivity.
 - exact(W.unitl X _)^.
Defined.
Definition total_put (k:nat)(en:Fin k<~>F)(a:F->WT)(u:F)(w:WT):
 total k en (put u w a)=plus w (total k en a).
Proof.
 unfold total. refine (ap (K.sumw X k) (path_forall _ _ (fun i=>put_entry a u (en i) w)) @ _).
 refine(W.split X k _ _ @ _). rewrite W.sum_indicator. reflexivity.
Defined.
Definition total_zero k en:total k en (fun _=>z)=z.
Proof.
 apply W.zeroed. intro i. apply path_forall;intro q. unfold orient,K.oriented. destruct(pos(en i));reflexivity.
Defined.
Definition total_single k en u w:total k en (K.single pos X u w)=w.
Proof. unfold K.single. rewrite total_put,total_zero,W.unitr. reflexivity. Defined.
Definition step (m:E->WT)(a:F->WT)(f:F):WT:=
 plus (S.differential side X m f) (a f).
Definition undoput u w (a:F->WT):put u w (put u (inv w) a)=a.
Proof. rewrite K.put_sum,W.invr,K.put_null. reflexivity. Defined.
Definition pair_total k en u v (p:D.pair side pos u v)(w:WT)(a:F->WT):
 total k en (step (S.mark_edge side pos X u v p w) a) = total k en a.
Proof.
 pose (b:=put v (inv w) a).
 pose (g:=S.slide side pos X u v p w b).
 assert(e:step (S.mark_edge side pos X u v p w) a=put u w b).
 { refine(ap (step _) (undoput v w a)^ @ g^). }
 rewrite e. unfold b. rewrite !total_put, W.assoc,W.invr,W.unitl. reflexivity.
Defined.
Definition impulse (e:E)(w:WT):E->WT:=W.indicator X e w.
Definition edge_invol (j:D.slot)(z0:loops(loops X)):S.edge_value X j (S.edge_value X j z0)=z0.
Proof. destruct j as [b|[]];cbn;hott_simpl. Defined.
Definition pair_impulse u v (p:D.pair side pos u v)(w:WT):impulse (D.shared p) w=
 S.mark_edge side pos X u v p (fun q=>S.orient X (pos u) (S.edge_value X (D.position p)(w q))).
Proof.
 apply path_forall;intro e;apply path_forall;intro q. unfold impulse,W.indicator,S.mark_edge,S.test.
 destruct (dec(D.shared p=e)) as [a|a],(dec(e=D.shared p)) as [b|b].
 - rewrite K.inv_orient,edge_invol. reflexivity.
 - contradiction (b a^).
 - contradiction (a b^).
 - reflexivity.
Defined.
Definition impulse_total (all:C.closed side pos) k en (e:E)(w:WT)(a:F->WT):
 merely(total k en (step (impulse e w) a)=total k en a).
Proof.
 pose proof(all e) as h. strip_truncations. destruct h as [u [v [p r]]]. destruct r.
 rewrite (pair_impulse _ _ p w). exact(tr(pair_total _ _ _ _ p _ a)).
Defined.
Definition inv_plus (a b:WT):inv(plus a b)=plus(inv a)(inv b).
Proof. apply path_forall;intro q. exact(inv_pp (a q)(b q) @ eckmann_hilton _ _). Defined.
Definition differential_sum (a b:E->WT)(f:F):
 S.differential side X (fun e=>plus(a e)(b e)) f=
 plus (S.differential side X a f)(S.differential side X b f).
Proof.
 pose(f0:=side f(inl true)). pose(f1:=side f(inl false)). pose(f2:=side f(inr tt)).
 change (plus (plus (plus(a f0)(b f0)) (plus(a f1)(b f1))) (inv(plus(a f2)(b f2))) =
 plus (plus(plus(a f0)(a f1))(inv(a f2))) (plus(plus(b f0)(b f1))(inv(b f2)))).
 rewrite inv_plus,(W.medial X (a f0)(b f0)(a f1)(b f1)). apply W.medial.
Defined.
Definition step_sum (m n:E->WT)(a:F->WT):
 step (fun e=>plus(m e)(n e)) a=step m (step n a).
Proof. apply path_forall;intro f. unfold step. rewrite differential_sum. symmetry. apply W.assoc. Defined.
Definition step_zero (a:F->WT):step (fun _=>z) a=a.
Proof. apply path_forall;intro f. apply W.unitl. Defined.
Definition impulses (k:nat)(ys:Fin k->E)(ws:Fin k->WT)(e:E):WT:=
 K.sumw X k (fun i=>impulse(ys i)(ws i)e).
Definition recover (k:nat)(en:Fin k<~>E)(m:E->WT):impulses k en (m o en)=m.
Proof.
 apply path_forall;intro e. pose(j:=en^-1 e).
 unfold impulses. refine(W.one X k _ j _ @ _).
 - intros i ne. unfold impulse,W.indicator. rewrite (K.test_other _ _ (fun p=>ne(equiv_inj en (p @ (eisretr en e)^)))). reflexivity.
 - unfold impulse,W.indicator,j. rewrite eisretr,S.test_self. reflexivity.
Defined.
Definition sums_total (closed:C.closed side pos) nf fen k (ys:Fin k->E)(ws:Fin k->WT)(a:F->WT):
 merely(total nf fen (step (impulses k ys ws) a)=total nf fen a).
Proof.
 revert ys ws. induction k as [|k ih];intros ys ws.
 - exact(tr(ap (total nf fen) (step_zero a))).
 - pose (m:=impulses k (fun i=>ys(inl i))(fun i=>ws(inl i))).
   pose proof (ih (fun i=>ys(inl i))(fun i=>ws(inl i))) as h.
   pose proof (impulse_total closed nf fen (ys(inr tt))(ws(inr tt))(step m a)) as b.
   strip_truncations. exact(tr(ap (total nf fen) (step_sum _ m a) @ b @ h)).
Defined.
Definition stokes (closed:C.closed side pos) nf fen (ef:Finite E)(m:E->WT)(a:F->WT):
 merely(total nf fen (step m a)=total nf fen a).
Proof. pose proof (@merely_equiv_fin E ef) as h. strip_truncations.
 rewrite <-(recover _ h^-1%equiv m). apply sums_total,closed.
Defined.
End Faces.
End ChamberIntegral.
