From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces Require Import Circle.
Require ChamberDual.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module ChamberSlides.
Module D:=ChamberDual.ChamberDual.
Definition test {A:Type} `{DecidablePaths A}(a b:A):Bool:=if dec(a=b) then true else false.
Definition test_spec {A:Type} `{DecidablePaths A}(a b:A):(test a b=true)<->(a=b).
Proof. unfold test. destruct (dec (a=b)) as [h|h];split; first [exact (fun _=>h)|reflexivity|discriminate|contradiction]. Defined.
Definition same_true {b c:Bool}:(b=true<->c=true)->b=c.
Proof. destruct b,c; intros [f g];first [reflexivity|exact (f 1)^|exact (g 1)]. Defined.
Definition test_self {A:Type} `{DecidablePaths A}(a:A):test a a=true:=snd(test_spec _ _) 1.
Section Shapes.
Context {F E:Type} `{DecidablePaths F} `{DecidablePaths E}(side:F->D.slot->E)(pos:F->Bool).
Definition hit (u v f:F):Bool:=orb (test u f) (test v f).
Local Definition orb_spec (a b:Bool):(orb a b=true)<->((a=true)+(b=true)).
Proof. destruct a,b;split;first [exact(fun _=>inl 1)|exact(fun _=>inr 1)|reflexivity|discriminate|intros [p|p];discriminate p]. Defined.
Local Definition and_spec (a b:Bool):(andb a b=true)<->((a=true)*(b=true)).
Proof. destruct a,b;split;first [exact(fun _=>(1,1))|reflexivity|discriminate|intros [p q];discriminate p|intros [p q];discriminate q]. Defined.
Definition test_side u v (p:D.pair side pos u v) f k :
 test (side f k) (D.shared p)=andb (hit u v f) (test k (D.position p)).
Proof.
 apply same_true;split.
 - intro h. destruct (D.all_hits p f k (fst(test_spec _ _) h)) as [[z|z] j];apply (snd(and_spec _ _));split;try exact(snd(test_spec _ _) j);apply (snd(orb_spec _ _)).
   + left. exact(snd(test_spec _ _) z).
   + right. exact(snd(test_spec _ _) z).
 - intro h. destruct (fst(and_spec _ _) h) as [ab kj]. pose proof (fst(test_spec k (D.position p)) kj) as eqk. rewrite eqk.
   apply (snd(test_spec _ _)). destruct (fst(orb_spec _ _) ab) as [a|a].
   + pose proof (fst(test_spec u f) a) as eqf. destruct eqf. exact (D.left_hit p).
   + pose proof (fst(test_spec v f) a) as eqf. destruct eqf. exact (D.right_hit p).
Defined.
Context `{Funext} (X:pType).
Local Notation Z:=(loops(loops X)).
Definition weight:=Circle->Z.
Definition faces:=F->weight.
Definition edges:=E->weight.
Definition differential (m:edges)(f:F)(q:Circle):Z:=
 m(side f (inl true))q @ m(side f (inl false))q @ (m(side f (inr tt))q)^.
Definition orient (b:Bool)(z:Z):Z:=if b then z else z^.
Definition put (u:F)(w:weight)(n:faces)(f:F)(q:Circle):Z:=
 if test u f then orient (pos u) (w q) @ n f q else n f q.
Definition edge_value (j:D.slot)(z:Z):Z:=match j with inr _=>z^|_=>z end.
Definition mark_edge u v (p:D.pair side pos u v)(w:weight):edges:=
 fun e q=>if test e (D.shared p) then edge_value (D.position p) (orient(pos u)(w q)) else 1.
Definition boundary_mark u v (p:D.pair side pos u v) w f q:
 differential (mark_edge u v p w) f q=
 if hit u v f then orient (pos u)(w q) else 1.
Proof.
 unfold differential,mark_edge. rewrite !test_side.
 destruct (D.position p) as [[|]|[]],(hit u v f);cbn;hott_simpl.
Defined.
Definition no_selfneg (b:Bool):b<>negb b. Proof. destruct b;discriminate. Defined.
Definition distinct u v (p:D.pair side pos u v):u<>v.
Proof. intro h. destruct h. exact (no_selfneg _ (D.positive_opposite p)). Defined.
Definition cancel_orient (b:Bool)(z t:Z):orient(negb b)z @ (orient b z @ t)=t.
Proof. destruct b;cbn;hott_simpl. Defined.
Definition slide u v (p:D.pair side pos u v) w (n:faces):
 put u w n = (fun f q=>differential (mark_edge u v p w) f q @ put v w n f q).
Proof.
 apply path_forall;intro f;apply path_forall;intro q. rewrite boundary_mark. unfold put,hit.
 unfold test. destruct (dec(u=f)) as [a|a],(dec(v=f)) as [b|b];cbn.
 - exfalso. exact (distinct u v p (a @ b^)).
 - reflexivity.
 - rewrite (D.positive_opposite p). exact (cancel_orient _ _ _)^.
 - exact (concat_1p _)^.
Defined.
Section Realization.
Context (C:Type)(realize:faces->C)
 (boundary:forall m n,merely(realize(fun f q=>differential m f q @ n f q)=realize n)).
Definition along_pair u v (p:D.pair side pos u v) w n:
 merely(realize(put u w n)=realize(put v w n)).
Proof. pose proof (boundary (mark_edge u v p w) (put v w n)) as h. strip_truncations. exact(tr(ap realize (slide u v p w n) @ h)). Defined.
Definition along_walk u v (t:@D.walk F E side pos v u) w n:merely(realize(put u w n)=realize(put v w n)).
Proof. induction t as [|a b p t ih];[exact(tr 1)|].
 pose proof (along_pair a b p w n) as k. strip_truncations. exact(tr(k@ih)).
Defined.
End Realization.
End Shapes.
End ChamberSlides.
