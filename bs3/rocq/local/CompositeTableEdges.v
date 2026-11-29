From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require ChamberEdgeTables ConeShiftedEdges SortedRimCone.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CompositeTableEdges.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module S:=StrictGraphView.StrictGraphView.
Module R:=ConeBoundaryRestriction.ConeBoundaryRestriction.
Definition twice {X Y Z T:Type}(g:X->Y)(k:Y->Z)(f:Z->T){x y:X}(p:x=y)
 (q:g x=g y)(u:ap g p=q){a b:Z}(j:k(g x)=a)(l:k(g y)=b)(w:a=b)
 (v:ap k q=S.aligned j l w){t t':T}(n:f a=t)(m:f b=t')(s:t=t')(e:ap f w @ m = n @ s):
 R.whisker_edge g (f o k) p q u _ _ s (S.edge f k q j l w v n m s e)
 = S.edge f (k o g) p j l w (ap_compose g k p @ ap (ap k) u @ v) n m s e.
Proof. destruct j,l. apply SortedRimCone.SortedRimCone.twice. Defined.
Section Chart.
Context {V E V' E' V'' E'':Type}(l r:E->V)(u v:E'->V')(m n:E''->V'').
Local Notation T := (B.table l r u v).
Local Notation T' := (B.table u v m n).
Local Notation full := (B.full l r u v).
Local Notation co := (@coeq E V l r).
Definition source (b:T)(e:E'){x:V'}(p:x=u e):b.1 x=l(b.2.1 e).
Proof. revert x p. refine (paths_ind_r _ _ _). exact (fst b.2.2 e). Defined.
Definition target (b:T)(e:E'){x:V'}(p:x=v e):b.1 x=r(b.2.1 e).
Proof. revert x p. refine (paths_ind_r _ _ _). exact (snd b.2.2 e). Defined.
Definition table (b:T)(c:T'):B.table l r m n:=
 (b.1 o c.1;(b.2.1 o c.2.1;((fun z=>source b _ (fst c.2.2 z)),fun z=>target b _ (snd c.2.2 z)))).
Local Notation to b e x y s t := (ap co (@source b e x s) @ cglue(b.2.1 e) @ ap co (@target b e y t)^).
Local Notation shifted := (ConeShiftedEdges.ConeShiftedEdges.path u v).
Definition walk (b:T)(g:B.view l r u v b)(e:E'){x y:V'}(s:x=u e)(t:y=v e):
 ap g.1 (shifted e s t)= S.aligned (g.2.1 x) (g.2.1 y) (to b e x y s t).
Proof. revert x s. refine (paths_ind_r _ _ _). revert y t. refine (paths_ind_r _ _ _). exact (g.2.2 e). Defined.
Definition chart (b:T)(g:B.view l r u v b)(c:T'):B.view l r m n (table b c).
Proof.
 pose (k:=functor_coeq c.2.1 c.1 (fst c.2.2) (snd c.2.2)).
 refine ((g.1 o k);((g.2.1 o c.1);_)). intro e.
 exact (ap_compose k g.1 (cglue e) @ ap (ap g.1) (ConeShiftedEdges.ConeShiftedEdges.route u v m n c.1 c.2.1 (fst c.2.2) (snd c.2.2) e)
 @ walk b g (c.2.1 e) (fst c.2.2 e) (snd c.2.2 e)).
Defined.
End Chart.
End CompositeTableEdges.
