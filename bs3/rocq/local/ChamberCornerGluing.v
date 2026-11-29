From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
Require ChamberPerimeterReads.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberCornerGluing.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module T:=FlagTrianglePerimeter.FlagTrianglePerimeter.
Module W:=ChamberCirclePaths.ChamberCirclePaths.
Local Notation initial:=ChamberPerimeterReads.ChamberPerimeterReads.initial.
Definition finish {V E:Type}(l r:E->V)(b c:B.full l r T.src T.tgt)(h:b=c)
 {x y:V}(u:b.1.1 T.low=x)(v:c.1.1 T.low=y)
 (p:b.2.1(T.tour Circle.base)=@coeq E V l r x)(q:c.2.1(T.tour Circle.base)=@coeq E V l r y)
 (i:p=b.2.2.1 T.low @ ap coeq u)(j:q=c.2.2.1 T.low @ ap coeq v)
 (target:@coeq E V l r x=coeq y)(cut:forall n:x=y,ap (@coeq E V l r) n=target):
 W.route p (ap10 (ap (B.observer l r T.src T.tgt) h) (T.tour Circle.base)) q=target.
Proof. pose (at_start:=initial l r b c h u v p q i j). exact (at_start.2 @ cut at_start.1). Defined.
End ChamberCornerGluing.
