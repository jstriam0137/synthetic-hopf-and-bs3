From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require SharedSourceArc.
Local Open Scope path_scope.
Module ReindexedCapSquare.
Section Square.
Context {X V C:Type}(r:X->X)(swap:V->V)(flip:C->C)(cap:X->Join V C)
 (comm:cap o r==functor_join swap flip o cap).
Context {x y:X}(move:r x=y){n k:C}(pn:cap x=joinr n)(ps:cap y=joinr k)(q:flip n=k)
 (square:ap cap move @ ps = comm x @ ap (functor_join swap flip) pn @ ap joinr q).
Context (src:Bool->X)(cross:r(src true)=src false)(ex:x=src true)(ey:y=src false)
 (same:(ap r ex^ @ move) @ ey=cross).
Definition north:=ap cap ex^ @ pn.
Definition south:=ap cap ey^ @ ps.
Definition commutes:ap cap cross @ south=comm(src true) @ ap (functor_join swap flip) north @ ap joinr q:=
 SharedSourceArc.SharedSourceArc.at_common r (functor_join swap flip) cap comm
 move cross ex ey same pn ps (ap joinr q) square.
End Square.
End ReindexedCapSquare.
