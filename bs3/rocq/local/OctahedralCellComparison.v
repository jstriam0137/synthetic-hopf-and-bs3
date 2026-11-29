From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis PolarAssembly.
Require SquareOverlapInstances DiagonalOverlapInstances FlagComparisonFromCells IdentifiedChartReading FlagLabelPath.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module OctahedralCellComparison.
(** These universe arguments agree with both chart certificates. *)
Local Polymorphic Definition full@{a | Set < a} := @FlagComparisonFromCells.FlagComparisonFromCells.frames@{
a a a a a a Set Set Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set Set a Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set a Set Set Set a Set Set Set a Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a a a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set a Set
a Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set a a a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a a a Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set a a a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set
Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a a a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set a a a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set a Set a Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a a a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set
Set Set Set a Set Set Set Set Set Set a a a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set
Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}.
Local Notation identify:=IdentifiedChartReading.IdentifiedChartReading.identifies.
Local Notation read:=MarkedAngularReading.MarkedAngularReading.read.
Section Flag.
Polymorphic Universe carrier_level certificate_level.
Polymorphic Constraint Set < carrier_level, carrier_level < certificate_level.
Context `{Univalence}.
Let axes:=@SquareOverlapInstances.SquareOverlapInstances.certificate@{carrier_level certificate_level} H.
Local Ltac domain f:=let t:=type of f in lazymatch t with forall _:?P,_=>exact P end.
Context (T:ltac:(domain axes)).
Context (i:ltac:(domain (axes T))).
Context (d:ltac:(domain (axes T i))).
Let axis:=axes T i d.
Let diag:=@DiagonalOverlapInstances.DiagonalOverlapInstances.certificate@{carrier_level certificate_level} H T i d.
Local Ltac terms h k:=let ty:=type of h in let reduced:=eval cbv beta iota zeta in ty in
 lazymatch reduced with ?cert ?u ?X ?r ?src ?move ?original ?normalized=>
 lazymatch normalized with ?norm ?points ?m=>
 lazymatch m with ?mk ?points' ?label ?f ?ray=>k u X r src move original label f ray end end end.
Let n:=ltac:(terms axis ltac:(fun u X r src move original label f ray=>exact ray)).
Let t:=ltac:(terms diag ltac:(fun u X r src move original label f ray=>exact ray)).
Let physical:=@DiagonalOverlapInstances.DiagonalOverlapInstances.ray@{carrier_level} H T i d.
Definition diagonal_rays:=forall b:Bool,t b=physical b.
Context (diagonal_marks:diagonal_rays).
Let j:=@DiagonalOverlapInstances.DiagonalOverlapInstances.equator@{carrier_level} H T i d.
Let dg:=@DiagonalOverlapInstances.DiagonalOverlapInstances.marked@{carrier_level} H T i d.
Let vertices:=@DiagonalOverlapInstances.DiagonalOverlapInstances.on_marks@{carrier_level} H T i d.
Let da:=identify (read j dg) t physical diagonal_marks vertices.
Let orientation:=@DiagonalOverlapInstances.DiagonalOverlapInstances.orientation@{carrier_level} _ T d i.
Local Ltac input k:=terms axis ltac:(fun u X r src move c S f n=>
 terms diag ltac:(fun u' X' r' src' move' c' D g t=>
 let path:=constr:(@FlagLabelPath.FlagLabelPath.by_equivalence u S D orientation) in
 let code:=constr:(@FlagLabelPath.FlagLabelPath.on_sign u S D orientation) in
 k u X r src move S D path code f n g t)).
Let start:=ltac:(input ltac:(fun u X r src move S D path code f n g t=>
 exact (@full@{carrier_level} u X r src move (@SquareOverlapInstances.SquareOverlapInstances.connected@{carrier_level} H T)
   S D path orientation code _ j f g n t dg))).
Let with_diagonal:=start da^.
Let cells:=with_diagonal (@SquareOverlapInstances.SquareOverlapInstances.geometric@{carrier_level} H T i d)
   (@DiagonalOverlapInstances.DiagonalOverlapInstances.geometric@{carrier_level} H T i d).
Let square_coord:=@SquareOverlapInstances.SquareOverlapInstances.normalized@{carrier_level} H T i d.
Let at_square:=cells square_coord.
Let at_diagonal:=at_square
 ((@DiagonalOverlapInstances.DiagonalOverlapInstances.coordinates@{carrier_level} H T i d)
   @ (@DiagonalOverlapInstances.DiagonalOverlapInstances.same@{carrier_level} H T i d)).
Definition mixed:Type:=ltac:(let z:=type of at_diagonal in lazymatch z with forall h:?q,_=>exact q end).
Definition compare (h:mixed):=ltac:(terms axis ltac:(fun u X r src move a S f n=>
 terms diag ltac:(fun u' X' r' src' move' b D g t=>exact (at_diagonal h a b axis diag)))).
End Flag.
End OctahedralCellComparison.
