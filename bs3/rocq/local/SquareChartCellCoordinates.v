From HoTT Require Import Basics Types.
Require IdentifiedChartReading SquareChartMarks SquareCellUniverseInstances.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareChartCellCoordinates.
Local Notation identify:=IdentifiedChartReading.IdentifiedChartReading.identifies.
Section Flag.
Polymorphic Universe reading_level.
Polymorphic Constraint Set < reading_level.
Context `{Univalence}.
Let on_vertices:=@SquareCellUniverseInstances.SquareCellUniverseInstances.vertex@{reading_level} H.
Local Ltac domain f:=let t:=type of f in lazymatch t with forall _:?P,_=>exact P end.
Context (T:ltac:(domain on_vertices)).
Context (i:ltac:(domain (on_vertices T))).
Context (d:ltac:(domain (on_vertices T i))).
Let vertex:=on_vertices T i d.
Let marks:=@SquareCellUniverseInstances.SquareCellUniverseInstances.marks@{reading_level} H T i d.
Let coordinates:=@SquareCellUniverseInstances.SquareCellUniverseInstances.coordinates@{reading_level} H T i d.
Let geometric:=@SquareCellUniverseInstances.SquareCellUniverseInstances.geometric@{reading_level} H T i d.
Definition normalized:=ltac:(
 let v:=constr:(vertex) in let m:=constr:(marks) in
 let c:=constr:(coordinates) in let g:=constr:(geometric) in
 lazymatch type of (v true) with (?base.2 true) = ?p true=>
 lazymatch type of (m true) with ?n true = _=>
 let a:=constr:(identify base n p m v) in exact ((a @ c) @ g) end end).
End Flag.
End SquareChartCellCoordinates.
