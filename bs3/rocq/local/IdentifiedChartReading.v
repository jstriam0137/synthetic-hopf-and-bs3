From HoTT Require Import Basics Types.
Require MarkedCoordinateMaps.
Local Open Scope path_scope.
Module IdentifiedChartReading.
Module M:=MarkedCoordinateMaps.MarkedCoordinateMaps.
Section Marks.
Context `{Funext}{X Y:Type}{s:Bool->X}{t:Bool->Y}(base:M.maps s t)
 (n:forall b,base.1(s b)=t b)(physical:forall b,base.1(s b)=t b).
Definition identifies (chart:forall b,n b=physical b)(vertex:forall b,base.2 b=physical b):
 (base.1;n)=base :>M.maps s t.
Proof.
 destruct base as [f a]. refine (ap (fun k=>exist _ f k) (path_forall _ _ _)).
 intro b. exact (chart b @ (vertex b)^).
Defined.
End Marks.
End IdentifiedChartReading.
