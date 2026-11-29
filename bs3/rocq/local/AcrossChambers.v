From HoTT Require Import Basics Types.
Require MarkedCoordinateMaps.
Local Open Scope path_scope.
Module AcrossChambers.
Local Notation maps:=MarkedCoordinateMaps.MarkedCoordinateMaps.maps.
Local Notation compare:=MarkedCoordinateMaps.MarkedCoordinateMaps.compare.
Local Notation path:=MarkedCoordinateMaps.MarkedCoordinateMaps.to_path.
Definition compare_drawings `{Funext}{X Y:Type}{src:Bool->X}{dst:Bool->Y}
 {square diagonal axial polar:maps src dst}(left:compare axial square)
 (chambers:compare axial polar)(right:compare polar diagonal):compare square diagonal:=
 MarkedCoordinateMaps.MarkedCoordinateMaps.from_path ((path left)^ @ path chambers @ path right).
End AcrossChambers.
