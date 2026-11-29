From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require HexagonCompressionPaths PolygonInverseAnchor.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonCompressionAnchor.
Section Flag.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base)
 (i:RotationTorsors.RotationTorsors.axes T) (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Let inverse_law:=HexagonCompressionPaths.HexagonCompressionPaths.left_inverse T i d.
Let cap (b:Bool):=joinl (B:=RotationTorsors.RotationTorsors.signs T i) b.
Local Opaque HexagonCompressionPaths.HexagonCompressionPaths.raw_reconstruction
 HexagonCompression.HexagonCompression.on_graph RotationTorsors.RotationTorsors.rotation_group.
Definition computes (b:Bool):=ltac:(
 let htype:=type of inverse_law in
 lazymatch htype with (?read o @equiv_fun _ _ ?j)==idmap=>
 idtac "reading parameters"; let pt:=constr:(cap b) in let h:=constr:(inverse_law pt) in
 let val:=eval cbv beta zeta delta [inverse_law HexagonCompressionPaths.HexagonCompressionPaths.left_inverse] in h in
 idtac "expanded endpoint"; lazymatch val with ap ?graph (?side @ ?rest) @ ?term=>
 let a:=constr:(ap graph side) in
 idtac "split endpoint"; let decomp:=constr:(whiskerR (ap (fun w=>ap graph w) (concat_p1 side)) term) in
 idtac "unit path removed"; exact (@PolygonInverseAnchor.PolygonInverseAnchor.extracted _ _ j read inverse_law pt _ a term decomp)
 end end).
End Flag.
End HexagonCompressionAnchor.
