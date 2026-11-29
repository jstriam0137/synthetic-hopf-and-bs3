From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Universes Require Import BAut.
Require Import SignedFlags FlagCells EquatorPolygon EquatorSignChange ChartMonodromy.
Require FlagNormalReversal FlagHexagonJoin SquareTriangleSectors HexagonMonodromy.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CommonNormalVertices.
Section Geometry.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)(d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Let L:=RotationTorsors.RotationTorsors.signs T.
Let I:=RotationTorsors.RotationTorsors.axes T.
Let P:=signed_axis_presentation I L.
Let labels:=fun j=>two_signs (L j) (OctahedralFrames.OctahedralFrames.sign_chart T j).
Let c:=FlagHexagonJoin.FlagHexagonJoin.shared_corner T i d.
Let marked:=ltac:(let t:=type of c in lazymatch t with @HexagonMonodromy.HexagonMonodromy.corner _ _ ?b=>exact b | _ => exact (HexagonMonodromy.HexagonMonodromy.b T d) end).
Let q:marked=marked:=HexagonMonodromy.HexagonMonodromy.q T d.
Let start:HexagonMonodromy.HexagonMonodromy.nodes T marked:=inl c.
Let side:=FlagNormalChart.FlagNormalChart.sides T i d.
Local Notation normal:= (SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d).
Definition diagonal_vertex (z:HexagonMonodromy.HexagonMonodromy.nodes T marked):flag_vertex P:=
 match z with inl u=>inr(inl u.1) | inr f=>inr(inr f.1) end.
Definition square_vertex (z:EquatorSignChange.V i labels):flag_vertex P:=
 match z with inl j=>inl(j.1.1;j.2) | inr f=>inr(inl(i;f)) end.
Local Definition coordinate_node (b:Bool):EquatorSignChange.V i labels:=inr(side(inl b)).
Definition square_positive:square_vertex(coordinate_node true)=normal true:=1.
Definition square_negative:square_vertex(transport (EquatorSignChange.V i) (ChartMonodromy.coordinate_loop labels)(coordinate_node true))=normal false:=
 ap square_vertex (FlagNormalReversal.FlagNormalReversal.node_commutes T i d (inr(inl true))).
Local Opaque FlagNormalChart.FlagNormalChart.sides FlagNormal.FlagNormal.normal_sign
 RotationTorsors.RotationTorsors.rotation_group.
Local Definition read_flags (f:square_sides L i):flag_vertex P:=inr(inl(i;f)).
Local Definition normal_labels:square_sides L i:=FlagNormal.FlagNormal.normal_sign T i d.
Local Definition positive_signs:normal_labels=side(inl true):=
 path_forall normal_labels (side(inl true)) (fun j=>(FlagNormalChart.FlagNormalChart.positive_normal_component T i d j)^).
Local Definition raw_positive:diagonal_vertex start=read_flags normal_labels.
Proof. unfold start, c, FlagHexagonJoin.FlagHexagonJoin.shared_corner, diagonal_vertex, read_flags, normal_labels. reflexivity. Defined.
Local Definition square_raw:read_flags (side(inl true))=normal true:=1.
Definition diagonal_positive:diagonal_vertex start=normal true:=raw_positive @ ap read_flags positive_signs @ square_raw.
Definition diagonal_negative_component (j:other_axis I i):
 transport (fun z=>HexagonMonodromy.HexagonMonodromy.L T z j.1) q (FlagNormal.FlagNormal.normal_sign T i d j)=side(inl false) j:=
 HexagonMonodromy.HexagonMonodromy.sign_moved T d j.1 _
 @ ap (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T j.1) (FlagNormalChart.FlagNormalChart.positive_normal_component T i d j)^
 @ (EquatorPermutations.EquatorPermutations.sign_swap_value T j.1 (OctahedralFrames.OctahedralFrames.sign_chart T j.1) _)^
 @ (FlagNormalReversal.FlagNormalReversal.switch_value labels j.1 _)^ @ FlagNormalReversal.FlagNormalReversal.node_side T i d (inl true) j.
Definition diagonal_negative:diagonal_vertex (transport (HexagonMonodromy.HexagonMonodromy.nodes T) q start)=normal false.
Proof.
 refine (ap diagonal_vertex (HexagonMonodromy.HexagonMonodromy.moved_node T q (inl c)) @ _).
 refine (ap (fun e:SignedFlags.Edge I L=>inr(inl e):flag_vertex P) (HexagonMonodromy.HexagonMonodromy.moved_corner T q c) @ _).
 exact(ap (fun f:square_sides L i=>inr(inl(i;f)):flag_vertex P) (path_forall _ _ diagonal_negative_component)).
Defined.
End Geometry.
End CommonNormalVertices.
