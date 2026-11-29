Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Finite BAut.Bool.
Require Import EquatorPolygon PolygonSemicircles PolygonWalkWeight IncidenceFans.
Require FlagHexagonJoin FlagHexagonGeometry HexagonFlagNormalization CertifiedPolygonTours.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonCompression.
Module W := PolygonTurns.PolygonTurns.
Local Existing Instance W.D.finite_axes.
Local Existing Instance W.D.finite_poles.
Local Opaque DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative outgoing_from_marks HexagonMonodromy.HexagonMonodromy.q HexagonSemicircles.HexagonSemicircles.half.
Section Flag.
Context `{Univalence} (T:W.R.base) (i:W.R.axes T) (d:W.M.diagonals T).
Local Notation I := (W.R.axes T).
Local Notation V := (W.R.signs T i).
Local Notation P := (W.D.poles T d).
Local Notation b := (HexagonMonodromy.HexagonMonodromy.b T d).
Local Notation C := (HexagonMonodromy.HexagonMonodromy.corner T b).
Local Notation E := (HexagonMonodromy.HexagonMonodromy.face T b).
Local Notation G := (HexagonSemicircles.HexagonSemicircles.graph T d).
Local Notation D := (HexagonMonodromy.HexagonMonodromy.flags T b).
Local Notation n0 := (FlagHexagonJoin.FlagHexagonJoin.shared_corner T i d).
Local Notation origin := (inl n0 : C + E).
Local Notation v := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.corner_of T d).
Local Notation e := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.side_of_flag T d).
Local Notation out s := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_outgoing T d s).
Local Notation next s := (polygon_next v e (out s)).
Local Notation chart s := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_directed T d s).
Local Notation rc s := (outgoing_corner v e (DiagonalPolygonOrientation.DiagonalPolygonOrientation.flag_bit T d s) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive T d s) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative T d s)).
Local Notation re s := (outgoing_side v e (DiagonalPolygonOrientation.DiagonalPolygonOrientation.flag_bit T d s) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive T d s) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative T d s)).
Local Notation end_node := (transport (fun t=> (HexagonMonodromy.HexagonMonodromy.corner T t + HexagonMonodromy.HexagonMonodromy.face T t)%type) (HexagonMonodromy.HexagonMonodromy.q T d) origin).
Local Definition axis_dec : DecidablePaths I := @decidablepaths_finite _ I (W.D.finite_axes T).
Local Definition corners_set : IsHSet C.
Proof. unfold HexagonMonodromy.HexagonMonodromy.corner, hex_corners, SignedFlags.Edge.
  pose proof (W.M.axes_set T). pose proof (fun j=>HexagonMonodromy.HexagonMonodromy.set_at T b j) as hs.
  exact _.
Defined.
Local Definition corner_dec (x y:C) : Decidable (x=y).
Proof.
  refine (@Trunc_rec (-1) P (Decidable (x=y)) (@ishprop_decidable_hprop _ _
    (@istrunc_paths _ (-1) corners_set x y)) (fun s=>_) (merely_inhab_baut_bool (HexagonMonodromy.HexagonMonodromy.Z T d))).
  exact (@dec_paths C (CertifiedPolygonTours.decide_by_injection (DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_key T d s)
    (@DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_injective _ T d s)
    (@BinaryOctahedral.BinaryOctahedral.decidable_product _ _ axis_dec (DiagonalPolygonOrientation.DiagonalPolygonOrientation.dec_side T d))) x y).
Defined.
Definition normal_bit (x:C) : Bool := if corner_dec x n0 then true else false.
Definition corner (x:C) : Bool + V :=
  match axis_dec x.1.1 i with inl _=>inl (normal_bit x)
  | inr h=>inr (x.1.2 (i;fun q=>h q^)) end.
Definition face (f:E) : V := f.1 i.
Definition dart (u:D) : IncidenceFans.incident (corner (v u)) (face (e u)).
Proof. unfold corner. destruct (axis_dec (v u).1.1 i); [exact tt|reflexivity]. Defined.
Local Notation color := (IncidenceFans.color corner face).
Local Notation safe := (IncidenceFans.safe corner face).
Definition on_graph : G -> Join Bool V := IncidenceFans.compress v e corner face dart.
Definition on_equator : W.D.equatorial_polygon T d -> Join Bool V :=
  on_graph o (HexagonMonodromy.HexagonMonodromy.sub T b)^-1.
Local Definition present (x:C) (h:x.1.1=i) : corner x=inl (normal_bit x).
Proof. unfold corner. destruct (axis_dec x.1.1 i) as [p|p]; [reflexivity|contradiction (p h)]. Defined.
Definition at_positive : corner n0=inl true.
Proof. refine (present n0 1 @ ap inl _). unfold normal_bit.
  destruct (corner_dec n0 n0) as [p|p]; [reflexivity|contradiction (p 1)].
Defined.
Local Definition negative_bit (x:C) (h:x<>n0) : normal_bit x=false.
Proof. unfold normal_bit. destruct (corner_dec x n0) as [p|p]; [contradiction (h p)|reflexivity]. Defined.
Local Definition antipode_apart (s:P) : DiagonalPolygonPeriod.DiagonalPolygonPeriod.flip_corner T d s n0<>n0.
Proof.
  intro h. pose (k:=DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_key T d s).
  pose (a:=snd (k n0)).
  refine (PolygonTourSigns.PolygonTourSigns.hex_pole_apart T d a _).
  refine (DiagonalPolygonPeriod.DiagonalPolygonPeriod.opposite_spec T d s a (PolygonTourSigns.PolygonTourSigns.hex_opposite T d a) (fun q=>PolygonTourSigns.PolygonTourSigns.hex_pole_apart T d a q^) @ _).
  exact ((ap snd (DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_flip_key T d s n0))^ @ ap (snd o k) h).
Defined.
Definition at_negative : color end_node=inl false.
Proof.
  simple refine (Trunc_rec _ (merely_inhab_baut_bool (HexagonMonodromy.HexagonMonodromy.Z T d))). intro s.
  refine (ap color (HexagonMonodromy.HexagonMonodromy.node_transport T d s origin) @ _).
  exact (present (DiagonalPolygonPeriod.DiagonalPolygonPeriod.flip_corner T d s n0) 1
    @ ap inl (negative_bit _ (antipode_apart s))).
Defined.
Local Definition allowed (t:Bool) (x:C + E) (p:color x=inl t) : safe t x :=
  transport (IncidenceFans.member t) p^ 1.
Local Definition north_ok : safe true origin := allowed true origin at_positive.
Local Definition south_ok : safe false end_node := allowed false end_node at_negative.
Local Definition elsewhere (t:Bool) (x:C) (h:x.1.1<>i) : safe t (inl x).
Proof. change (IncidenceFans.member t (corner x)). unfold corner.
  destruct (axis_dec x.1.1 i) as [p|p]; [contradiction (h p)|exact tt].
Defined.
Local Notation fwd s := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.forward T d s).
Local Notation back s := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.finish T d s).
Local Notation after s x := (back s (fwd s x)).
Local Definition axis_step s (x:C) : (after s x).1.1=W.axis_cycle T s.1 x.1.1 :=
  ap fst (DiagonalPolygonPeriod.DiagonalPolygonPeriod.advance_corner T d s x).
Local Definition first_other s : (after s n0).1.1<>i :=
  fun h=>W.cycle_free T s.1 i ((axis_step s n0)^ @ h).
Local Definition second_other s : (after s (after s n0)).1.1<>i :=
  fun h=>DiagonalPolygonOrientation.DiagonalPolygonOrientation.twice_free T d s i ((ap (W.axis_cycle T s.1) (axis_step s n0))^ @ (axis_step s (after s n0))^ @ h).
Local Notation middle s := (polygon_node_after (next s) 3 origin).
Local Notation final s := (polygon_node_after (next s) 6 origin).
Local Definition reaches s : final s=end_node := HexagonSemicircles.HexagonSemicircles.half T d s origin.
Local Definition end_ok s : safe false (final s) := transport (safe false) (reaches s)^ south_ok.
Local Notation walks s := (IncidenceFans.valid v e corner face (out s)).
Local Definition upper_valid s : walks s true 3 origin :=
  (north_ok,(tt,(elsewhere true _ (first_other s),tt))).
Local Definition lower_valid s : walks s false 3 (middle s) :=
  (tt,(elsewhere false _ (second_other s),(tt,end_ok s))).
End Flag.
End HexagonCompression.
