From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
Require Import EquatorPolygon PolygonSemicircles PolygonWalkWeight IncidenceFans.
Require HexagonCompression FlagHexagonJoin FlagHexagonGeometry HexagonFlagNormalization.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonCompressionPaths.
Local Definition upper_triangle {X:Type}{w x y z:X} (n:w=x)(p:x=y)(m:y=z)(e:w=z)
  (h:(n @ p) @ m=e) : p @ m = n^ @ e.
Proof. destruct h,n,p,m. reflexivity. Defined.
Local Definition lower_triangle {X:Type}{w x y z:X} (s:w=x)(p:y=x)(m:y=z)(e:w=z)
  (h:(e @ m^) @ p=s) : p^ @ m=s^ @ e.
Proof. destruct h,p,m,e. reflexivity. Defined.
Section Inversion.
Context {L S G:Type} (n t:G) (m:S->G) (u:forall s,n=m s) (l:forall s,m s=t)
  (f:G->Join Bool L) (k:L->S)
  (north:joinl true=f n)(south:joinl false=f t)(med:forall s,f(m (k s))=joinr s)
  (upper:forall s,(north @ ap f (u(k s))) @ med s=jglue true s)
  (lower:forall s,(jglue false s @ (med s)^) @ ap f (l (k s))=south).
Local Notation j := (FlagHexagonJoin.FlagHexagonJoin.joins n t m u l).
Local Definition reconstruction : f o j o functor_join idmap k == idmap.
Proof.
  snapply Join_ind_FlFr.
  - intros []; [exact north^|exact south^].
  - exact med.
  - intros [] s; rewrite ap_idmap,
      (ap_compose (functor_join idmap k) (f o j)), functor_join_beta_jglue,
      (ap_compose j f); unfold FlagHexagonJoin.FlagHexagonJoin.joins; rewrite Join_rec_beta_jglue.
    + exact (upper_triangle north _ _ _ (upper s)).
    + rewrite ap_V. exact (lower_triangle south _ _ _ (lower s)).
Defined.
End Inversion.
Local Definition shift_ray {L:Type}(b:Bool){s t:L} (h:s=t) :
  jglue b s @ ap joinr h=jglue b t.
Proof. destruct h. apply concat_p1. Defined.
Local Definition shift_ray_back {L:Type}(b:Bool){s t:L} (h:s=t) :
  jglue b t @ (ap joinr h)^=jglue b s.
Proof. destruct h. apply concat_p1. Defined.
Section Flag.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base) (i:RotationTorsors.RotationTorsors.axes T)
  (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation V := (RotationTorsors.RotationTorsors.signs T i).
Local Notation poles := (DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i).
Local Notation opp := (PolygonTourSigns.PolygonTourSigns.hex_opposite T d).
Local Notation b := (HexagonMonodromy.HexagonMonodromy.b T d).
Local Notation P := (DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation v := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.corner_of T d).
Local Notation e := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.side_of_flag T d).
Local Notation cr := (HexagonCompression.HexagonCompression.corner T i d).
Local Notation ed := (HexagonCompression.HexagonCompression.face T i d).
Local Notation dart := (HexagonCompression.HexagonCompression.dart T i d).
Local Notation graph := (HexagonCompression.HexagonCompression.on_graph T i d).
Local Notation x := (inl(FlagHexagonJoin.FlagHexagonJoin.shared_corner T i d)).
Local Notation stop := (transport (fun t=> (HexagonMonodromy.HexagonMonodromy.corner T t + HexagonMonodromy.HexagonMonodromy.face T t)%type) (HexagonMonodromy.HexagonMonodromy.q T d) x).
Local Notation out s := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_outgoing T d s).
Local Notation next s := (polygon_next v e (out s)).
Local Notation chart s := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_directed T d s).
Local Notation c s := (outgoing_corner v e (DiagonalPolygonOrientation.DiagonalPolygonOrientation.flag_bit T d s) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive T d s) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative T d s)).
Local Notation r s := (outgoing_side v e (DiagonalPolygonOrientation.DiagonalPolygonOrientation.flag_bit T d s) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive T d s) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative T d s)).
Local Notation mid s := (polygon_node_after (next s) 3 x).
Local Notation north := (IncidenceFans.spoke true (IncidenceFans.color cr ed x) (HexagonCompression.HexagonCompression.north_ok T i d)).
Local Notation south := (IncidenceFans.spoke false (IncidenceFans.color cr ed stop) (HexagonCompression.HexagonCompression.south_ok T i d)).
Local Notation u s := (FlagHexagonJoin.FlagHexagonJoin.upper T i d s).
Local Notation l s := (FlagHexagonJoin.FlagHexagonJoin.lower T i d s).
Local Notation medial s := (FlagHexagonGeometry.FlagHexagonGeometry.midpoint_face T i d s).
Local Opaque DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative outgoing_from_marks HexagonMonodromy.HexagonMonodromy.q HexagonSemicircles.HexagonSemicircles.half HexagonCompression.HexagonCompression.corner HexagonCompression.HexagonCompression.dart.
Definition upper_spoke (s:P) : north @ ap graph (u s)=jglue true ((medial s).1 i).
Proof.
  unfold FlagHexagonJoin.FlagHexagonJoin.upper. rewrite <- (ap_compose (chart s) graph (polygon_vertex_walk (next s) 3 x)).
  exact (IncidenceFans.walk v e cr ed dart (out s) (c s) (r s) true 3 x
    (HexagonCompression.HexagonCompression.upper_valid T i d s) (HexagonCompression.HexagonCompression.north_ok T i d) tt).
Defined.
Definition lower_spoke (s:P) : jglue false ((medial s).1 i) @ ap graph (l s)=south.
Proof.
  unfold FlagHexagonJoin.FlagHexagonJoin.lower. rewrite ap_pp,
    <- (ap_compose (chart s) graph (polygon_vertex_walk (next s) 3 (mid s))),
    <- (ap_compose coeq graph (HexagonSemicircles.HexagonSemicircles.half T d s x)), concat_p_pp.
  refine (whiskerR (IncidenceFans.walk v e cr ed dart (out s) (c s) (r s) false 3 (mid s)
      (HexagonCompression.HexagonCompression.lower_valid T i d s) tt (HexagonCompression.HexagonCompression.end_ok T i d s)) _ @ _).
  exact (IncidenceFans.slide v e cr ed dart false (HexagonSemicircles.HexagonSemicircles.half T d s x)
    (HexagonCompression.HexagonCompression.end_ok T i d s) (HexagonCompression.HexagonCompression.south_ok T i d)).
Defined.
Local Notation direction z := (opp (poles z)).
Local Definition sign_at_midpoint (z:V) : (medial (direction z)).1 i=z :=
  apD10 (FlagHexagonGeometry.FlagHexagonGeometry.marked_face_values T i d z) i @
    FlagMeridian.FlagMeridian.on_axis T i d z (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i z).
Local Definition medial_path (z:V) : graph (FlagHexagonJoin.FlagHexagonJoin.middle T i d (direction z))=joinr z :=
  ap joinr (sign_at_midpoint z).
Local Definition upper_read (z:V) :
  (north @ ap graph (u (direction z))) @ medial_path z=jglue true z :=
  whiskerR (upper_spoke (direction z)) _ @ shift_ray true (sign_at_midpoint z).
Local Definition lower_read (z:V) :
  (jglue false z @ (medial_path z)^) @ ap graph (l (direction z))=south :=
  whiskerR (shift_ray_back false (sign_at_midpoint z)) _ @ lower_spoke (direction z).
Local Notation polygon := (FlagHexagonJoin.FlagHexagonJoin.polygon_model T i d).
Local Notation direct := (functor_join (idmap : Bool->Bool) (fun z:V=>direction z)).
Definition raw_reconstruction : graph o polygon o direct == idmap :=
  reconstruction (FlagHexagonJoin.FlagHexagonJoin.origin T i d) (HexagonSemicircles.HexagonSemicircles.reversal T d (FlagHexagonJoin.FlagHexagonJoin.origin T i d))
    (FlagHexagonJoin.FlagHexagonJoin.middle T i d) (FlagHexagonJoin.FlagHexagonJoin.upper T i d) (FlagHexagonJoin.FlagHexagonJoin.lower T i d) graph (fun z:V=>direction z)
    north south medial_path upper_read lower_read.
Local Notation sub := (HexagonMonodromy.HexagonMonodromy.sub T b).
Local Notation actual := (HexagonFlagNormalization.HexagonFlagNormalization.flagged_equator T i d).
Local Notation read := (HexagonCompression.HexagonCompression.on_equator T i d).
Definition left_inverse : read o actual == idmap.
Proof.
  intro y. refine (_ @ raw_reconstruction y).
  refine (ap graph (eissect sub _ @ _) ).
  exact (ap polygon (functor_join_compose (idmap : Bool->Bool) poles (idmap : Bool->Bool) opp y)^).
Defined.
Definition inverse_chart (y:DiagonalCharts.RotatingDiagonal.equatorial_polygon T d) : actual^-1 y=read y :=
  (left_inverse (actual^-1 y))^ @ ap read (eisretr actual y).
Definition inverse_subdivision (y:Coeq (HexagonMonodromy.HexagonMonodromy.source T b)
    (HexagonMonodromy.HexagonMonodromy.target T b)) : actual^-1 (sub y)=graph y :=
  inverse_chart (sub y) @ ap graph (eissect sub y).
End Flag.
End HexagonCompressionPaths.
