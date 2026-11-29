From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres Circle.
Require Import EquatorPolygon PolygonSemicircles PolygonWalkWeight PolygonPolarChart PolygonTourTransport EquatorSignChange.
Require FlagSharedNormal HexagonTour PolygonTourSigns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagHexagonJoin.
Module W := PolygonTurns.PolygonTurns.
Local Opaque DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative outgoing_from_marks.
Local Opaque HexagonMonodromy.HexagonMonodromy.q HexagonSemicircles.HexagonSemicircles.half.

(** Splitting a six-dart path at the third dart introduces two meridians
    with the same midpoint. *)
Local Definition split_six {X:Type} (next:X->X) (x:X) :
  polygon_vertex_walk next 6 x = polygon_vertex_walk next 3 x @
    polygon_vertex_walk next 3 (polygon_node_after next 3 x).
Proof. cbn [polygon_vertex_walk polygon_node_after].
  rewrite !concat_pp_p, !concat_1p. reflexivity.
Defined.
Section Halves.
Context {L C:Type} (n j:C) (mid:L->C) (up:forall s,n=mid s) (low:forall s,mid s=j).
Local Definition joins : Join Bool L -> C.
Proof.
  refine (Join_rec (fun b:Bool=>if b then n else j) mid _).
  intros [] s; [exact (up s)|exact (low s)^].
Defined.
Local Definition draws (s:L) : ap joins (jglue true s @ (jglue false s)^)=up s @ low s.
Proof. unfold joins. rewrite ap_pp, ap_V, !Join_rec_beta_jglue, inv_V. reflexivity. Defined.
End Halves.

Section Flag.
Context `{Univalence} (T:W.R.base) (i:W.R.axes T) (d:W.M.diagonals T).
Local Existing Instance W.D.finite_poles.
Local Existing Instance W.D.finite_axes.
Local Notation P := (W.D.poles T d).
Local Notation b := (HexagonMonodromy.HexagonMonodromy.b T d).
Local Notation G := (HexagonSemicircles.HexagonSemicircles.graph T d).
Local Notation rev := (HexagonSemicircles.HexagonSemicircles.reversal T d).
Local Notation arc := (HexagonSemicircles.HexagonSemicircles.signed_walk T d).
Local Notation sub := (HexagonMonodromy.HexagonMonodromy.sub T b).
Local Notation a := (HexagonMonodromy.HexagonMonodromy.equator_reversal T d).
Local Notation Z := (HexagonMonodromy.HexagonMonodromy.Z T d).
Local Notation Q := (polar_labels Z).
Local Notation v := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.corner_of T d).
Local Notation e := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.side_of_flag T d).
Local Notation step s := (polygon_next v e (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_outgoing T d s)).
Local Notation chart s := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_directed T d s).
Definition shared_corner : HexagonMonodromy.HexagonMonodromy.corner T b :=
  ((i;FlagNormal.FlagNormal.normal_sign T i d);FlagSharedNormal.FlagSharedNormal.normal_is_mixed T i d).
Local Notation x := (inl shared_corner).
Definition origin : G := coeq x.
Definition middle (s:P) : G := coeq (polygon_node_after (step s) 3 x).
Definition upper (s:P) : origin=middle s := ap (chart s) (polygon_vertex_walk (step s) 3 x).
Definition lower (s:P) : middle s=rev origin :=
  ap (chart s) (polygon_vertex_walk (step s) 3 (polygon_node_after (step s) 3 x)) @
    ap coeq (HexagonSemicircles.HexagonSemicircles.half T d s x).
Definition half (s:P) : arc s origin=upper s @ lower s.
Proof.
  refine (HexagonTour.HexagonTour.half_at T d s x @ _). unfold polygon_corrected_half, upper, lower.
  rewrite (split_six (step s) x), ap_pp. apply concat_pp_p.
Defined.
Local Notation j0 := (joins origin (rev origin) middle upper lower).
Local Definition comparison : polygon_semicircle_fold Q G rev arc origin == j0 o susp_to_join P.
Proof.
  snapply Susp_ind_FlFr. 1,2: reflexivity. intro s.
  rewrite concat_1p, concat_p1. unfold polygon_semicircle_fold. rewrite Susp_rec_beta_merid.
  rewrite (ap_compose (susp_to_join P) j0). unfold susp_to_join. rewrite Susp_rec_beta_merid.
  exact (half s @ (draws _ _ _ _ _ s)^).
Defined.
Local Definition polygon_model_equiv : IsEquiv j0.
Proof.
  pose (tour := HexagonTour.HexagonTour.hexagon_tour T d).
  assert (circle : merely (Sphere 1=G :> Set)).
  { refine (Trunc_functor (-1) _ tour). intros [y [lab h]].
    exact (path_universe_uncurried (Build_Equiv _ _ _ h oE equiv_S1_Circle)). }
  apply (@cancelR_isequiv _ _ _ (equiv_join_susp P)^-1 j0 _).
  exact (@isequiv_homotopic _ _ _ _ (polygon_semicircles Q G circle rev arc tour origin) comparison).
Qed.
Definition polygon_model : Join Bool P <~> G := Build_Equiv _ _ j0 polygon_model_equiv.
Definition oriented_equator : Join Bool P <~> W.D.equatorial_polygon T d := sub oE polygon_model.
Definition south : a (sub origin)=sub (rev origin) :=
  subdivision_flip (HexagonMonodromy.HexagonMonodromy.source T) (HexagonMonodromy.HexagonMonodromy.target T) (HexagonMonodromy.HexagonMonodromy.sub T) b (HexagonMonodromy.HexagonMonodromy.q T d) origin.
Local Definition across (y:G) : sub (rev y)=a (sub y) :=
  (subdivision_flip (HexagonMonodromy.HexagonMonodromy.source T) (HexagonMonodromy.HexagonMonodromy.target T)
    (HexagonMonodromy.HexagonMonodromy.sub T) b (HexagonMonodromy.HexagonMonodromy.q T d) y)^.
Definition actual_arc := subdivided_walk Z sub rev a across arc.
Definition halves (s:P) : actual_arc s (oriented_equator (joinl true)) @ south =
  ap oriented_equator (jglue true s @ (jglue false s)^).
Proof.
  unfold actual_arc. rewrite (PolygonTourTransport.at_node Z sub rev a _ arc s origin).
  unfold south. rewrite concat_pp_p, concat_Vp, concat_p1.
  refine (ap (ap sub) (half s @ (draws _ _ _ _ _ s)^) @ _).
  exact (ap_compose j0 sub (jglue true s @ (jglue false s)^))^.
Defined.
End Flag.
End FlagHexagonJoin.
