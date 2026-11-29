From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Circle Finite.
Require Import TorsorInduction SignedFlags EquatorPolygon PolygonSemicircles PolygonWalkWeight CertifiedPolygonTours PolygonTour.
Require SquareSemicircles SquareTour FlagNormalChart FlagSquareWalk PolygonTourSigns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagSquareArc.
Module W := PolygonTurns.PolygonTurns.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Opaque outgoing_from_marks AxisPolygonOrientation.AxisPolygonOrientation.positive AxisPolygonOrientation.AxisPolygonOrientation.negative.
Local Definition circle_collapse {D X:Type} {l r:D->X} `{Univalence} (w:D->base=base)
  (circle:merely (Circle=Coeq l r :> Type)) (x j:X) (p q:@coeq _ _ l r x=coeq j)
  (p1:ap (@polygon_collapse _ _ l r w) p=loop) (q0:ap (@polygon_collapse _ _ l r w) q=1) :
  IsEquiv (@polygon_collapse D X l r w).
Proof.
  pose (f:=Circle_rec (Coeq l r) (coeq x) (p@q^)).
  pose (g:=@polygon_collapse D X l r w).
  assert (h:ap g (p@q^)=loop) by (rewrite ap_pp, ap_V, p1, q0; apply concat_p1).
  assert (ef:IsEquiv f).
  { apply (circle_tour_by_collapse circle (coeq x) (p@q^) g 1).
    exact (concat_p1 _ @ h @ (concat_1p _)^). }
  refine (@cancelR_isequiv _ _ _ f g ef _).
  refine (@isequiv_homotopic _ _ idmap _ _ _). snapply Circle_ind. 1: reflexivity.
  rewrite (transport_paths_FlFr (f:=idmap) (g:=g o f) loop), concat_p1, ap_idmap,
    (ap_compose f g loop). unfold f. rewrite Circle_rec_beta_loop, h. apply concat_Vp.
Defined.
Section Square.
Context `{Univalence} (T:W.R.base) (i:W.R.axes T) (s:W.R.signs T i).
Local Notation P := (W.R.signs T i).
Local Notation C := (square_corners (W.R.signs T) i).
Local Notation E := (square_sides (W.R.signs T) i).
Local Notation v := (AxisPolygonOrientation.AxisPolygonOrientation.corner_of T i).
Local Notation bit t := (AxisPolygonOrientation.AxisPolygonOrientation.flag_bit T i t).
Local Notation pc t := (AxisPolygonOrientation.AxisPolygonOrientation.positive T i t).
Local Notation pm t := (AxisPolygonOrientation.AxisPolygonOrientation.negative T i t).
Local Notation out t := (AxisPolygonOrientation.AxisPolygonOrientation.square_outgoing T i t).
Local Notation c t := (outgoing_corner v fst (bit t) (pc t) (pm t)).
Local Notation m t := (outgoing_side v fst (bit t) (pc t) (pm t)).
Local Notation next t := (polygon_next v fst (out t)).
Local Notation q := (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i s).
Local Notation G := (SquareSemicircles.SquareSemicircles.graph T i).
Local Notation arc t := (SquareSemicircles.SquareSemicircles.signed_walk T i t).
Local Definition starts (u:C) : bit s (out s (inl u))=true := snd (@center _ (pc s u)).2.
Local Definition stops (u:E) : bit s (out s (inr u))=false := snd (@center _ (pm s u)).2.
Local Definition unflip {a b:Bool} (p:a=negb b) : b=negb a.
Proof. destruct a,b; try discriminate; reflexivity. Defined.
Local Definition decidable_corner (t:T.1.1) : DecidablePaths C :=
  CertifiedPolygonTours.decide_by_injection (W.signed_chart T t o AxisPolygonPeriod.AxisPolygonPeriod.vertex T i)
    (fun a b h => AxisPolygonPeriod.AxisPolygonPeriod.vertex_injective T i (equiv_inj (W.signed_chart T t) h)) _.
Local Definition marked_collapse_equiv (x:C) (decV:DecidablePaths C) (t:T.1.1) :
  IsEquiv (@polygon_collapse _ _ (fun d=>inl (v d)) (fun d=>inr (fst d)) (dart_weight v (bit s) x decV)).
Proof.
  apply (circle_collapse _ (tr (path_universe_uncurried (SquareTour.SquareTour.circle T i t))) (inl x) _
    (arc s (coeq (inl x))) (arc q (coeq (inl x)))).
  - rewrite SquareTour.SquareTour.half_at.
    refine (corrected_half_weight v fst (out s) (c s) (m s) _ 4 _ _ _ @ _).
    exact (positive_walk_count v fst (bit s) (out s) x decV (c s) starts stops 1
      (fst (PolygonTourSigns.PolygonTourSigns.square_no_return T i s x),tt)).
  - rewrite SquareTour.SquareTour.half_at.
    refine (corrected_half_weight v fst (out q) (c q) (m q) _ 4 _ _ _ @ _).
    exact (negative_walk_count v fst (bit s) (out q) x decV
      (fun y=>unflip (PolygonTourSigns.PolygonTourSigns.square_opposite_bit T i s _) @ ap negb (snd (@center _ (pc q y)).2))
      (fun y=>unflip (PolygonTourSigns.PolygonTourSigns.square_opposite_bit T i s _) @ ap negb (snd (@center _ (pm q y)).2)) 2 x
      (PolygonTourSigns.PolygonTourSigns.square_no_return T i q x)).
Defined.
Section Flag.
Context (d:W.M.diagonals T).
Local Notation lab := (FlagNormalChart.FlagNormalChart.edges T i d).
Local Notation ns := (FlagNormalChart.FlagNormalChart.nodes T i d).
Local Notation z0 := (FlagSquareWalk.FlagSquareWalk.first_flag T i d q).
Local Notation z1 := (FlagSquareWalk.FlagSquareWalk.second_flag T i d q).
Local Notation z2 := (FlagSquareWalk.FlagSquareWalk.third_flag T i d q).
Local Notation z3 := (FlagSquareWalk.FlagSquareWalk.fourth_flag T i d q).
Local Notation normal := (FlagNormalChart.FlagNormalChart.normal_side T i d true).
Local Notation anchor := (v z0).
Local Notation state := (C + E)%type.
Local Definition end_node : state :=
  transport (fun z=>(SquareSemicircles.SquareSemicircles.corners T i z + SquareSemicircles.SquareSemicircles.sides T i z)%type) (SquareSemicircles.SquareSemicircles.q T) (inr normal).
Local Definition recode := functor_coeq lab ns (FlagNormalChart.FlagNormalChart.source_square T i d) (FlagNormalChart.FlagNormalChart.target_square T i d).
Definition normal_four_darts : @coeq _ _ (fun h=>inl (v h)) (fun h=>inr (fst h)) (inr normal) =
    coeq (ns (inr (inl false))) :=
  ap recode (FlagNormalChart.FlagNormalChart.ascend Bool P true q @ (FlagNormalChart.FlagNormalChart.ascend Bool P false q)^).
Local Definition enters : v (out s (inr normal))=anchor :=
  ap v (AxisPolygonPeriod.AxisPolygonPeriod.lift_side T i s z0 (FlagSquareWalk.FlagSquareWalk.first_negative T i d s)).
Local Definition first_corner : v z1=anchor :=
  FlagSquareWalk.FlagSquareWalk.corner_read T i d true q false @ (FlagSquareWalk.FlagSquareWalk.corner_read T i d true q true)^.
Local Definition last_corner : v z3<>anchor.
Proof.
  intro h. apply (false_ne_true).
  exact (ap fst (equiv_inj (FlagNormalChart.FlagNormalChart.corners T i d)
    ((FlagSquareWalk.FlagSquareWalk.corner_read T i d false q true)^ @ h @ FlagSquareWalk.FlagSquareWalk.corner_read T i d true q true))).
Defined.
Context (dv:DecidablePaths C).
Local Opaque FlagNormalChart.FlagNormalChart.edges FlagNormalChart.FlagNormalChart.corners FlagNormalChart.FlagNormalChart.sides.
Local Notation wt := (dart_weight v (bit s) anchor dv).
Local Notation vw := (vertex_weight anchor dv).
Local Definition first_weight : wt z0=1.
Proof. unfold dart_weight. rewrite (FlagSquareWalk.FlagSquareWalk.first_negative T i d s). reflexivity. Defined.
Local Definition second_weight : wt z1=loop.
Proof. unfold dart_weight. rewrite (FlagSquareWalk.FlagSquareWalk.second_positive T i d s), first_corner. apply PolygonWalkWeight.hit. Defined.
Local Definition third_weight : wt z2=1.
Proof. unfold dart_weight. rewrite (FlagSquareWalk.FlagSquareWalk.third_negative T i d s). reflexivity. Defined.
Local Definition fourth_weight : wt z3=1.
Proof. unfold dart_weight. rewrite (FlagSquareWalk.FlagSquareWalk.fourth_positive T i d s). apply PolygonWalkWeight.miss. exact last_corner. Defined.
Local Definition side_weight (u:E) : (wt (out s (inr u)))^=1.
Proof. unfold dart_weight. rewrite stops. reflexivity. Defined.
Local Definition corner_weight (u:C) : wt (out s (inl u))=vw u.
Proof. unfold dart_weight. rewrite (starts u). exact (ap vw (c s u)). Defined.
Local Notation next_corner := (after_side v fst (out s)).
Local Definition true_walk_weight :
  ap (polygon_collapse wt) (arc s (coeq (inr normal)))=loop.
Proof.
  rewrite SquareTour.SquareTour.half_at. refine (corrected_half_weight v fst (out s) (c s) (m s) wt 4 _ _ _ @ _).
  pose (u:=v (out s (inr normal))).
  change ((wt (out s (inr normal)))^ @ (wt (out s (inl u)) @
    ((wt (out s (inr (fst (out s (inl u))))))^ @ (wt (out s (inl (next_corner u))) @ 1)))=loop).
  rewrite !side_weight, !corner_weight. unfold u. rewrite enters.
  rewrite (PolygonWalkWeight.hit anchor dv), (PolygonWalkWeight.miss anchor dv _ (fst (PolygonTourSigns.PolygonTourSigns.square_no_return T i s anchor))).
  hott_simpl.
Defined.
Local Notation sl := (FlagNormalChart.FlagNormalChart.f Bool P).
Local Notation sr := (FlagNormalChart.FlagNormalChart.g Bool P).
Local Notation weightSmall := (@polygon_collapse _ _ sl sr (wt o lab)).
Local Definition one_join_segment (b:Bool) : ap weightSmall (FlagNormalChart.FlagNormalChart.ascend Bool P b q)
  = (wt (lab ((b,q),true)))^ @ wt (lab ((b,q),false)).
Proof.
  unfold FlagNormalChart.FlagNormalChart.ascend, FlagNormalChart.FlagNormalChart.climb. rewrite ap_pp, ap_V. unfold polygon_collapse.
  rewrite (Coeq_rec_beta_cglue (f:=sl) (g:=sr) Circle (fun _=>base) (wt o lab) ((b,q),true)),
    (Coeq_rec_beta_cglue (f:=sl) (g:=sr) Circle (fun _=>base) (wt o lab) ((b,q),false)).
  reflexivity.
Defined.
Local Definition four_dart_weight : ap (polygon_collapse wt) normal_four_darts=loop.
Proof.
  pose (j:=FlagNormalChart.FlagNormalChart.ascend Bool P true q @ (FlagNormalChart.FlagNormalChart.ascend Bool P false q)^).
  change (ap (polygon_collapse wt) (ap recode j)=loop).
  rewrite <- (ap_compose recode (polygon_collapse wt) j).
  pose (h:=PolygonWalkWeight.weight_reindex lab ns (FlagNormalChart.FlagNormalChart.source_square T i d) (FlagNormalChart.FlagNormalChart.target_square T i d) wt).
  refine (ap_homotopic h j @ _).
  change (1 @ ap weightSmall j @ 1=loop).
  unfold j. rewrite ap_pp, ap_V, !one_join_segment, first_weight, second_weight, third_weight, fourth_weight.
  hott_simpl.
Defined.
Local Definition flag_weight (r:ns (inr (inl false))=end_node) :
  ap (polygon_collapse wt) (normal_four_darts @ ap coeq r)=loop.
Proof.
  rewrite ap_pp, four_dart_weight, <- (ap_compose coeq (polygon_collapse wt) r), (ap_const r base).
  apply concat_p1.
Defined.
End Flag.
Local Definition graph_one_type : IsTrunc 1 G.
Proof. simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  exact (transport (fun X => IsTrunc 1 X) (path_universe_uncurried (SquareTour.SquareTour.circle T i t)) istrunc_Circle).
Defined.
Definition flagged_square_half (d:W.M.diagonals T) (r : FlagNormalChart.FlagNormalChart.nodes T i d (inr (inl false))=end_node d) :
  arc s (coeq (inr (FlagNormalChart.FlagNormalChart.normal_side T i d true))) = normal_four_darts d @ ap coeq r.
Proof.
  pose proof graph_one_type as truncG. simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  pose (x:=v (FlagSquareWalk.FlagSquareWalk.first_flag T i d q)). pose (decV:=decidable_corner t).
  pose (w:=dart_weight v (bit s) x decV).
  pose (eqv:=Build_Equiv G Circle (polygon_collapse w) (marked_collapse_equiv x decV t)).
  apply (equiv_inj (equiv_ap' eqv _ _)).
  exact (true_walk_weight d decV @ (flag_weight d decV r)^).
Defined.
End Square.
End FlagSquareArc.
