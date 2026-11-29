From HoTT Require Import Basics Types HSet Truncations HFiber Colimits.Coeq.
From HoTT.Spaces Require Import Finite.
Require Import TorsorCoordinates TorsorInduction SignedFlags DiagonalCharts EquatorPolygon.
Require PolygonTurns PolygonSemicircles DiagonalPolygonOrientation AxisPolygonPeriod.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalPolygonPeriod.
Module Hx := DiagonalPolygonOrientation.DiagonalPolygonOrientation.
Module W := PolygonTurns.PolygonTurns.
Module A := AxisPolygonPeriod.AxisPolygonPeriod.
Module R := W.R.
Module M := W.M.
Module D := W.D.

Section Marked.
Context `{Univalence} (T:R.base) (d:M.diagonals T) (s:D.poles T d).
Local Existing Instance D.finite_poles.
Local Existing Instance D.finite_axes.
Local Notation I := (R.axes T).
Local Instance dec_axis : DecidablePaths I := @decidablepaths_finite _ I (D.finite_axes T).
Local Notation Sides := (D.poles T d).
Local Notation L := (R.signs T).
Local Notation side := (D.side_at T d).
Local Notation axes := (D.axes_inhabited T).
Local Notation others := (D.others_exist T).
Local Notation C := (hex_corners others L side).
Local Notation E := (hex_sides axes L side).
Local Notation Flags := (hex_flags axes others L side).
Local Notation next := (W.axis_cycle T s.1).
Local Notation nj := (W.cycle_other T s.1).
Local Notation src := (Hx.corner_of T d).
Local Notation dst := (Hx.side_of_flag T d).
Local Notation bit := (Hx.flag_bit T d s).
Local Notation out := (Hx.hex_outgoing T d s).
Local Notation minority := (Hx.minority_axis T d s).
Local Notation value := (Hx.face_at T d).
Local Notation ebool := (Hx.center_bit T d s s).
Local Definition opposite (a:Sides) := ebool^-1 (negb (ebool a)).
Local Definition opposite_twice (a:Sides) : opposite (opposite a)=a.
Proof. unfold opposite. rewrite eisretr. refine (_ @ eissect ebool a).
  apply ap. destruct (ebool a); reflexivity.
Defined.
Local Definition opposite_spec a b (h:a<>b) : b=opposite a.
Proof.
  apply (equiv_inj ebool). unfold opposite. rewrite eisretr. apply negb_ne.
  intro p. exact (h (equiv_inj ebool p^)).
Defined.
Definition sign_flip_rule (i:I) (u:L i) : side i (A.negate_sign T i u)=opposite (side i u).
Proof.
  apply opposite_spec. intro p.
  pose proof (equiv_inj (D.orientation_at_vertex T d i) p) as h.
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  pose proof (ap (fun v:L i => snd (v.1.1 t)) h) as z.
  exact (not_fixed_negb _ z^).
Defined.
Local Definition flip_mixed {J:Type} `{Finite.Finite J} (inh:merely J) (idx:J->I) (g:forall j, L (idx j))
   (h: consensus inh (fun j => side (idx j) (g j))=inr tt) :
   consensus inh (fun j => side (idx j) (A.negate_sign T (idx j) (g j)))=inr tt.
Proof.
  apply (Hx.mixed inh _)^-1. intros [b q]. apply (Hx.mixed inh _ h). exists (opposite b). intro j.
  refine ((opposite_twice _)^ @ ap opposite ((sign_flip_rule _ _)^ @ q j)).
Defined.
Definition flip_corner (x:C) : C :=
  ((x.1.1;fun j => A.negate_sign T j.1 (x.1.2 j));flip_mixed (others x.1.1) pr1 x.1.2 x.2).
Definition flip_side (x:E) : E :=
  (fun j => A.negate_sign T j (x.1 j);flip_mixed axes idmap x.1 x.2).
Definition flip_flag (z:Flags) : Flags :=
  ((fun j => A.negate_sign T j (fst z.1 j),snd z.1);((flip_corner (src z)).2,(flip_side (dst z)).2)).

Local Definition corner_key (x:C) : I * Sides := (x.1.1,side (next x.1.1) (x.1.2 (nj x.1.1))).
Local Definition side_key (x:E) : I * Sides := (minority x,value x.1 (minority x)).
Local Definition index_pos (z:Flags) (h:bit z=true) : snd z.1=next (minority (dst z)).
Proof.
  set (f := dst z).
  pose (k := (Hx.side_product T d s z).2).
  exact (ap pr1 (@equiv_inj _ _ (Hx.mark_equiv T d s f) _ k (nj (minority f)) (h @ (Hx.first_mark T d s f)^))).
Defined.
Local Definition index_neg (z:Flags) (h:bit z=false) : snd z.1=next (next (minority (dst z))).
Proof.
  set (f := dst z). pose (j := minority f). pose (k := (Hx.side_product T d s z).2).
  refine (ap pr1 (@equiv_inj _ _ (Hx.mark_equiv T d s f) _ k (W.complement T j (nj j))
    (h @ (Hx.second_mark T d s f)^)) @ W.cycle_third T s.1 j).
Defined.
Local Definition up (x:I*Sides) := (next (next (fst x)),opposite (snd x)).
Local Definition down (x:I*Sides) := (next (next (fst x)),snd x).
Local Definition corner_to_side (z:Flags) (h:bit z=true) : side_key (dst z) = up (corner_key (src z)).
Proof.
  set (m := snd z.1). set (f := dst z). set (j := minority f).
  pose proof (index_pos z h) as r. change (m=next j) in r.
  apply path_prod.
  - exact ((ap (next o next) r @ W.cycle_three T s.1 j)^).
  - apply opposite_spec. change (value f.1 (next m) <> value f.1 j).
    apply ((Hx.unique_color T d s f).2 (next m)). rewrite r. exact (Hx.twice_free T d s j).
Defined.
Local Definition side_to_corner (z:Flags) (h:bit z=false) : corner_key (src z)=down (side_key (dst z)).
Proof.
  apply path_prod. 1: exact (index_neg z h).
  exact (ap (value (dst z).1) (ap next (index_neg z h) @ W.cycle_three T s.1 (minority (dst z)))).
Defined.
Local Definition forward (x:C) : E := dst (out (inl x)).
Local Definition finish (x:E) : C := src (out (inr x)).
Local Definition forward_key (x:C) : side_key (forward x)=up (corner_key x).
Proof.
  pose (b := @center _ (Hx.positive T d s x)).
  exact (corner_to_side b.1 (snd b.2) @ ap (up o corner_key) (fst b.2)).
Defined.
Local Definition finish_key (x:E) : corner_key (finish x)=down (side_key x).
Proof.
  pose (b := @center _ (Hx.negative T d s x)).
  exact (side_to_corner b.1 (snd b.2) @ ap (down o side_key) (fst b.2)).
Defined.
Local Definition progress (x:I*Sides) := (next (fst x),opposite (snd x)).
Local Definition advance_corner (x:C) : corner_key (finish (forward x))=progress (corner_key x).
Proof.
  refine (finish_key (forward x) @ ap down (forward_key x) @ _).
  apply path_prod; [exact (W.cycle_three T s.1 (next (fst (corner_key x))))|reflexivity].
Defined.
Local Definition advance_side (x:E) : side_key (forward (finish x))=progress (side_key x).
Proof.
  refine (forward_key (finish x) @ ap up (finish_key x) @ _).
  apply path_prod; [exact (W.cycle_three T s.1 (next (fst (side_key x))))|reflexivity].
Defined.
Local Definition half (x:I*Sides) := (fst x,opposite (snd x)).
Local Definition triple_progress (x:I*Sides) : progress (progress (progress x))=half x.
Proof. apply path_prod; [exact (W.cycle_three T s.1 (fst x))|exact (opposite_twice (opposite (snd x)))]. Defined.
Local Definition corner_flip_key (x:C) : corner_key (flip_corner x)=half (corner_key x).
Proof. apply path_prod; [reflexivity|apply sign_flip_rule]. Defined.
Local Definition side_flip_key (x:E) : side_key (flip_side x)=half (side_key x).
Proof.
  assert (r : minority (flip_side x)=minority x).
  { refine (ap pr1 (@contr _ (Hx.unique_minority I Sides (Hx.axes_three T) (Hx.poles_bool T d s)
       (value (flip_side x).1) (Hx.mixed axes _ (flip_side x).2)) (minority x;_))).
    intros k n h. apply ((Hx.unique_color T d s x).2 k n).
    refine ((opposite_twice _)^ @ ap opposite (_ @ h @ _) @ opposite_twice _).
    - exact (sign_flip_rule _ _)^.
    - exact (sign_flip_rule _ _). }
  apply path_prod. 1: exact r.
  refine (ap (value (flip_side x).1) r @ sign_flip_rule _ _).
Defined.

Local Definition edge_value (m:I) (u:forall j:other_axis I m,L j.1) (j:other_axis I m) := side j.1 (u j).
Local Definition opposite_edge_values (x:C) :
  edge_value x.1.1 x.1.2 (nj x.1.1) <> edge_value x.1.1 x.1.2 (W.complement T x.1.1 (nj x.1.1)).
Proof.
  destruct x as [[m u] h]. intro e. apply (Hx.mixed (others m) (edge_value m u) h).
  set (j := nj m). exists (edge_value m u j). intro k.
  destruct (dec (k.1=j.1)) as [p|p].
  - exact (ap (edge_value m u) (path_sigma_hprop k j p)).
  - exact (ap (edge_value m u) (W.complement_exhaust T m j k (fun h => p (ap pr1 h))) @ e^).
Defined.
Local Definition corner_injective {x y:C} (h:corner_key x=corner_key y) : x=y.
Proof.
  destruct x as [[m u] hu], y as [[n v] hv]. pose proof (ap fst h) as e. change (m = n) in e. destruct e.
  pose proof (ap snd h) as r. change (edge_value m u (nj m)=edge_value m v (nj m)) in r.
  apply path_sigma_hprop, (ap (exist _ m)), path_forall. intro k. apply (equiv_inj (D.orientation_at_vertex T d k.1)).
  change (edge_value m u k=edge_value m v k).
  destruct (dec (k.1=(nj m).1)) as [p|p].
  - rewrite (path_sigma_hprop k (nj m) p). exact r.
  - rewrite (W.complement_exhaust T m (nj m) k (fun h => p (ap pr1 h))).
    exact (opposite_spec _ _ (opposite_edge_values ((m;u);hu)) @ ap opposite r @
      (opposite_spec _ _ (opposite_edge_values ((m;v);hv)))^).
Defined.
Local Definition side_injective {x y:E} (h:side_key x=side_key y) : x=y.
Proof.
  pose proof (ap fst h) as m. change (minority x=minority y) in m.
  pose proof (ap snd h) as c. change (value x.1 (minority x)=value y.1 (minority y)) in c.
  apply path_sigma_hprop, path_forall. intro k. apply (equiv_inj (D.orientation_at_vertex T d k)).
  change (value x.1 k=value y.1 k). destruct (dec (k=minority x)) as [e|n].
  - rewrite e. exact (c @ ap (value y.1) m^).
  - assert (n' : k<>minority y) by (intro q; exact (n (q @ m^))).
    refine (opposite_spec _ _ _ @ ap opposite c @ (opposite_spec _ _ _)^).
    + intro q. exact ((Hx.unique_color T d s x).2 k n q^).
    + intro q. exact ((Hx.unique_color T d s y).2 k n' q^).
Defined.
Local Definition advance3 {X : Type} (key : X -> I * Sides) (go : X -> X) (sign : X -> X)
  (inj : forall a b, key a=key b -> a=b) (g:forall a,key (go a)=progress (key a))
  (f:forall a,key (sign a)=half (key a)) (a:X) : go (go (go a))=sign a.
Proof.
  apply inj. exact (g (go (go a)) @ ap progress (g (go a)) @ ap (progress o progress) (g a) @ triple_progress _ @ (f a)^).
Defined.
Local Definition node (x:C + E) : C + E := match x with inl v => inr (forward v) | inr u => inl (finish u) end.
Definition node_is_incidence (x:C + E) : node x = PolygonSemicircles.polygon_next src dst out x.
Proof. destruct x; reflexivity. Defined.
Local Opaque forward finish.
Definition hex_node_half (x:C + E) : node (node (node (node (node (node x)))))=functor_sum flip_corner flip_side x.
Proof.
  destruct x as [v|u].
  - exact (@ap C (C + E) (@inl C E) _ _ (advance3 corner_key (finish o forward) flip_corner
       (@corner_injective) advance_corner corner_flip_key v)).
  - exact (@ap E (C + E) (@inr C E) _ _ (advance3 side_key (forward o finish) flip_side
       (@side_injective) advance_side side_flip_key u)).
Defined.
End Marked.
End DiagonalPolygonPeriod.
