Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet HFiber Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import TorsorCoordinates TorsorInduction SignedFlags EquatorPolygon DiagonalCharts.
Require PolygonTurns PolygonSemicircles AxisPolygonOrientation.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalPolygonOrientation.
Module W := PolygonTurns.PolygonTurns.
Module R := W.R.
Module M := W.M.
Module D := DiagonalCharts.RotatingDiagonal.

Local Definition uniform {A S : Type} (f : A -> S) := {s : S & forall a, f a=s}.
Local Definition mixed `{Funext} {A S : Type} `{Finite A, Finite S}
  (inh : merely A) (f : A -> S) : (consensus inh f = inr tt) <~> (~ uniform f).
Proof.
  apply equiv_iff_hprop. all: unfold consensus; destruct (DiagonalCharts.test inh f) as [y|n].
  - intro p. contradiction (inl_ne_inr _ _ p).
  - exact (fun _ => n).
  - intro k. contradiction (k y).
  - reflexivity.
Defined.
Local Definition minority {I S : Type} (f : I -> S) := {j : I & forall k, k<>j -> f k<>f j}.
Local Definition unique_minority `{Univalence} (I S : Type) (i : merely (Axis <~> I))
    (s : merely (Bool <~> S)) (f : I -> S) (h : ~ uniform f) : Contr (minority f).
Proof.
  revert f h. simple refine (Trunc_rec _ i). clear i. intro i.
  simple refine (Trunc_rec _ s). clear s. intro s.
  revert I i. snapply equiv_induction. revert S s. snapply equiv_induction.
  intro f. assert (d : SignedFlags.paint (SignedFlags.bits (f x0) (f x1) (f x2)) = f).
  { apply path_forall. intros []; reflexivity. }
  rewrite <- d. destruct (f x0), (f x1), (f x2); intro h.
  all: try solve [exfalso; apply h; first [exists true|exists false]; intros []; reflexivity].
  all: try solve [exfalso; apply h; exists false; intros []; reflexivity].
  all: repeat match goal with |- Contr (minority ?g) =>
    let ok := fresh in first [assert (ok : forall k, k<>x0 -> g k<>g x0) by (intros [] n e; first [discriminate e|exact (n 1)]);
      refine (Build_Contr _ (x0;ok) _)
      | assert (ok : forall k, k<>x1 -> g k<>g x1) by (intros [] n e; first [discriminate e|exact (n 1)]);
        refine (Build_Contr _ (x1;ok) _)
      | assert (ok : forall k, k<>x2 -> g k<>g x2) by (intros [] n e; first [discriminate e|exact (n 1)]);
        refine (Build_Contr _ (x2;ok) _) ] end.
  all: intros [j d0]; apply path_sigma_hprop; destruct j; first [reflexivity |
    exfalso; first [apply (d0 x0); [discriminate|reflexivity] | apply (d0 x1); [discriminate|reflexivity]
     | apply (d0 x2); [discriminate|reflexivity]]].
Defined.

Section Marked.
Context `{Univalence} (T : R.base) (d : M.diagonals T) (pole : D.poles T d).
Local Notation I := (R.axes T).
Local Notation Sides := (D.poles T d).
Local Notation L := (R.signs T).
Local Notation side := (D.side_at T d).
Local Notation axes := (D.axes_inhabited T).
Local Notation others := (D.others_exist T).
Local Existing Instance D.finite_poles.
Local Existing Instance D.finite_axes.
Local Instance dec_side : DecidablePaths Sides := @decidablepaths_finite _ Sides (D.finite_poles T d).
Local Notation V := (hex_corners others L side).
Local Notation E := (hex_sides axes L side).
Local Notation Darts := (hex_flags axes others L side).
Local Notation next := (W.axis_cycle T pole.1).
Local Notation nj := (W.cycle_other T pole.1).

Local Definition corner_of (x : Darts) : V :=
  ((snd x.1;fun j => fst x.1 j.1);fst x.2).
Local Definition side_of_flag (x : Darts) : E := (fst x.1;snd x.2).
Local Definition face_at (f : forall j, L j) (k:I) := side k (f k).
Definition flag_bit (x : Darts) := BinaryOctahedral.BinaryOctahedral.eqb (face_at (fst x.1) (snd x.1)) (face_at (fst x.1) (next (snd x.1))).

Local Definition extend (m:I) (u:forall j:other_axis I m, L j.1) (a:L m) (k:I) : L k :=
  match dec (k=m) with inl p => transport L p^ a | inr n => u (k;n) end.
Local Definition extend_center m u a : extend m u a m=a.
Proof. unfold extend. destruct (dec (m=m)) as [p|n].
  - rewrite (path_ishprop p 1). reflexivity.
  - contradiction (n 1).
Defined.
Local Definition extend_away m u a (j:other_axis I m) : extend m u a j.1=u j.
Proof. destruct j as [j ne]. unfold extend. cbn. destruct (dec (j=m)) as [e|e]; [contradiction|].
  rewrite (path_ishprop e ne). reflexivity.
Defined.
Local Definition complete (x:V) (a:L x.1.1) : Darts.
Proof.
  destruct x as [[m u] h]. pose (f := extend m u a).
  exists (f,m). split.
  - change (DiagonalCharts.edge_color others L side m (fun j => f j.1)=inr tt).
    refine (ap (DiagonalCharts.edge_color others L side m) _ @ h). apply path_forall. intro j. exact (extend_away m u a j).
  - apply (mixed axes (face_at f))^-1. intros [v p].
    apply (mixed (others m) (fun j => side j.1 (u j)) h). exists v. intro j.
    exact ((ap (side j.1) (extend_away m u a j))^ @ p j.1).
Defined.
Local Definition complete_corner (x:V) (a:L x.1.1) : corner_of (complete x a)=x.
Proof.
  destruct x as [[m u] h]. apply path_sigma_hprop. apply (ap (exist _ m)), path_forall. intro j. exact (extend_away m u a j).
Defined.
Local Definition recover_flag (z:Darts) : complete (corner_of z) (fst z.1 (snd z.1)) = z.
Proof.
  destruct z as [[f m] [he hf]]. apply path_sigma_hprop, path_prod; [|reflexivity]. apply path_forall.
  intro k. destruct (dec (k=m)) as [p|n].
  - destruct p. apply extend_center.
  - exact (extend_away m (fun j => f j.1) (f m) (k;n)).
Defined.

Local Definition poles_bool : merely (Bool <~> Sides).
Proof.
  destruct T as [Y h]. clear pole. revert d. simple refine (Trunc_ind (fun h => forall d : M.diagonals (Y;h),
       merely (Bool <~> D.poles (Y;h) d)) _ h).
  intros p. destruct p. intro j. exact (tr ((D.pole_chart j)^-1%equiv)).
Defined.
Local Definition axes_three : merely (Axis <~> I).
Proof.
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro r.
  exact (tr ((W.axis_chart T r)^-1 oE SignedFlags.three_axes^-1)%equiv).
Defined.
Local Definition center_bit (s:Sides) : Sides <~> Bool.
Proof.
  refine (Build_Equiv _ _ (fun x : Sides => @BinaryOctahedral.BinaryOctahedral.eqb _ dec_side x s) _).
  refine (Trunc_rec (fun e => _) poles_bool).
  refine (isequiv_homotopic' (D.sign_permutation (e^-1 s) oE e^-1) _). intro y.
  change (@BinaryOctahedral.BinaryOctahedral.eqb Bool decidable_paths_bool (e^-1 y) (e^-1 s) = @BinaryOctahedral.BinaryOctahedral.eqb _ dec_side y s). unfold BinaryOctahedral.BinaryOctahedral.eqb.
  destruct (@dec _ (@dec_paths _ dec_side y s)) as [p|n],
    (@dec _ (@dec_paths _ decidable_paths_bool (e^-1 y) (e^-1 s))) as [q|m]; try reflexivity.
  - contradiction (m (ap e^-1 p)).
  - contradiction (n (equiv_inj e^-1%equiv q)).
Defined.
Local Definition corner_phase (x : V) : L x.1.1 <~> Bool :=
  center_bit (side (next x.1.1) (x.1.2 (nj x.1.1))) oE D.orientation_at_vertex T d x.1.1.
Local Definition phase_of_completed (x:V) (a:L x.1.1) : flag_bit (complete x a) = corner_phase x a.
Proof. destruct x as [[m u] h]. unfold flag_bit, face_at, corner_phase. cbn [complete].
  change (BinaryOctahedral.BinaryOctahedral.eqb (side m (extend m u a m)) (side (next m) (extend m u a (next m))) =
    BinaryOctahedral.BinaryOctahedral.eqb (side m a) (side (next m) (u (nj m)))).
  rewrite extend_center, (extend_away m u a (nj m)). reflexivity.
Defined.
Local Definition corner_product : Darts <~> {x:V & L x.1.1}.
Proof.
  refine (equiv_adjointify (fun z:Darts => (corner_of z;fst z.1 (snd z.1)))
    (fun x => complete x.1 x.2) _ recover_flag).
  intros [x a]. refine (path_sigma' (fun y:V => L y.1.1) (complete_corner x a) _).
  refine (transport_compose L (fun y:V => y.1.1) (complete_corner x a) _ @ _).
  destruct x as [[m u] p].
  pose (e := ap (fun y:V => y.1.1) (complete_corner ((m;u);p) a)).
  change (transport L e (extend m u a m)=a). rewrite (path_ishprop e 1). apply extend_center.
Defined.
Local Definition corner_and_bit : Darts <~> (V * Bool) :=
  equiv_sigma_prod0 _ _ oE equiv_functor_sigma_id corner_phase oE corner_product.
Local Definition positive (x:V) : Contr (EquatorPolygon.marked_corner corner_of flag_bit x).
Proof.
  exact (@contr_equiv' (hfiber corner_and_bit (x,true)) _
    (equiv_functor_sigma_id (fun z => (equiv_path_prod (corner_and_bit z) (x,true))^-1%equiv)) _).
Defined.

Local Definition two_away (u a b:Sides) (h:a<>u) (k:b<>u) : a=b.
Proof.
  simple refine (Trunc_rec _ poles_bool). intro e. apply (equiv_inj e^-1%equiv).
  assert (h' : e^-1 a <> e^-1 u) by (intro p; exact (h (equiv_inj e^-1%equiv p))).
  assert (k' : e^-1 b <> e^-1 u) by (intro p; exact (k (equiv_inj e^-1%equiv p))).
  assert (b2 : forall x y z : Bool, x<>z -> y<>z -> x=y).
  { intros [] [] [] n m; try reflexivity; first [contradiction (n 1) | contradiction (m 1)]. }
  exact (b2 (e^-1 a) (e^-1 b) (e^-1 u) h' k').
Defined.
Local Definition unique_color (f:E) : minority (face_at f.1) :=
  @center _ (unique_minority I Sides axes_three poles_bool (face_at f.1) (mixed axes (face_at f.1) f.2)).
Local Definition minority_axis (f:E) := (unique_color f).1.
Local Definition common_color (f:E) (a b:I) (h:a<>minority_axis f) (k:b<>minority_axis f) :
  face_at f.1 a=face_at f.1 b := two_away _ _ _ ((unique_color f).2 a h) ((unique_color f).2 b k).
Local Definition allowed (f:E) (m:I) :=
  DiagonalCharts.edge_color others L side m (fun j => f.1 j.1)=inr tt.
Local Definition omitted_constraint (f:E) (m:I) : allowed f m <~> (m<>minority_axis f).
Proof.
  apply equiv_iff_hprop.
  - intros h e. apply (mixed (others m) (fun j => face_at f.1 j.1) h).
    pose (j := nj m). exists (face_at f.1 j.1).
    intro k. apply common_color; rewrite <- e; [exact k.2|exact j.2].
  - intro h. apply (mixed (others m) (fun j => face_at f.1 j.1))^-1. intros [b p].
    pose (j := @exist _ (fun a:I => a<>m) (minority_axis f) (fun v => h v^)).
    pose (k := W.complement T m j).
    exact ((unique_color f).2 k.1 (fun v => W.complement_apart T m j (path_sigma_hprop k j v)) (p k @ (p j)^)).
Defined.
Local Definition side_product : Darts <~> {f:E & other_axis I (minority_axis f)}.
Proof.
  snapply equiv_adjointify.
  - intros [[f m] [he hf]]. exact ((f;hf);(m;omitted_constraint (f;hf) m he)).
  - intros [[f hf] [m h]]. exact ((f,m);((omitted_constraint (f;hf) m)^-1 h,hf)).
  - intros [[f hf] [m h]]. apply (ap (exist _ (f;hf))), path_sigma_hprop. reflexivity.
  - intros [[f m] [he hf]]. apply path_sigma_hprop. reflexivity.
Defined.
Local Definition twice_free (j:I) : next (next j) <> j.
Proof. intro h. apply (W.cycle_free T pole.1 j). exact ((ap next h)^ @ W.cycle_three T pole.1 j).
Defined.
Local Definition mark_bit (f:E) (m:other_axis I (minority_axis f)) : Bool :=
  BinaryOctahedral.BinaryOctahedral.eqb (face_at f.1 m.1) (face_at f.1 (next m.1)).
Local Definition first_mark (f:E) : mark_bit f (nj (minority_axis f))=true.
Proof.
  set (j := minority_axis f). change (BinaryOctahedral.BinaryOctahedral.eqb (face_at f.1 (next j)) (face_at f.1 (next (next j)))=true).
  pose (e := common_color f _ _ (W.cycle_free T pole.1 j) (twice_free j)).
  unfold BinaryOctahedral.BinaryOctahedral.eqb. destruct (dec (face_at f.1 (next j)=face_at f.1 (next (next j)))) as [p|n];
    [reflexivity|contradiction (n e)].
Defined.
Local Definition second_mark (f:E) : mark_bit f (W.complement T (minority_axis f) (nj (minority_axis f)))=false.
Proof.
  set (j := minority_axis f). unfold mark_bit. rewrite (W.cycle_third T pole.1 j), (W.cycle_three T pole.1 j).
  pose (e := (unique_color f).2 _ (twice_free j)). unfold BinaryOctahedral.BinaryOctahedral.eqb.
  destruct (dec (face_at f.1 (next (next j))=face_at f.1 j)) as [p|n]; [contradiction (e p)|reflexivity].
Defined.
Local Definition mark_equiv (f:E) : other_axis I (minority_axis f) <~> Bool.
Proof.
  refine (Build_Equiv _ _ (mark_bit f) _).
  pose (e := AxisPolygonOrientation.AxisPolygonOrientation.axis_pair T (minority_axis f) (nj (minority_axis f))).
  refine (@cancelR_isequiv _ _ _ e _ (equiv_isequiv e) _).
  refine (isequiv_homotopic' equiv_negb _). intros [|]; symmetry; [apply second_mark|apply first_mark].
Defined.
Local Definition side_and_bit : Darts <~> (E * Bool) := equiv_sigma_prod0 _ _ oE
  equiv_functor_sigma_id mark_equiv oE side_product.
Local Definition negative (f:E) : Contr (EquatorPolygon.marked_side side_of_flag flag_bit f).
Proof.
  exact (@contr_equiv' (hfiber side_and_bit (f,false)) _
    (equiv_functor_sigma_id (fun z => (equiv_path_prod (side_and_bit z) (f,false))^-1%equiv)) _).
Defined.
Definition hex_outgoing := outgoing_from_marks corner_of side_of_flag flag_bit positive negative.
Definition hex_directed := PolygonSemicircles.directed_incidence_chart corner_of side_of_flag hex_outgoing
  (outgoing_corner corner_of side_of_flag flag_bit positive negative)
  (outgoing_side corner_of side_of_flag flag_bit positive negative).
End Marked.
End DiagonalPolygonOrientation.
