Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations HFiber Colimits.Coeq.
From HoTT.Spaces.Finite Require Import Fin.
Require Import TorsorCoordinates TorsorInduction SignedFlags AxisCharts EquatorPolygon.
Require PolygonTurns PolygonSemicircles.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module AxisPolygonOrientation.
Module W := PolygonTurns.PolygonTurns.
Module R := W.R.
Module OA := W.OA.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

Local Definition distinct (i j k : OA.axis) :=
  negb (orb (BinaryOctahedral.BinaryOctahedral.eqb i j) (orb (BinaryOctahedral.BinaryOctahedral.eqb i k) (BinaryOctahedral.BinaryOctahedral.eqb j k))).
Local Definition orientation_swapped (u v w : OA.vertex) :
  R.positive_frame u w v = if distinct (fst u) (fst v) (fst w) then negb (R.positive_frame u v w) else false.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex u. OA.each_vertex v. OA.each_vertex w. reflexivity. Qed.
Local Definition orientation_reversed (u v w : OA.vertex) :
  R.positive_frame u v (OA.antipode w) = if distinct (fst u) (fst v) (fst w) then negb (R.positive_frame u v w) else false.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex u. OA.each_vertex v. OA.each_vertex w. reflexivity. Qed.
Local Definition distinct_spec {i j k : OA.axis} (h : i<>j) (d : i<>k) (e : j<>k) : distinct i j k=true.
Proof. unfold distinct, BinaryOctahedral.BinaryOctahedral.eqb. destruct (dec (i=j)), (dec (i=k)), (dec (j=k)); try contradiction; reflexivity. Defined.
Local Definition bit_equiv (f : Bool -> Bool) (h : forall b, f (negb b)=negb (f b)) : IsEquiv f.
Proof.
  pose (v := f true). pose (g := DiagonalCharts.RotatingDiagonal.sign_permutation v).
  refine (isequiv_homotopic' g _). intros [|].
  - change (BinaryOctahedral.BinaryOctahedral.eqb true v=v). destruct v; reflexivity.
  - change (BinaryOctahedral.BinaryOctahedral.eqb false v=f false). rewrite (h true). change (BinaryOctahedral.BinaryOctahedral.eqb false v=negb v). destruct v; reflexivity.
Defined.

Section Marked.
Context `{Univalence} (T : R.base) (i : R.axes T) (s : R.signs T i).
Local Notation J := (other_axis (R.axes T) i).
Local Notation L j := (R.signs T (pr1 j)).
Local Notation U := (square_sides (R.signs T) i).
Local Notation V := (square_corners (R.signs T) i).
Local Notation D := (square_flags (R.signs T) i).
Local Definition bar := W.complement T i.
Definition flag_bit (d : D) : Bool := W.orientation T s.1 ((fst d (snd d)).1) ((fst d (bar (snd d))).1).
Local Definition sign_chart (r : T.1.1) (j : R.axes T) : R.signs T j <~> Bool.
Proof.
  refine (_ oE equiv_functor_hfiber (f:=R.forget_sign T) (g:=fst) (h:=W.signed_chart T r)
    (k:=W.axis_chart T r) (fun _ => idpath) j).
  set (k := W.axis_chart T r j). snapply equiv_adjointify.
  - exact (fun x => snd x.1).
  - exact (fun b => ((k,b);1)).
  - reflexivity.
  - intros [[l b] p]. apply path_sigma_hprop, path_prod; [exact p^ | reflexivity].
Defined.
Local Definition coord_axis (r : T.1.1) {j : R.axes T} (p : R.signs T j) : fst (p.1.1 r) = j.1 r :=
  ap (W.axis_chart T r) p.2.
Local Definition frame_distinct (q : T.1.1) (j : J) (a : L j) (b : L (bar j)) :
  distinct (fst (s.1.1 q)) (fst (a.1.1 q)) (fst (b.1.1 q))=true.
Proof.
  rewrite (coord_axis q s), (coord_axis q a), (coord_axis q b). apply distinct_spec.
  - exact (W.axis0 T i j q).
  - exact (W.axis0 T i (bar j) q).
  - intro h. apply (W.complement_apart T i j), path_sigma_hprop. exact (equiv_inj (W.axis_chart T q) h^).
Defined.
Local Definition third_bit (j : J) (a : L j) : L (bar j) -> Bool := fun b => W.orientation T s.1 a.1 b.1.
Local Definition third_bit_equiv (j : J) (a : L j) : IsEquiv (third_bit j a).
Proof.
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro q.
  pose (phase := fun b => R.positive_frame (s.1.1 q) (a.1.1 q) ((bar j).1.1 q,b)).
  assert (eqv : IsEquiv phase).
  { apply bit_equiv. intro b. unfold phase.
    pose (z := (sign_chart q (bar j).1)^-1 b). pose proof (frame_distinct q j a z) as dp.
    rewrite (coord_axis q z) in dp.
    pose proof (orientation_reversed (s.1.1 q) (a.1.1 q) ((bar j).1.1 q,b)) as h.
    change (R.positive_frame (s.1.1 q) (a.1.1 q) ((bar j).1.1 q,negb b) =
      if distinct (fst (s.1.1 q)) (fst (a.1.1 q)) ((bar j).1.1 q)
      then negb (R.positive_frame (s.1.1 q) (a.1.1 q) ((bar j).1.1 q,b)) else false) in h.
    rewrite dp in h. exact h. }
  refine (isequiv_homotopic' (Build_Equiv _ _ phase eqv oE sign_chart q (bar j).1) _).
  intro b. refine (_ @ W.orientation_at T s.1 a.1 b.1 q).
  change (R.positive_frame (s.1.1 q) (a.1.1 q) ((bar j).1.1 q,snd (b.1.1 q)) =
    R.positive_frame (s.1.1 q) (a.1.1 q) (b.1.1 q)).
  rewrite <- (coord_axis q b). reflexivity.
Defined.

Local Instance axis_dec : DecidablePaths (R.axes T) := AxisCharts.RotatingChart.axes_decidable T.
Local Definition axis_pair (j : J) : Bool <~> J.
Proof.
  refine (equiv_adjointify (fun b : Bool => if b then bar j else j)
    (fun k => if dec (k.1=j.1) then false else true) _ _).
  - intro k. destruct (dec (k.1=j.1)) as [p|n].
    + symmetry. apply path_sigma_hprop. exact p.
    + symmetry. apply W.complement_exhaust. exact (fun p => n (ap pr1 p)).
  - intros [|].
    + destruct (dec ((bar j).1=j.1)) as [p|n]; [|reflexivity].
      contradiction (W.complement_apart T i j (path_sigma_hprop _ _ p)).
    + destruct (dec (j.1=j.1)) as [p|n]; [reflexivity|contradiction (n 1)].
Defined.
Local Definition side_chart (j : J) : U <~> (L j * L (bar j)) :=
  equiv_bool_forall_prod (fun b => L (axis_pair j b)) oE
    equiv_functor_forall_pb (P:=fun z:J => L z) (axis_pair j).
Local Definition side_bit_chart (j : J) : U <~> (L j * Bool).
Proof.
  refine (_ oE side_chart j).
  refine (equiv_adjointify (fun z : L j * L (bar j) => (fst z, third_bit j (fst z) (snd z)))
    (fun z : L j * Bool => (fst z, (Build_Equiv _ _ _ (third_bit_equiv j (fst z)))^-1 (snd z))) _ _).
  - intros [a b]. apply path_prod; [reflexivity|]. exact (eisretr (Build_Equiv _ _ _ (third_bit_equiv j a)) b).
  - intros [a b]. apply path_prod; [reflexivity|]. exact (eissect (Build_Equiv _ _ _ (third_bit_equiv j a)) b).
Defined.
Local Definition bit_swap (u : U) (j : J) : flag_bit (u,bar j)=negb (flag_bit (u,j)).
Proof.
  change (W.orientation T s.1 (u (bar j)).1 (u (bar (bar j))).1 = negb (W.orientation T s.1 (u j).1 (u (bar j)).1)).
  unfold bar. rewrite (W.complement_squared T i j). simple refine (Trunc_rec _ (torsor_inhabited T)). intro q.
  rewrite <- (W.orientation_at T s.1 (u (bar j)).1 (u j).1 q), <- (W.orientation_at T s.1 (u j).1 (u (bar j)).1 q).
  unfold W.frame_value. rewrite orientation_swapped, (frame_distinct q j (u j) (u (bar j))). reflexivity.
Defined.
Local Definition bit_on_axes (u : U) : J <~> Bool.
Proof.
  refine (Build_Equiv _ _ (fun j => flag_bit (u,j)) _).
  simple refine (Trunc_rec _ (DiagonalCharts.RotatingDiagonal.others_exist T i)). intro j.
  refine (@cancelR_isequiv _ _ _ (axis_pair j) _ (equiv_isequiv (axis_pair j)) _).
  apply bit_equiv. intros [|].
  - change (flag_bit (u,j)=negb (flag_bit (u,bar j))). rewrite bit_swap. destruct (flag_bit (u,j)); reflexivity.
  - exact (bit_swap u j).
Defined.
Local Definition corner_of (x : D) : V := (snd x; fst x (snd x)).
Local Definition corner_bit : D <~> (V * Bool).
Proof.
  refine (equiv_adjointify (fun x : D => (corner_of x,flag_bit x))
    (fun x : V * Bool => ((side_bit_chart (fst x).1)^-1 ((fst x).2, snd x),(fst x).1)) _ _).
  - intros [[j a] b]. apply path_prod.
    + apply (ap (exist (fun z:J => L z) j)). exact (ap fst (eisretr (side_bit_chart j) (a,b))).
    + exact (ap snd (eisretr (side_bit_chart j) (a,b))).
  - intros [u j]. apply path_prod; [|reflexivity]. exact (eissect (side_bit_chart j) u).
Defined.
Local Definition edge_bit : D <~> (U * Bool).
Proof. refine (equiv_adjointify (fun x : D => (fst x,flag_bit x))
  (fun y : U * Bool => (fst y,(bit_on_axes (fst y))^-1 (snd y))) _ _).
  - intros [u b]. apply path_prod; [reflexivity|exact (eisretr (bit_on_axes u) b)].
  - intros [u j]. apply path_prod; [reflexivity|exact (eissect (bit_on_axes u) j)].
Defined.
Local Definition positive (x : V) : Contr (EquatorPolygon.marked_corner corner_of flag_bit x).
Proof.
  refine (@contr_equiv' (hfiber corner_bit (x,true)) _ (equiv_functor_sigma_id (fun d => (equiv_path_prod (corner_bit d) (x,true))^-1%equiv)) _).
Defined.
Local Definition negative (x : U) : Contr (EquatorPolygon.marked_side fst flag_bit x).
Proof.
  refine (@contr_equiv' (hfiber edge_bit (x,false)) _ (equiv_functor_sigma_id (fun d => (equiv_path_prod (edge_bit d) (x,false))^-1%equiv)) _).
Defined.
Definition square_outgoing := outgoing_from_marks corner_of fst flag_bit positive negative.
Definition square_directed := PolygonSemicircles.directed_incidence_chart corner_of fst square_outgoing
  (outgoing_corner corner_of fst flag_bit positive negative) (outgoing_side corner_of fst flag_bit positive negative).
End Marked.
End AxisPolygonOrientation.
