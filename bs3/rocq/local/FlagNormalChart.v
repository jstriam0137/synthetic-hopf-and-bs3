Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Finite.Fin BAut.Bool.
From HoTT.Universes Require Import BAut.
Require RotationTorsors OctahedralOrbits OctahedralFrames FlagIncidence AxisCharts EquatorPolygon FlagNormal.
Require Import FlagCells SignedFlags TorsorCoordinates TorsorInduction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagNormalChart.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Module F := FlagIncidence.FlagIncidence.
Module N := FlagNormal.FlagNormal.
Module OA := F.OA.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

(** Subdividing every edge of a complete bipartite graph by a vertex
    gives the same join; the middle vertex is read at its right end. *)
Section Subdivision.
  Context (A B : Type).
  Local Notation D := (prod A B).
  Local Notation Nodes := (D + (A + B))%type.
  Local Notation Edges := (prod D Bool).
  Local Definition f (e : Edges) : Nodes := inl (fst e).
  Local Definition g (e : Edges) : Nodes :=
    inr (if snd e then inl (fst (fst e)) else inr (snd (fst e))).
  Definition subdivided := Coeq f g.
  Local Definition climb (v : D) (b : Bool) : @coeq _ _ f g (inl v) = coeq (g (v,b)) := cglue (v,b).
  Local Definition collapse_node (v : Nodes) : Join A B :=
    match v with inl w => joinr (snd w) | inr (inl a) => joinl a | inr (inr b) => joinr b end.
  Local Definition collapse_edge (e : Edges) : collapse_node (f e)=collapse_node (g e).
  Proof. destruct e as [[a b] [|]]; [exact (jglue a b)^ | reflexivity]. Defined.
  Local Definition compress : subdivided -> Join A B := Coeq_rec _ collapse_node collapse_edge.
  Local Definition ascend (a : A) (b : B) := (climb (a,b) true)^ @ climb (a,b) false.
  Local Definition subdivide : Join A B -> subdivided :=
    Join_rec (fun a => coeq (inr (inl a))) (fun b => coeq (inr (inr b))) ascend.
  Local Definition cap_back (v : Nodes) : subdivide (compress (coeq v))=coeq v.
  Proof. destruct v as [[a b]|[a|b]]; first [reflexivity|exact (climb (a,b) false)^]. Defined.
  Definition subdivision_join : subdivided <~> Join A B.
  Proof.
    refine (equiv_adjointify compress subdivide _ _).
    - snapply Join_ind_FlFr; [reflexivity|reflexivity|].
      intros a b. apply equiv_p1_1q. rewrite ap_idmap, (ap_compose subdivide compress).
      unfold subdivide. rewrite Join_rec_beta_jglue. unfold ascend, climb, compress.
      rewrite ap_pp, ap_V.
      rewrite (Coeq_rec_beta_cglue (f:=f) (g:=g) (Join A B) collapse_node collapse_edge ((a,b),true)),
        (Coeq_rec_beta_cglue (f:=f) (g:=g) (Join A B) collapse_node collapse_edge ((a,b),false)).
      change (((jglue a b)^)^ @ 1 = jglue a b). rewrite inv_V. apply concat_p1.
    - refine (Coeq_ind _ cap_back _). intros [[a b] [|]].
      all: rewrite (transport_paths_FlFr (f:=subdivide o compress) (g:=idmap) (cglue _)), ap_idmap,
        (ap_compose compress subdivide).
      all: unfold compress; rewrite Coeq_rec_beta_cglue.
      + change (((ap subdivide (jglue a b)^)^ @ (climb (a,b) false)^) @ climb (a,b) true=1).
        rewrite ap_V, inv_V. unfold subdivide. rewrite Join_rec_beta_jglue. unfold ascend.
        rewrite concat_pp_V, concat_Vp. reflexivity.
      + change (((1^ @ (climb (a,b) false)^) @ climb (a,b) false)=1).
        rewrite concat_1p. apply concat_Vp.
  Defined.
End Subdivision.

(** The signed face of a body diagonal identifies the two signs on any
    two coordinate axes. The inverse is obtained by reading the same
    incident face back at the original coordinate. *)
Local Definition face_roundtrip (d : M.diagonal) (v : OA.vertex) (j : OA.axis) :
  F.on_face d (F.on_face d v j) (fst v) = v.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3) j. OA.each_vertex v.
  OA.enumerate_by M.all_diag_sound d. reflexivity. Qed.

Definition diagonal_transfer `{Funext} (T : R.base) (d : M.diagonals T) (i j : R.axes T) :
  R.signs T i <~> R.signs T j.
Proof.
  refine (equiv_adjointify (fun s : R.signs T i => F.face_section T d s.1 j)
    (fun u : R.signs T j => F.face_section T d u.1 i) _ _).
  - intros [v p]. destruct p. apply path_sigma_hprop, path_sigma_hprop, path_forall.
    intro t. exact (face_roundtrip (d.1 t) (v.1 t) (i.1 t)).
  - intros [v p]. destruct p. apply path_sigma_hprop, path_sigma_hprop, path_forall.
    intro t. exact (face_roundtrip (d.1 t) (v.1 t) (j.1 t)).
Defined.

(** The positive normal, restricted to the two other coordinate axes,
    reads the two opposite signs of the marked axis. *)
Local Definition plus_axis (d : M.diagonal) (v : OA.vertex) : OA.axis :=
  let i := fst v in let j := N.cycle i in
  if BinaryOctahedral.BinaryOctahedral.eqb (F.on_face d v j) (N.component d i j) then j else N.cycle j.
Local Definition plus_nat r d v :
  plus_axis (M.act r d) (R.act r v) = R.act_axis r (plus_axis d v).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. OA.enumerate_by M.all_diag_sound d.
  OA.enumerate_by R.all_rot_sound r. reflexivity. Qed.
Local Definition plus_other d v : BinaryOctahedral.BinaryOctahedral.eqb (plus_axis d v) (fst v)=false.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. OA.enumerate_by M.all_diag_sound d. reflexivity. Qed.
Local Definition normal_at_plus d v :
  F.on_face d (N.component d (fst v) (plus_axis d v)) (fst v)=v.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. OA.enumerate_by M.all_diag_sound d. reflexivity. Qed.
Local Definition plus_at_normal d (i j:OA.axis) :
  (if BinaryOctahedral.BinaryOctahedral.eqb i j then true else BinaryOctahedral.BinaryOctahedral.eqb (plus_axis d (F.on_face d (N.component d i j) i)) j)=true.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3) j. OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3) i.
  OA.enumerate_by M.all_diag_sound d. reflexivity. Qed.

Section NormalLabels.
  Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
  Local Notation V := (R.signs T i).
  Local Notation J := (other_axis (R.axes T) i).
  Local Definition shared_axis (s : V) : R.axes T.
  Proof.
    exists (fun t => plus_axis (d.1 t) (s.1.1 t)). intros r t.
    rewrite (d.2 r t), (s.1.2 r t). apply plus_nat.
  Defined.
  Local Definition raw_other d0 v : plus_axis d0 v <> fst v.
  Proof.
    intro p. pose proof (plus_other d0 v) as x. rewrite p in x.
    assert (e : BinaryOctahedral.BinaryOctahedral.eqb (fst v) (fst v)=true).
    { unfold BinaryOctahedral.BinaryOctahedral.eqb. destruct (dec (fst v=fst v)) as [q|q]; [reflexivity|contradiction (q 1)]. }
    exact (true_ne_false (e^ @ x)).
  Defined.
  Local Definition shared (s : V) : J.
  Proof.
    exists (shared_axis s). intro q. refine (Trunc_rec _ (torsor_inhabited T)). intro t.
    exact (raw_other (d.1 t) (s.1.1 t)
      (ap (fun k : R.axes T => k.1 t) q @ (ap (fun k : R.axes T => k.1 t) s.2)^)).
  Defined.

  Definition normal_other_labels : J <~> V.
  Proof.
    pose (f := fun j : J => diagonal_transfer T d j.1 i (N.normal_sign T i d j)).
    refine (equiv_adjointify f shared _ _).
    - intro s. apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t. unfold f.
      change (F.on_face (d.1 t) (N.component (d.1 t) (i.1 t) (plus_axis (d.1 t) (s.1.1 t))) (i.1 t) = s.1.1 t).
      rewrite <- (ap (fun k : R.axes T => k.1 t) s.2). apply normal_at_plus.
    - intro j. apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t. apply BinaryOctahedral.BinaryOctahedral.eqb_sound.
      pose proof (plus_at_normal (d.1 t) (i.1 t) (j.1.1 t)) as x.
      generalize (idpath (BinaryOctahedral.BinaryOctahedral.eqb (i.1 t) (j.1.1 t))). revert x.
      generalize (BinaryOctahedral.BinaryOctahedral.eqb (i.1 t) (j.1.1 t)) at 1 3. intros [] x y.
      + contradiction (j.2 (N.labels_injective T t j.1 i (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ y)^)).
      + exact x.
  Defined.
End NormalLabels.

Section SquareLabels.
  Context `{Univalence} (Z : BAut Bool).
  Local Notation neg := (negb_baut_bool Z).
  Local Definition flip (b : Bool) (x : Z) := inhab_baut_bool_from_bool true Z x b.
  Local Definition flip_square (b : Bool) (x : Z) : flip b (flip b x)=x.
  Proof. revert x. destruct b. 1: reflexivity.
    exact (SignedAntipode.swap_twice Z).
  Defined.
  Local Definition label_fun (s : Bool + Z) : Z -> Z :=
    match s with inl b => flip b | inr x => fun _ => x end.
End SquareLabels.
Section SquareLabelsContinued.
  Context `{Univalence} (Z : BAut Bool).
  Local Notation neg := (negb_baut_bool Z).
  Local Notation flip' := (flip Z).
  Local Definition label_equiv : (Bool + Z) <~> (Z -> Z).
  Proof.
    refine (Build_Equiv _ _ (label_fun Z) _). baut_reduce.
    pose (decode := fun f : Bool -> Bool =>
      match f true, f false with true, false => inl true | false, true => inl false
         | true, true => inr true | false, false => inr false end).
    apply (isequiv_adjointify _ decode).
    - intro f. unfold decode. apply path_forall. intro z.
      destruct z; destruct (f true), (f false); cbn [label_fun flip inhab_baut_bool_from_bool];
        try reflexivity; apply (ap10_equiv negb_baut_bool_bool_negb).
    - intros [[|]|[|]]; unfold decode, label_fun, flip, inhab_baut_bool_from_bool;
      rewrite ?negb_baut_bool_bool_negb; reflexivity.
  Defined.
  Local Definition flag_corner (e : Bool * Z) : Z * Z := (flip Z (fst e) (snd e),snd e).
  Local Definition flag_corner_equiv : (Bool * Z) <~> (Z * Z).
  Proof.
    refine (equiv_adjointify flag_corner
      (fun p => ((inhab_baut_bool_from_bool true Z (snd p))^-1 (fst p),snd p)) _ _).
    - intros [j x]. exact (path_prod' (eisretr _ j) 1).
    - intros [b x]. exact (path_prod' (eissect (inhab_baut_bool_from_bool true Z x) b) 1).
  Defined.
  Local Definition flag_edge (z : (Bool * Z) * Bool) : (Bool + Z) * Z :=
    (if snd z then inl (fst (fst z)) else inr (snd (fst z)),fst (flag_corner (fst z))).
  Local Definition flag_edge_equiv : ((Bool * Z) * Bool) <~> ((Bool + Z) * Z).
  Proof.
    refine (equiv_adjointify flag_edge (fun p =>
      match fst p with inl b => ((b,flip Z b (snd p)),true)
        | inr x => (flag_corner_equiv^-1 (snd p,x),false) end) _ _).
    - intros [[b|x] j].
      + exact (path_prod' 1 (flip_square Z b j)).
      + exact (path_prod' 1 (eisretr (inhab_baut_bool_from_bool true Z x) j)).
    - intros [[b x] [|]].
      + exact (ap (fun t => ((b,t),true)) (flip_square Z b x)).
      + exact (ap (fun t => (t,false)) (eissect flag_corner_equiv (b,x))).
  Defined.
End SquareLabelsContinued.

Section AxisChart.
  Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
  Local Notation V := (R.signs T i).
  Local Notation L := (R.signs T).
  Local Notation J := (other_axis (R.axes T) i).
  Local Existing Instance AxisCharts.RotatingChart.axes_decidable.
  Local Definition Z := SignedAntipode.sign_type V (W.sign_chart T i).
  Local Definition idx := normal_other_labels T i d.
  Local Definition label_sign (j : J) := diagonal_transfer T d i j.1.
  Local Definition corners : (Bool * V) <~> EquatorPolygon.square_corners L i :=
    equiv_functor_sigma' idx^-1 (fun r => label_sign (idx^-1 r))
      oE (equiv_sigma_prod0 V V)^-1 oE flag_corner_equiv Z.
  Local Definition sides : (Bool + V) <~> EquatorPolygon.square_sides L i :=
    equiv_functor_forall_id label_sign oE
      equiv_functor_forall_pb (P:=fun _ => V) idx oE label_equiv Z.
  Local Definition edges : ((Bool * V)*Bool) <~> EquatorPolygon.square_flags L i :=
    equiv_functor_prod' sides idx^-1 oE flag_edge_equiv Z.
  Local Definition nodes := equiv_functor_sum' corners sides.
  Local Definition source_square (z : ((Bool * V)*Bool)) :
    nodes (f Bool V z)=EquatorPolygon.square_source L i (edges z).
  Proof.
    destruct z as [[b x] [|]].
    - apply (ap inl), (ap (fun v => @exist J (fun j => L j.1) (idx^-1 (flip Z b x)) v)).
      apply (ap (label_sign _)). symmetry.
      exact (ap (flip Z b) (eisretr idx _) @ flip_square Z b x).
    - reflexivity.
  Defined.
  Local Definition target_square (z : ((Bool * V)*Bool)) :
    nodes (g Bool V z)=EquatorPolygon.square_target L i (edges z).
  Proof. destruct z as [[b x] [|]]; reflexivity. Defined.
  Definition axis_flag_equator : Join Bool V <~> AxisCharts.RotatingChart.equator T i :=
    EquatorPolygon.axis_equator_subdivision L i oE
    equiv_functor_coeq' edges nodes source_square target_square oE (subdivision_join Bool V)^-1.
  Local Definition normal_side (b : Bool) : EquatorPolygon.square_sides L i := sides (inl b).
  Definition positive_normal_component (j : J) :
    normal_side true j = N.normal_sign T i d j.
  Proof.
    apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t.
    change (F.on_face (d.1 t) (F.on_face (d.1 t) (N.component (d.1 t) (i.1 t) (j.1.1 t)) (i.1 t)) (j.1.1 t) =
      N.component (d.1 t) (i.1 t) (j.1.1 t)).
    exact (face_roundtrip (d.1 t) (N.component (d.1 t) (i.1 t) (j.1.1 t)) (i.1 t)).
  Defined.
  Definition axis_at_normal :
    axis_flag_equator (joinl true) =
    EquatorPolygon.axis_equator_subdivision L i (coeq (inr (N.normal_sign T i d))).
  Proof.
    exact (ap (fun h => EquatorPolygon.axis_equator_subdivision L i (coeq (inr h)))
      (path_forall _ _ positive_normal_component)).
  Defined.
  Definition axis_at_diagonal_side (s : V) :
    axis_flag_equator (joinr s) = EquatorPolygon.axis_equator_subdivision L i
      (coeq (inr (fun j => F.face_section T d s.1 j.1))) := 1.
End AxisChart.
End FlagNormalChart.

