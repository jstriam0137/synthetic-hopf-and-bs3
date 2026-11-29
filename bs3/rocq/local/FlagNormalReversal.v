From HoTT Require Import Basics Types Truncations Colimits.Coeq.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
From HoTT.Homotopy Require Import Join.
Require RotationTorsors OctahedralOrbits OctahedralFrames FlagNormalChart EquatorSignChange.
Require Import SignedFlags ChartMonodromy AxisCharts EquatorPolygon.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagNormalReversal.
Module A := FlagNormalChart.FlagNormalChart.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Module U := EquatorSignChange.

Local Definition neg_natural `{Univalence} (X Y : BAut Bool) (e : X <~> Y) :
  e o negb_baut_bool X == negb_baut_bool Y o e.
Proof.
  destruct X as [X m], Y as [Y n]. change (X <~> Y) in e. revert n.
  induction Y,e using equiv_induction. intro n.
  pose (u := ap (fun w => (negb_baut_bool (X;w) : X <~> X)) (path_ishprop m n)).
  exact (ap10_equiv u).
Defined.

Section SmallGraph.
  Context (X Y : Type) (h:X -> X) (k:Y -> Y).
  Local Notation ST := (A.subdivided X Y).
  Local Definition turn_edge (z:(X*Y)*Bool) := ((h (fst (fst z)),k (snd (fst z))),snd z).
  Local Definition turn_node (u:prod X Y + (X+Y)) : prod X Y + (X+Y) :=
    match u with inl p => inl (h (fst p),k (snd p))
      | inr (inl x) => inr (inl (h x)) | inr (inr y) => inr (inr (k y)) end.
  Local Definition st_source (z : (X*Y)*Bool) :
    turn_node (A.f X Y z) = A.f X Y (turn_edge z) := 1.
  Local Definition st_target (z : (X*Y)*Bool) :
    turn_node (A.g X Y z) = A.g X Y (turn_edge z).
  Proof. destruct z as [[x y] [|]]; reflexivity. Defined.
  Local Definition st_map := functor_coeq turn_edge turn_node st_source st_target.
  Local Definition natural_subdivision :
    st_map o (A.subdivision_join X Y)^-1 == (A.subdivision_join X Y)^-1 o functor_join h k.
  Proof.
    snapply Join_ind_FlFr. 1,2:reflexivity. intros x y.
    apply equiv_p1_1q. rewrite (ap_compose (A.subdivision_join X Y)^-1 st_map),
      (ap_compose (functor_join h k) (A.subdivision_join X Y)^-1), functor_join_beta_jglue.
    change (ap st_map (ap (A.subdivide X Y) (jglue x y)) = ap (A.subdivide X Y) (jglue (h x) (k y))).
    unfold A.subdivide. rewrite !Join_rec_beta_jglue. unfold A.ascend, A.climb, st_map.
    rewrite ap_pp, ap_V.
    rewrite (functor_coeq_beta_cglue turn_edge turn_node st_source st_target ((x,y),true)),
      (functor_coeq_beta_cglue turn_edge turn_node st_source st_target ((x,y),false)).
    cbn. rewrite !concat_1p, !concat_p1. reflexivity.
  Defined.
End SmallGraph.

Section Relabel.
  Context {I : Type} (i:I) {z z' : I -> BAut Bool} (p:z=z').
  Local Definition ucorner (j:other_axis I i) (v:z j.1) :
    transport (U.V i) p (inl (j;v)) =
    inl (j; transport (fun w : I -> BAut Bool => w j.1) p v).
  Proof. destruct p. reflexivity. Defined.
  Local Definition uside (s:forall j:other_axis I i, z j.1) :
    transport (U.V i) p (inr s) =
    inr (fun j => transport (fun w:I -> BAut Bool => w j.1) p (s j)).
  Proof. destruct p. reflexivity. Defined.
  Local Definition uedge (s:forall j:other_axis I i, z j.1) (a:other_axis I i) :
    transport (U.E i) p (s,a) =
    (fun j => transport (fun w:I -> BAut Bool => w j.1) p (s j),a).
  Proof. destruct p. reflexivity. Defined.
End Relabel.
Local Definition switch_value `{Univalence} {I : Type} (z : I -> BAut Bool) (j:I) (v:z j) :
  transport (fun w : I -> BAut Bool => w j) (ChartMonodromy.coordinate_loop z) v = negb_baut_bool (z j) v.
Proof.
  refine (transport_compose (BAut_pr1 Bool) (fun w : I -> BAut Bool => w j) _ _ @ _).
  change (transport (BAut_pr1 Bool) (apD10 (ChartMonodromy.coordinate_loop z) j) v = negb_baut_bool (z j) v).
  unfold ChartMonodromy.coordinate_loop. rewrite apD10_path_forall. apply transport_path_baut.
Defined.

Local Definition coeq_square {E X F Y : Type} (s t:E->X) (u v:F->Y)
  (a:E->F) (b:X->Y) (m:b o s==u o a) (n:b o t==v o a)
  (e:E->E) (x:X->X) (r:x o s==s o e) (w:x o t==t o e)
  (f:F->F) (y:Y->Y) (h:y o u==u o f) (k:y o v==v o f)
  (p:f o a==a o e) (q:y o b==b o x) (setY:IsHSet Y) :
  functor_coeq f y h k o functor_coeq a b m n == functor_coeq a b m n o functor_coeq e x r w.
Proof.
  intro c. refine ((functor_coeq_compose a b m n f y h k c)^ @ _ @ functor_coeq_compose e x r w a b m n c).
  exact (functor_coeq_homotopy (f o a) (y o b) _ _ (a o e) (b o x) _ _ p q
    (fun j => @path_ishprop _ (@istrunc_paths _ (-1) setY _ _) _ _)
    (fun j => @path_ishprop _ (@istrunc_paths _ (-1) setY _ _) _ _) c).
Qed.

Section Flag.
  Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
  Local Notation V := (R.signs T i).
  Local Notation J := (other_axis (R.axes T) i).
  Local Notation l := (R.signs T).
  Local Notation z := (fun j => two_signs (l j) (W.sign_chart T j)).
  Local Notation n := (negb_baut_bool (z i)).
  Local Notation q := (ChartMonodromy.coordinate_loop z).
  Local Notation read := (A.axis_flag_equator T i d).
  Local Notation c := (A.corners T i d).
  Local Notation s := (A.sides T i d).
  Local Notation es := (A.edges T i d).
  Local Notation ns := (A.nodes T i d).
  Local Notation swapN := (turn_node Bool V negb n).
  Local Notation swapE := (turn_edge Bool V negb n).
  Local Notation F := (A.flip (A.Z T i)).
  Local Notation idx := (A.normal_other_labels T i d).
  Local Existing Instance AxisCharts.RotatingChart.axes_decidable.

  Local Definition flip_negative (b:Bool) (v:V) : F (negb b) (n v) = F b v.
  Proof. destruct b; [exact (SignedAntipode.swap_twice (z i) v)|reflexivity]. Defined.
  Local Definition flip_relabel (b:Bool) (v:V) : n (F b v) = F (negb b) v.
  Proof. destruct b; [reflexivity |exact (SignedAntipode.swap_twice (z i) v)]. Defined.
  Local Definition node_corner (b:Bool) (v:V) :
    transport (U.V i) q (ns (inl (b,v)))=ns (swapN (inl (b,v))).
  Proof.
    pose (r := fun t : V => idx^-1 t).
    pose (x := A.label_sign T i d).
    refine (ucorner i q _ _ @ ap inl _).
    change ((r (F b v); transport (fun g : R.axes T -> BAut Bool => g (r (F b v)).1) q
      (x (r (F b v)) v)) = (r (F (negb b) (n v)); x (r (F (negb b) (n v))) (n v)) :> {j : J & l j.1})%type.
    rewrite flip_negative. apply (ap (fun y => @exist J (fun j => l j.1) (r (F b v)) y)).
    exact (switch_value z _ _ @ (neg_natural (z i) (z (r (F b v)).1) (x (r (F b v))) v)^).
  Defined.
  Local Definition node_side (u:Bool+V) (j:J) :
    transport (fun g:R.axes T -> BAut Bool => g j.1) q (s u j)
    = s (match u with inl b => inl (negb b) | inr x => inr (n x) end) j.
  Proof.
    refine (switch_value z _ _ @ _).
    pose (x := A.label_sign T i d j).
    destruct u as [b|v].
    - exact ((neg_natural (z i) (z j.1) x (F b (idx j)))^ @ ap x (flip_relabel b (idx j))).
    - exact (neg_natural (z i) (z j.1) x v)^.
  Defined.
  Local Definition node_commutes (u: (Bool*V) + (Bool+V)) :
    transport (U.V i) q (ns u) = ns (swapN u).
  Proof.
    destruct u as [[b v]|s'].
    - exact (node_corner b v).
    - destruct s' as [b|v]; refine (uside i q _ @ ap inr _); apply path_forall.
      + exact (node_side (inl b)).
      + exact (node_side (inr v)).
  Defined.
  Local Definition edge_commutes (w: (Bool*V)*Bool) :
    transport (U.E i) q (es w) = es (swapE w).
  Proof.
    destruct w as [[b v] [|]].
    - refine (uedge i q _ _ @ path_prod' _ _).
      + apply path_forall. exact (node_side (inl b)).
      + exact (ap idx^-1 (flip_negative b v)^).
    - refine (uedge i q _ _ @ path_prod' _ _).
      + apply path_forall. exact (node_side (inr v)).
      + exact (ap idx^-1 (flip_negative b v)^).
  Defined.
  Local Definition relabel := functor_coeq es ns (A.source_square T i d) (A.target_square T i d).
  Local Definition large_turn := functor_coeq (transport (U.E i) q) (transport (U.V i) q)
    (U.transport_map (U.source i) q) (U.transport_map (U.target i) q).
  Local Definition small_turn := st_map Bool V negb n.
  Local Definition node_set : IsHSet (U.V i z).
  Proof.
    unfold U.V, square_corners, square_sides, U.labels, other_axis.
    pose proof (M.axes_set T). exact _.
  Defined.
  Local Definition graph_commutes : large_turn o relabel == relabel o small_turn.
  Proof.
    exact (coeq_square _ _ _ _ es ns (A.source_square T i d) (A.target_square T i d)
      swapE swapN (st_source Bool V negb n) (st_target Bool V negb n)
      (transport (U.E i) q) (transport (U.V i) q) (U.transport_map (U.source i) q)
      (U.transport_map (U.target i) q) edge_commutes node_commutes node_set).
  Defined.

  Local Definition sub_choice (a b : IsHSet (R.axes T)) (h k : forall j, IsHSet (l j)) :
    @axis_equator_subdivision _ _ a (AxisCharts.RotatingChart.axes_decidable T) l h i =
    @axis_equator_subdivision _ _ b (AxisCharts.RotatingChart.axes_decidable T) l k i :=
    ap011 (fun a h => @axis_equator_subdivision _ _ a (AxisCharts.RotatingChart.axes_decidable T) l h i)
      (path_ishprop a b) (path_ishprop h k).
  Local Opaque axis_equator_subdivision A.subdivision_join A.edges A.nodes.
  Local Definition sub_read (x : Join Bool V) :
    read x = U.sub i z (relabel ((A.subdivision_join Bool V)^-1 x)).
  Proof. exact (ap10_equiv (sub_choice _ _ _ _) _). Defined.
  Definition axial_reversal : coordinate_equator_flip i l (W.sign_chart T) o read ==
    read o functor_join negb n.
  Proof.
    intro x. pose (w := (A.subdivision_join Bool V)^-1 x).
    refine (ap (coordinate_equator_flip i l (W.sign_chart T)) (sub_read x) @ _ @ (sub_read _)^).
    refine (U.square_subdivision_reversal i l (W.sign_chart T) (relabel w) @ _).
    apply (ap (U.sub i z)).
    exact (graph_commutes w @ ap relabel (natural_subdivision Bool V negb n x)).
  Defined.

  Definition axial_reversal_inverse (x : AxisCharts.RotatingChart.equator T i) :
    read^-1 (coordinate_equator_flip i l (W.sign_chart T) x) =
    functor_join negb n (read^-1 x).
  Proof.
    apply (equiv_inj read). refine (eisretr read _ @ _).
    exact (ap (coordinate_equator_flip i l (W.sign_chart T)) (eisretr read x)^ @ axial_reversal (read^-1 x)).
  Defined.
End Flag.
End FlagNormalReversal.

