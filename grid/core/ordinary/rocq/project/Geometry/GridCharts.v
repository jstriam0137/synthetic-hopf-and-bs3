(** Signed charts for products of actual cells in the rectangular mesh. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core Spaces.Nat.Arithmetic.
From SyntheticHopf Require Import Algebra.CoordinateScalars Geometry.GridBoxes Algebra.OctonionNorm Geometry.Cells.

Local Open Scope nat_scope.
Local Open Scope type_scope.
Definition component8 {A} (v : grid_vector A 8) (i : Axis) : A :=
  let '(a,(b,(c,(d,(e,(f,(g,(h,_)))))))) := v in
  match i with R0 => a | R1 => b | R2 => c | R3 => d
             | R4 => e | R5 => f | R6 => g | R7 => h end.

Definition center (n : nat) := (int_of_nat n - int_of_nat 64)%int.
Definition vertex_oct (f : Axis -> nat) : octonion integer_ring :=
  (quat integer_ring (center (f R0)) (center (f R1)) (center (f R2)) (center (f R3)),
   quat integer_ring (center (f R4)) (center (f R5)) (center (f R6)) (center (f R7))).
Definition vertex_coord f i : coord (vertex_oct f) i = center (f i).
Proof. destruct i; reflexivity. Defined.

Definition mesh_vertex (s : grid_cell 8) (f : Axis -> nat) :=
  forall i, (segment_lo (component8 s i) <= f i) * (f i <= segment_hi (component8 s i)).
Definition mesh_in_range (s : grid_cell 8) := forall i, segment_hi (component8 s i) <= 128.
Definition touches_wall (s : grid_cell 8) :=
  {i : Axis & (segment_hi (component8 s i) = 0) + (segment_lo (component8 s i) = 128)}.
Definition lower_corner (s : grid_cell 8) i := segment_lo (component8 s i).
Lemma segment_bounds (s : Segment) : segment_lo s <= segment_hi s.
Proof. destruct s as [n []]; cbn; exact _. Qed.
Definition lower_is_vertex s : mesh_vertex s (lower_corner s)
  := fun i => (leq_refl _, segment_bounds _).

Local Lemma delta_symmetric (x y : Int) : delta x y = delta y x.
Proof.
  unfold delta; cbv beta.
  refine (_ @ magnitude_neg _). apply ap.
  rewrite int_neg_add, int_neg_neg. apply int_add_comm.
Qed.

Lemma center_bound n (h : n <= 128) : magnitude (center n) <= 64.
Proof.
  destruct (leq_dichotomy n 64) as [le | gt].
  - change (delta (int_of_nat n) (int_of_nat 64) <= 64).
    rewrite delta_symmetric. unfold delta. rewrite int_nat_sub, magnitude_nat.
    1: apply sub_less. exact le.
  - unfold center. rewrite int_nat_sub, magnitude_nat; only 2: exact (leq_lt gt).
    apply (leq_reflects_add_r 64). rewrite (nat_add_sub_l_cancel (leq_lt gt)).
    exact h.
Qed.

Lemma vertex_in_cube s (inside : mesh_in_range s) f (v : mesh_vertex s f)
  : in_cube 64 (vertex_oct f).
Proof. intro i. rewrite vertex_coord. apply center_bound. exact (leq_trans (snd (v i)) (inside i)). Qed.

Local Lemma delta_from_lo s n
  (lo : segment_lo s <= n) (hi : n <= segment_hi s)
  : delta (center (segment_lo s)) (center n) <= 1.
Proof.
  assert (bound : n <= S (segment_lo s)).
  { refine (leq_trans hi _). destruct s as [a []]; cbn; exact _. }
  destruct (leq_succ_dichotomy bound) as [top | bot].
  - rewrite top. unfold center, delta; cbv beta.
    rewrite <- (int_nat_succ (segment_lo s)), int_add_succ_l, int_neg_succ, int_add_pred_r, int_add_neg_r.
    apply leq_refl.
  - rewrite (leq_antisym lo bot). unfold delta. rewrite int_add_neg_r. exact _.
Qed.

Lemma vertex_adjacent s f (v : mesh_vertex s f)
  : adjacent (vertex_oct (lower_corner s)) (vertex_oct f).
Proof. intro i. rewrite 2 vertex_coord. apply delta_from_lo; exact (fst (v i)) || exact (snd (v i)). Qed.

Definition wall_coordinate s (wall : touches_wall s)
  : {i : Axis & 64 <= magnitude (coord (vertex_oct (lower_corner s)) i)}.
Proof.
  destruct wall as [i [low|high]]. all: exists i; rewrite vertex_coord; unfold lower_corner.
  - pose (h := segment_bounds (component8 s i)). rewrite low in h.
    rewrite (leq_antisym h (leq_zero_l _)). apply leq_refl.
  - rewrite high. apply leq_refl.
Defined.

Lemma component_face (s t : grid_cell 8) (h : face s t) i :
  segment_face (component8 s i) (component8 t i).
Proof.
  destruct s as [s0 [s1 [s2 [s3 [s4 [s5 [s6 [s7 tail]]]]]]]],
           t as [t0 [t1 [t2 [t3 [t4 [t5 [t6 [t7 tail']]]]]]]],
           h as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 rest]]]]]]]].
  destruct i; assumption.
Qed.

Definition cell_sign (s t : grid_cell 8) (i : Axis) (b : Bool) :=
  forall v w, mesh_vertex s v -> mesh_vertex t w ->
    has_sign b (coord (oct_product integer_ring (vertex_oct v) (vertex_oct w)) i).

Theorem cell_chart (s t : grid_cell 8) (hs : mesh_in_range s) (ht : mesh_in_range t)
  (ws : touches_wall s) (wt : touches_wall t)
  : {i : Axis & {b : Bool & cell_sign s t i b}}.
Proof.
  destruct (wall_coordinate _ ws) as [ix bx], (wall_coordinate _ wt) as [iy by_].
  destruct (product_signed_chart64 _ _ ix iy
    (vertex_in_cube _ hs _ (lower_is_vertex s)) (vertex_in_cube _ ht _ (lower_is_vertex t))
    bx by_) as [i [b good]]. exists i,b.
  intros v w hv hw. apply good.
  - exact (vertex_in_cube _ hs _ hv).
  - exact (vertex_in_cube _ ht _ hw).
  - exact (vertex_adjacent _ _ hv).
  - exact (vertex_adjacent _ _ hw).
Defined.

Lemma face_vertex s t (face_st : face s t) f (v : mesh_vertex s f) : mesh_vertex t f.
Proof.
  intro i. destruct (component_face s t face_st i) as [lo hi].
  exact (leq_trans lo (fst (v i)), leq_trans (snd (v i)) hi).
Qed.
Definition sign_subface s t s' t' i b
  (fs : face s' s) (ft : face t' t) (p : cell_sign s t i b) : cell_sign s' t' i b :=
  fun v w hv hw => p v w (face_vertex _ _ fs _ hv) (face_vertex _ _ ft _ hw).

Definition signs_exclusive s t i (p : cell_sign s t i true) (q : cell_sign s t i false)
  : Empty.
Proof.
  pose (a := p _ _ (lower_is_vertex s) (lower_is_vertex t)).
  pose (b := q _ _ (lower_is_vertex s) (lower_is_vertex t)).
  clearbody a b.
  destruct (coord (oct_product integer_ring (vertex_oct (lower_corner s))
                                       (vertex_oct (lower_corner t))) i);
    exact a || exact b.
Defined.

Definition corner (s : grid_cell 8) (flags : grid_vector Bool 8) (i : Axis) :=
  if component8 flags i then segment_hi (component8 s i) else segment_lo (component8 s i).
Definition corner_is_vertex s flags : mesh_vertex s (corner s flags).
Proof. intro i. unfold corner. destruct (component8 flags i); split; apply segment_bounds || apply leq_refl. Defined.

Local Definition endpoint_choice (s : Segment) n
  (h : (segment_lo s <= n) * (n <= segment_hi s))
  : {b : Bool & (if b then segment_hi s else segment_lo s) = n}.
Proof.
  destruct s as [a []], h as [lo hi]; cbn in *.
  - destruct (leq_succ_dichotomy hi) as [top | bot].
    + exists true. exact top^.
    + exists false. exact (leq_antisym lo bot).
  - exists false. exact (leq_antisym lo hi).
Defined.

Definition pack8 {T} (f : Axis -> T) : grid_vector T 8 :=
  (f R0,(f R1,(f R2,(f R3,(f R4,(f R5,(f R6,(f R7,tt)))))))).
Definition component_pack8 {T} (f : Axis -> T) i : component8 (pack8 f) i = f i.
Proof. destruct i; reflexivity. Defined.

Definition vertex_is_corner `{Funext} s f (h : mesh_vertex s f) :
  {flags : grid_vector Bool 8 & corner s flags = f}.
Proof.
  pose (choose := fun i => endpoint_choice (component8 s i) _ (h i)).
  exists (pack8 (fun i => (choose i).1)). apply path_forall. intro i.
  unfold corner; rewrite component_pack8. exact (choose i).2.
Defined.

(** Structural search, so type checking does not enumerate the mesh. *)
Local Fixpoint decide_corners (n : nat) :
  forall (P : grid_vector Bool n -> Type), (forall f, Decidable (P f)) ->
    Decidable (forall f, P f).
Proof.
  destruct n as [|k]; intros P d.
  - destruct (d tt) as [p|np].
    + left. intros []; exact p.
    + right. intro h. exact (np (h tt)).
  - destruct (decide_corners k (fun f => P (true,f)) (fun f => d (true,f))) as [yes|no].
    2: { right. intro h. exact (no (fun f => h (true,f))). }
    destruct (decide_corners k (fun f => P (false,f)) (fun f => d (false,f))) as [yes'|no].
    + left. intros [[] f]; [exact (yes f) | exact (yes' f)].
    + right. intro h. exact (no (fun f => h (false,f))).
Defined.
Local Definition decide_sign b x : Decidable (has_sign b x).
Proof. destruct b,x; cbn; exact _. Defined.

Definition decide_cell_sign `{Funext} s t i b : Decidable (cell_sign s t i b).
Proof.
  pose (test := fun a c => has_sign b (coord
    (oct_product integer_ring (vertex_oct (corner s a)) (vertex_oct (corner t c))) i)).
  destruct (decide_corners 8 (fun a => forall c, test a c)
    (fun a => decide_corners 8 (test a) (fun c => decide_sign _ _))) as [yes|no].
  - left. intros v w hv hw. destruct (vertex_is_corner s v hv) as [a pa].
    destruct (vertex_is_corner t w hw) as [c pc]. rewrite <- pa, <- pc. exact (yes a c).
  - right. intro good. apply no. intros a c.
    exact (good _ _ (corner_is_vertex _ a) (corner_is_vertex _ c)).
Defined.

Definition unit_node (i : Axis) := match i with R0 => 128 | _ => 64 end.
Definition unit_cell : grid_cell 8 := pack8 (fun i => (unit_node i,false)).
Definition unit_cell_inside : mesh_in_range unit_cell.
Proof. intros []; cbn; repeat constructor. Qed.
Definition unit_cell_on_wall : touches_wall unit_cell.
Proof. exists R0; right; reflexivity. Defined.
Definition unit_node_is_vertex : mesh_vertex unit_cell unit_node.
Proof. intro i. unfold unit_cell. rewrite component_pack8. split; apply leq_refl. Defined.
Definition unit_node_oct : vertex_oct unit_node = grid_unit64 := idpath.

Definition unique_unit_vertex `{Funext} f (v : mesh_vertex unit_cell f) : f = unit_node.
Proof.
  apply path_forall. intro i. destruct (v i) as [lo hi]. unfold unit_cell in lo,hi.
  rewrite component_pack8 in lo,hi. exact (leq_antisym hi lo).
Qed.

(** The two slices of the product cover coincide with the ordinary signed
    coordinate cover of the mesh boundary. *)
Definition coordinate_sign (s : grid_cell 8) i b :=
  forall v, mesh_vertex s v -> has_sign b (center (v i)).
Theorem unit_chart_left `{Funext} s i b :
  cell_sign unit_cell s i b <-> coordinate_sign s i b.
Proof.
  split.
  - intros p v hv. specialize (p _ _ unit_node_is_vertex hv).
    rewrite unit_node_oct, grid_unit_sign_l, vertex_coord in p. exact p.
  - intros p u v hu hv. rewrite (unique_unit_vertex _ hu), unit_node_oct, grid_unit_sign_l, vertex_coord.
    exact (p v hv).
Qed.
Theorem unit_chart_right `{Funext} s i b :
  cell_sign s unit_cell i b <-> coordinate_sign s i b.
Proof.
  split.
  - intros p v hv. specialize (p _ _ hv unit_node_is_vertex).
    rewrite unit_node_oct, grid_unit_sign_r, vertex_coord in p. exact p.
  - intros p v u hv hu. rewrite (unique_unit_vertex _ hu), unit_node_oct, grid_unit_sign_r, vertex_coord.
    exact (p v hv).
Qed.
