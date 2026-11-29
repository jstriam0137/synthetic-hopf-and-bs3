From HoTT Require Import Basics Types HSet HFiber Pointed Truncations.
From HoTT.Spaces Require Import Finite.Fin.
Require BinaryOctahedral.
Require Import TorsorCoordinates.

Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.
Module OctahedralAction.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

Definition axis := Fin 3.
Definition x_axis : axis := BinaryOctahedral.BinaryOctahedral.literal 2 0.
Definition y_axis : axis := BinaryOctahedral.BinaryOctahedral.literal 2 1.
Definition z_axis : axis := BinaryOctahedral.BinaryOctahedral.literal 2 2.
Definition vertex := (axis * Bool)%type.
Definition antipode (v : vertex) : vertex := (fst v, negb (snd v)).

(** The conjugation action of the three normal-form generators on the
    six signed unit vectors.  [true] is the positive end of an axis. *)
Definition quarter_turn (v : vertex) : vertex :=
  let '(i,s) := v in
  match fin_to_nat i with
  | 0 => (y_axis,s) | 1 => (x_axis,negb s) | _ => (z_axis,s)
  end.
Definition half_turn (v : vertex) : vertex :=
  let '(i,s) := v in
  match fin_to_nat i with
  | 0 => (y_axis,negb s) | 1 => (x_axis,negb s) | _ => (z_axis,negb s)
  end.
Definition third_turn (v : vertex) : vertex :=
  let '(i,s) := v in
  match fin_to_nat i with
  | 0 => (y_axis,s) | 1 => (z_axis,s) | _ => (x_axis,s)
  end.
Local Fixpoint repeat_turn (n : nat) (f : vertex -> vertex) (v : vertex) : vertex :=
  match n with O => v | S k => f (repeat_turn k f v) end.
Definition rotate (g : BinaryOctahedral.BinaryOctahedral.form) (v : vertex) : vertex :=
  let '(t,(j,i)) := g in
  repeat_turn (fin_to_nat i) quarter_turn
    (repeat_turn (fin_to_nat j) half_turn (repeat_turn (fin_to_nat t) third_turn v)).
Definition rotate_axis (g : BinaryOctahedral.BinaryOctahedral.form) (i : axis) : axis := fst (rotate g (i,true)).

Local Definition all_vert (f : vertex -> Bool) :=
  BinaryOctahedral.BinaryOctahedral.all_fin 3 (fun i => andb (f (i,true)) (f (i,false))).
Local Definition all_vert_sound (f : vertex -> Bool) (p : all_vert f = true)
  (v : vertex) : f v = true.
Proof.
  destruct v as [i s]. destruct (BinaryOctahedral.BinaryOctahedral.both_true _ _ (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3 _ p i)).
  destruct s; assumption.
Defined.
Ltac enumerate_by lemma x := lazymatch goal with |- ?b = true =>
  let t := eval pattern x in b in lazymatch t with ?f x => refine (lemma f _ x) end end.
Ltac each_vertex v := enumerate_by all_vert_sound v.
Ltac each_element g := enumerate_by BinaryOctahedral.BinaryOctahedral.all_forms_sound g.

Definition rotate_identity (v : vertex) : rotate BinaryOctahedral.BinaryOctahedral.identity v = v := idpath.
(** Equivariance under left multiplication is closed under products. *)
Local Definition respects_product (g : BinaryOctahedral.BinaryOctahedral.form) :=
  forall h v, rotate (BinaryOctahedral.BinaryOctahedral.multiply g h) v = rotate g (rotate h v).

Section ActionClosure.
  Local Opaque BinaryOctahedral.BinaryOctahedral.multiply rotate.
  Local Definition respects_identity : respects_product BinaryOctahedral.BinaryOctahedral.identity :=
    fun h v => ap (fun k => rotate k v) (BinaryOctahedral.BinaryOctahedral.left_unit h)
      @ (rotate_identity (rotate h v))^.
  Local Definition respects_multiply g h (pg : respects_product g) (ph : respects_product h)
    : respects_product (BinaryOctahedral.BinaryOctahedral.multiply g h)
    := fun k v => ap (fun l => rotate l v) (BinaryOctahedral.BinaryOctahedral.associative g h k)^
       @ pg (BinaryOctahedral.BinaryOctahedral.multiply h k) v @ ap (rotate g) (ph k v) @ (pg h (rotate k v))^.
End ActionClosure.

Local Ltac check_rotation :=
  let h := fresh in let v := fresh in intros h v; apply BinaryOctahedral.BinaryOctahedral.eqb_sound;
  each_vertex v; each_element h; vm_compute; reflexivity.
Local Definition rotation_a : respects_product BinaryOctahedral.BinaryOctahedral.a.
Proof. check_rotation. Qed.
Local Definition rotation_u : respects_product BinaryOctahedral.BinaryOctahedral.u.
Proof. check_rotation. Qed.
Local Definition rotation_c : respects_product BinaryOctahedral.BinaryOctahedral.c.
Proof. check_rotation. Qed.
Definition rotate_product (g h : BinaryOctahedral.BinaryOctahedral.form) (v : vertex) :
  rotate (BinaryOctahedral.BinaryOctahedral.multiply g h) v = rotate g (rotate h v).
Proof.
  exact (BinaryOctahedral.BinaryOctahedral.normal_form_induction respects_product respects_identity
           rotation_a rotation_u rotation_c respects_multiply g h v).
Qed.
Definition rotate_projects (g : BinaryOctahedral.BinaryOctahedral.form) (v : vertex) :
  fst (rotate g v) = rotate_axis g (fst v).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_vertex v. each_element g. vm_compute; reflexivity. Qed.
Definition rotate_antipode (g : BinaryOctahedral.BinaryOctahedral.form) (v : vertex) :
  rotate g (antipode v) = antipode (rotate g v).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_vertex v. each_element g. vm_compute; reflexivity. Qed.
Definition axis_identity (i : axis) : rotate_axis BinaryOctahedral.BinaryOctahedral.identity i = i := idpath.
Definition axis_product (g h : BinaryOctahedral.BinaryOctahedral.form) (i : axis) :
  rotate_axis (BinaryOctahedral.BinaryOctahedral.multiply g h) i = rotate_axis g (rotate_axis h i).
Proof. exact (ap fst (rotate_product g h (i,true)) @ rotate_projects g (rotate h (i,true))). Defined.

Definition fixes_frame (g : BinaryOctahedral.BinaryOctahedral.form) :=
  BinaryOctahedral.BinaryOctahedral.all_fin 3 (fun i => BinaryOctahedral.BinaryOctahedral.eqb (rotate g (i,true)) (i,true)).
Definition frame_kernel (g : BinaryOctahedral.BinaryOctahedral.form) : fixes_frame g =
  orb (BinaryOctahedral.BinaryOctahedral.eqb g BinaryOctahedral.BinaryOctahedral.identity) (BinaryOctahedral.BinaryOctahedral.eqb g BinaryOctahedral.BinaryOctahedral.minus_one).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_element g. reflexivity. Qed.
Definition axis_stabilizer (g : BinaryOctahedral.BinaryOctahedral.form) :
  BinaryOctahedral.BinaryOctahedral.q16_member g = BinaryOctahedral.BinaryOctahedral.eqb (rotate_axis g z_axis) z_axis.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_element g. reflexivity. Qed.

(** The positive body diagonal selects the three positive vertices. Its
    underlying line is preserved if their three images have equal signs. *)
Definition diagonal_stabilizer (g : BinaryOctahedral.BinaryOctahedral.form) : BinaryOctahedral.BinaryOctahedral.dic3_member g =
  andb (BinaryOctahedral.BinaryOctahedral.eqb (snd (rotate g (x_axis,true))) (snd (rotate g (y_axis,true))))
       (BinaryOctahedral.BinaryOctahedral.eqb (snd (rotate g (y_axis,true))) (snd (rotate g (z_axis,true)))).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_element g. reflexivity. Qed.

(** The actual associated sets of a torsor. Equivariant functions give
    coordinate-free definitions of the axes and their two endpoints. *)
Definition base := group_torsors BinaryOctahedral.BinaryOctahedral.group.
Definition origin : base := trivial_torsor BinaryOctahedral.BinaryOctahedral.group.
Definition axes (T : base) := torsor_coordinates BinaryOctahedral.BinaryOctahedral.group axis rotate_axis T.
Definition vertices (T : base) := torsor_coordinates BinaryOctahedral.BinaryOctahedral.group vertex rotate T.
Definition forget_sign (T : base) : vertices T -> axes T :=
  map_coordinates BinaryOctahedral.BinaryOctahedral.group fst rotate_projects T.
Definition signs (T : base) (i : axes T) := hfiber (forget_sign T) i.

Definition axes_at_origin `{Funext} : axes origin <~> Fin 3 :=
  coordinate_equiv BinaryOctahedral.BinaryOctahedral.group rotate_axis axis_identity axis_product.
Definition vertices_at_origin `{Funext} : vertices origin <~> vertex :=
  coordinate_equiv BinaryOctahedral.BinaryOctahedral.group rotate rotate_identity rotate_product.
Definition signs_at_origin `{Funext} (i : axes origin) : signs origin i <~> Bool.
Proof.
  refine (_ oE coordinate_fiber_equiv BinaryOctahedral.BinaryOctahedral.group rotate rotate_axis rotate_identity
    axis_identity rotate_product axis_product fst rotate_projects i).
  set (j := eval_coordinates _ _). snapply equiv_adjointify.
  - exact (fun v => snd v.1).
  - exact (fun b => ((j,b);idpath)).
  - reflexivity.
  - intros [[k b] p]. cbn in p. destruct p. reflexivity.
Defined.

Definition axes_locally `{Funext} (T : base) : merely (axes T <~> Fin 3).
Proof.
  destruct T as [T h]. strip_truncations. destruct h. exact (tr axes_at_origin).
Defined.
Definition signs_locally `{Funext} (T : base) (i : axes T) : merely (signs T i <~> Bool).
Proof.
  destruct T as [T h]. revert i. strip_truncations. destruct h. intro i. exact (tr (signs_at_origin i)).
Defined.
End OctahedralAction.
