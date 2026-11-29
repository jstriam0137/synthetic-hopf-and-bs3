From HoTT Require Import Basics Types HFiber Pointed Truncations Colimits.Pushout.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Fin.
Require BinaryOctahedral OctahedralAction RotationTorsors.
Require Import TorsorCoordinates.

Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.
Module OctahedralOrbits.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

(** Each body diagonal has a unique choice of three signs for which the
    x-coordinate is positive. Its other two signs form these coordinates. *)
Definition diagonal := (Bool * Bool)%type.
Definition main_diagonal : diagonal := (true,true).
Definition positive (d : diagonal) (i : OctahedralAction.OctahedralAction.axis) : Bool :=
  match fin_to_nat i with 0 => true | 1 => fst d | _ => snd d end.
Definition image_sign (r : RotationTorsors.RotationTorsors.rotation) (d : diagonal) (i : OctahedralAction.OctahedralAction.axis) : Bool :=
  let '(j,s) := RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (i,true) in BinaryOctahedral.BinaryOctahedral.eqb@{Set} s (positive d j).
Definition act (r : RotationTorsors.RotationTorsors.rotation) (d : diagonal) : diagonal :=
  let sx := image_sign r d OctahedralAction.OctahedralAction.x_axis in
  (BinaryOctahedral.BinaryOctahedral.eqb@{Set} sx (image_sign r d OctahedralAction.OctahedralAction.y_axis), BinaryOctahedral.BinaryOctahedral.eqb@{Set} sx (image_sign r d OctahedralAction.OctahedralAction.z_axis)).
Local Definition all_diag (f : diagonal -> Bool) : Bool :=
  andb (andb (f (true,true)) (f (true,false))) (andb (f (false,true)) (f (false,false))).
Local Definition all_diag_sound (f : diagonal -> Bool) (p : all_diag f = true) (d : diagonal) : f d = true.
Proof.
  destruct (BinaryOctahedral.BinaryOctahedral.both_true _ _ p) as [s t]. destruct (BinaryOctahedral.BinaryOctahedral.both_true _ _ s), (BinaryOctahedral.BinaryOctahedral.both_true _ _ t).
  destruct d as [[|] [|]]; assumption.
Defined.
Local Ltac each_rot r := OctahedralAction.OctahedralAction.enumerate_by RotationTorsors.RotationTorsors.all_rot_sound r.
Local Ltac each_diag d := OctahedralAction.OctahedralAction.enumerate_by all_diag_sound d.
Definition unit_action (d : diagonal) : act RotationTorsors.RotationTorsors.identity d = d.
Proof. destruct d as [[|] [|]]; reflexivity. Defined.

(** A signed vertex lies on one of the two oriented halves of a diagonal.
    Pulling this Boolean colouring back by a rotation commutes with
    composition. Choosing the positive x endpoint changes all colours
    by the same sign, which cancels when two colours are compared. *)
Section DiagonalAction.
Local Definition act_antipode r v : RotationTorsors.RotationTorsors.act r (OctahedralAction.OctahedralAction.antipode v) = OctahedralAction.OctahedralAction.antipode (RotationTorsors.RotationTorsors.act r v) :=
  OctahedralAction.OctahedralAction.rotate_antipode (RotationTorsors.RotationTorsors.lift r) v.
Local Opaque RotationTorsors.RotationTorsors.act RotationTorsors.RotationTorsors.inverse RotationTorsors.RotationTorsors.compose.
Local Definition colour (d : diagonal) (v : OctahedralAction.OctahedralAction.vertex) : Bool :=
  BinaryOctahedral.BinaryOctahedral.eqb (snd v) (positive d (fst v)).
Local Definition image_colour r d i :
  image_sign r d i = colour d (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (i,true)).
Proof. unfold image_sign. destruct (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (i,true)); reflexivity. Qed.

Local Definition positive_act r d (i : OctahedralAction.OctahedralAction.axis) :
  positive (act r d) i = BinaryOctahedral.BinaryOctahedral.eqb (image_sign r d OctahedralAction.OctahedralAction.x_axis) (image_sign r d i).
Proof.
  destruct i as [[[e|[]]|[]]|[]].
  - destruct e.
  - change (true = BinaryOctahedral.BinaryOctahedral.eqb (image_sign r d OctahedralAction.OctahedralAction.x_axis) (image_sign r d OctahedralAction.OctahedralAction.x_axis)).
    destruct (image_sign r d OctahedralAction.OctahedralAction.x_axis); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Local Definition colour_antipode d (v : OctahedralAction.OctahedralAction.vertex) :
  colour d (OctahedralAction.OctahedralAction.antipode v) = negb (colour d v).
Proof.
  destruct v as [i b]. change (BinaryOctahedral.BinaryOctahedral.eqb (negb b) (positive d i) = negb (BinaryOctahedral.BinaryOctahedral.eqb b (positive d i))).
  destruct b, (positive d i); reflexivity.
Qed.
Local Definition pull_colour r d i b :
  colour d (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (i,b)) = BinaryOctahedral.BinaryOctahedral.eqb b (image_sign r d i).
Proof.
  rewrite image_colour. destruct b.
  - destruct (colour d (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (i,true))); reflexivity.
  - change (colour d (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (OctahedralAction.OctahedralAction.antipode (i,true))) =
              BinaryOctahedral.BinaryOctahedral.eqb false (colour d (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (i,true)))).
    rewrite act_antipode, colour_antipode.
    destruct (colour d (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (i,true))); reflexivity.
Qed.
Local Definition colour_act r d (v : OctahedralAction.OctahedralAction.vertex) :
  colour (act r d) v = BinaryOctahedral.BinaryOctahedral.eqb (image_sign r d OctahedralAction.OctahedralAction.x_axis)
                              (colour d (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) v)).
Proof.
  destruct v as [i b]. change (BinaryOctahedral.BinaryOctahedral.eqb b (positive (act r d) i) =
    BinaryOctahedral.BinaryOctahedral.eqb (image_sign r d OctahedralAction.OctahedralAction.x_axis) (colour d (RotationTorsors.RotationTorsors.act (RotationTorsors.RotationTorsors.inverse r) (i,b)))).
  rewrite positive_act, pull_colour.
  destruct b, (image_sign r d OctahedralAction.OctahedralAction.x_axis), (image_sign r d i); reflexivity.
Qed.
Local Definition image_product r s d i :
  image_sign r (act s d) i =
  BinaryOctahedral.BinaryOctahedral.eqb (image_sign s d OctahedralAction.OctahedralAction.x_axis) (image_sign (RotationTorsors.RotationTorsors.compose r s) d i).
Proof.
  refine (image_colour _ _ _ @ colour_act s d _ @ ap (BinaryOctahedral.BinaryOctahedral.eqb _) (_ @ (image_colour _ _ _)^)).
  apply (ap (colour d)). symmetry.
  refine (ap (fun t => RotationTorsors.RotationTorsors.act t (i,true)) (@HoTT.Algebra.Groups.Group.grp_inv_op RotationTorsors.RotationTorsors.rotation_group r s) @ _).
  apply RotationTorsors.RotationTorsors.action_product.
Qed.
Local Definition cancel_colour (a b c : Bool) :
  BinaryOctahedral.BinaryOctahedral.eqb (BinaryOctahedral.BinaryOctahedral.eqb a b) (BinaryOctahedral.BinaryOctahedral.eqb a c) = BinaryOctahedral.BinaryOctahedral.eqb b c.
Proof. destruct a,b,c; reflexivity. Qed.
Local Definition relative_image r s d i :
  BinaryOctahedral.BinaryOctahedral.eqb (image_sign r (act s d) OctahedralAction.OctahedralAction.x_axis) (image_sign r (act s d) i) =
  BinaryOctahedral.BinaryOctahedral.eqb (image_sign (RotationTorsors.RotationTorsors.compose r s) d OctahedralAction.OctahedralAction.x_axis) (image_sign (RotationTorsors.RotationTorsors.compose r s) d i).
Proof. rewrite !image_product. apply cancel_colour. Qed.
Definition product_action (r s : RotationTorsors.RotationTorsors.rotation) (d : diagonal) :
  act (RotationTorsors.RotationTorsors.compose r s) d = act r (act s d).
Proof.
  exact (path_prod' (relative_image r s d OctahedralAction.OctahedralAction.y_axis) (relative_image r s d OctahedralAction.OctahedralAction.z_axis))^.
Qed.
End DiagonalAction.

(** A rotation fixes a body diagonal exactly when its inverse fixes it.
    For the main diagonal this reads off the three forward axis signs,
    which the signed-vertex action already identifies with Dic3. *)
Section DiagonalStabilizer.
Local Definition inverse_inverse (r : RotationTorsors.RotationTorsors.rotation) : RotationTorsors.RotationTorsors.inverse (RotationTorsors.RotationTorsors.inverse r) = r :=
  @HoTT.Algebra.Groups.Group.grp_inv_inv RotationTorsors.RotationTorsors.rotation_group r.
Local Opaque RotationTorsors.RotationTorsors.inverse RotationTorsors.RotationTorsors.compose RotationTorsors.RotationTorsors.act RotationTorsors.RotationTorsors.quotient OctahedralAction.OctahedralAction.rotate.
Local Definition positive_main (i : OctahedralAction.OctahedralAction.axis) : positive main_diagonal i = true.
Proof. destruct i as [[[e|[]]|[]]|[]]; try reflexivity; destruct e. Qed.
Local Definition inverse_axis_sign (g : BinaryOctahedral.BinaryOctahedral.form) (i : OctahedralAction.OctahedralAction.axis) :
  image_sign (RotationTorsors.RotationTorsors.inverse (RotationTorsors.RotationTorsors.quotient g)) main_diagonal i = snd (OctahedralAction.OctahedralAction.rotate g (i,true)).
Proof.
  unfold image_sign. rewrite inverse_inverse, RotationTorsors.RotationTorsors.factors.
  destruct (OctahedralAction.OctahedralAction.rotate g (i,true)) as [j b]. rewrite positive_main. destruct b; reflexivity.
Qed.
Local Definition fixed_inverse (r : RotationTorsors.RotationTorsors.rotation) (d : diagonal) (p : act r d = d) :
  act (RotationTorsors.RotationTorsors.inverse r) d = d :=
  (ap (act (RotationTorsors.RotationTorsors.inverse r)) p)^ @ (product_action (RotationTorsors.RotationTorsors.inverse r) r d)^ @
  ap (fun t => act t d) (@HoTT.Algebra.Groups.Group.grp_inv_l RotationTorsors.RotationTorsors.rotation_group r) @ unit_action d.
Local Definition fixed_inverse_test (r : RotationTorsors.RotationTorsors.rotation) (d : diagonal) :
  BinaryOctahedral.BinaryOctahedral.eqb (act (RotationTorsors.RotationTorsors.inverse r) d) d = BinaryOctahedral.BinaryOctahedral.eqb (act r d) d.
Proof.
  unfold BinaryOctahedral.BinaryOctahedral.eqb. destruct (dec (act (RotationTorsors.RotationTorsors.inverse r) d = d)) as [p|p], (dec (act r d = d)) as [q|q];
    try reflexivity.
  - elim (q ((ap (fun t => act t d) (inverse_inverse r))^ @ fixed_inverse _ _ p)).
  - elim (p (fixed_inverse _ _ q)).
Qed.
Local Definition equal_axis_signs (x y z : Bool) :
  andb (BinaryOctahedral.BinaryOctahedral.eqb x y) (BinaryOctahedral.BinaryOctahedral.eqb y z) = BinaryOctahedral.BinaryOctahedral.eqb (BinaryOctahedral.BinaryOctahedral.eqb x y,BinaryOctahedral.BinaryOctahedral.eqb x z) main_diagonal.
Proof. destruct x,y,z; reflexivity. Qed.
Definition diagonal_stabilizer (g : BinaryOctahedral.BinaryOctahedral.form) : BinaryOctahedral.BinaryOctahedral.dic3_member g =
  BinaryOctahedral.BinaryOctahedral.eqb (act (RotationTorsors.RotationTorsors.quotient g) main_diagonal) main_diagonal.
Proof.
  refine (_ @ fixed_inverse_test _ _). refine (OctahedralAction.OctahedralAction.diagonal_stabilizer g @ _).
  unfold act. rewrite !inverse_axis_sign. apply equal_axis_signs.
Qed.
End DiagonalStabilizer.
Definition axis_stabilizer (g : BinaryOctahedral.BinaryOctahedral.form) : BinaryOctahedral.BinaryOctahedral.q16_member g =
  BinaryOctahedral.BinaryOctahedral.eqb (RotationTorsors.RotationTorsors.act_axis (RotationTorsors.RotationTorsors.quotient g) OctahedralAction.OctahedralAction.z_axis) OctahedralAction.OctahedralAction.z_axis.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OctahedralAction.OctahedralAction.each_element g. vm_compute; reflexivity. Qed.


(** Explicit transporters witness transitivity on the twelve choices of
    an axis and a diagonal. Their defining property is checked on all
    inputs against the rotation action. *)
Definition transporter (i : OctahedralAction.OctahedralAction.axis) (d : diagonal) : RotationTorsors.RotationTorsors.rotation :=
  RotationTorsors.RotationTorsors.quotient (match fin_to_nat i, fst d, snd d with
  | 0, true, true => BinaryOctahedral.BinaryOctahedral.elt 1 0 0
  | 0, true, false => BinaryOctahedral.BinaryOctahedral.elt 1 0 2
  | 0, false, true => BinaryOctahedral.BinaryOctahedral.elt 1 1 3
  | 0, false, false => BinaryOctahedral.BinaryOctahedral.elt 1 1 1
  | 1, true, true => BinaryOctahedral.BinaryOctahedral.elt 1 1 0
  | 1, true, false => BinaryOctahedral.BinaryOctahedral.elt 1 1 2
  | 1, false, true => BinaryOctahedral.BinaryOctahedral.elt 1 0 3
  | 1, false, false => BinaryOctahedral.BinaryOctahedral.elt 1 0 1
  | _, true, true => BinaryOctahedral.BinaryOctahedral.elt 0 0 0
  | _, true, false => BinaryOctahedral.BinaryOctahedral.elt 0 0 2
  | _, false, true => BinaryOctahedral.BinaryOctahedral.elt 0 0 3
  | _, false, false => BinaryOctahedral.BinaryOctahedral.elt 0 0 1
  end).
Definition transporter_spec (i : OctahedralAction.OctahedralAction.axis) (d : diagonal) :
  (RotationTorsors.RotationTorsors.act_axis (transporter i d) OctahedralAction.OctahedralAction.z_axis, act (transporter i d) main_diagonal) = (i,d).
Proof.
  destruct i as [[[e|[]]|[]]|[]]; try destruct e;
    destruct d as [[|] [|]]; reflexivity.
Qed.
Definition flag_stabilizer (r : RotationTorsors.RotationTorsors.rotation) :
  andb (BinaryOctahedral.BinaryOctahedral.eqb (RotationTorsors.RotationTorsors.act_axis r OctahedralAction.OctahedralAction.z_axis) OctahedralAction.OctahedralAction.z_axis) (BinaryOctahedral.BinaryOctahedral.eqb (act r main_diagonal) main_diagonal) =
  orb (BinaryOctahedral.BinaryOctahedral.eqb r RotationTorsors.RotationTorsors.identity) (BinaryOctahedral.BinaryOctahedral.eqb r (RotationTorsors.RotationTorsors.quotient BinaryOctahedral.BinaryOctahedral.u)).
Proof.
  transitivity (andb (BinaryOctahedral.BinaryOctahedral.q16_member (RotationTorsors.RotationTorsors.lift r)) (BinaryOctahedral.BinaryOctahedral.dic3_member (RotationTorsors.RotationTorsors.lift r))).
  - refine (ap011 andb _ _).
    + exact ((ap (fun t => BinaryOctahedral.BinaryOctahedral.eqb (RotationTorsors.RotationTorsors.act_axis t OctahedralAction.OctahedralAction.z_axis) OctahedralAction.OctahedralAction.z_axis)
                 (RotationTorsors.RotationTorsors.quotient_section r))^ @ (axis_stabilizer (RotationTorsors.RotationTorsors.lift r))^).
    + exact ((ap (fun t => BinaryOctahedral.BinaryOctahedral.eqb (act t main_diagonal) main_diagonal)
                 (RotationTorsors.RotationTorsors.quotient_section r))^ @ (diagonal_stabilizer (RotationTorsors.RotationTorsors.lift r))^).
  - (* In the chosen lift the first and last exponents must vanish;
       the middle exponent selects identity or the half-turn. *)
    destruct r as [t [j i]].
    destruct t as [[[e|[]]|[]]|[]]; try destruct e;
      destruct j as [[e|[]]|[]]; try destruct e;
      destruct i as [[[[e|[]]|[]]|[]]|[]]; try destruct e; reflexivity.
Qed.
Definition diagonals (T : RotationTorsors.RotationTorsors.base) := torsor_coordinates RotationTorsors.RotationTorsors.rotation_group diagonal act T.
Definition diagonals_at_origin `{Funext} : diagonals RotationTorsors.RotationTorsors.origin <~> diagonal :=
  coordinate_equiv RotationTorsors.RotationTorsors.rotation_group act unit_action product_action.
Definition axes_set `{Funext} (T : RotationTorsors.RotationTorsors.base) : IsHSet (RotationTorsors.RotationTorsors.axes T) := _.
Definition diagonals_set `{Funext} (T : RotationTorsors.RotationTorsors.base) : IsHSet (diagonals T) := _.

(** For any family of frames, choosing a coordinate axis or a body
    diagonal gives covers of degrees three and four. Choosing both
    gives the common degree-twelve cover. *)
Section Marks.
Context `{Univalence} (Y : RotationTorsors.RotationTorsors.base -> Type).
Definition frames := sig Y.
Definition axial := {w : frames & RotationTorsors.RotationTorsors.axes w.1}.
Definition diagonal_frames := {w : frames & diagonals w.1}.
Definition flags := {w : frames & (RotationTorsors.RotationTorsors.axes w.1 * diagonals w.1)%type}.
Definition flag_axis (z : flags) : axial := (z.1; fst z.2).
Definition flag_diagonal (z : flags) : diagonal_frames := (z.1; snd z.2).
Definition axis_frame : axial -> frames := pr1.
Definition diagonal_frame : diagonal_frames -> frames := pr1.
Definition flag_commutes (z : flags) : axis_frame (flag_axis z) = diagonal_frame (flag_diagonal z) := idpath.
Definition orbit_overlap := Pushout flag_axis flag_diagonal.
Definition forget_marks : orbit_overlap -> frames :=
  @Pushout_rec _ _ _ flag_axis flag_diagonal _ axis_frame diagonal_frame flag_commutes.
Definition axis_cover : IsTruncMap 0 axis_frame.
Proof. intro w. exact (@istrunc_equiv_istrunc _ _ (hfiber_fibration w _) 0 (axes_set w.1)). Defined.
Definition diagonal_cover : IsTruncMap 0 diagonal_frame.
Proof. intro w. exact (@istrunc_equiv_istrunc _ _ (hfiber_fibration w _) 0 (diagonals_set w.1)). Defined.

Local Definition mark_fiber {X : Type} {P Q : X -> Type} (w : sig P) :
  Q w.1 <~> hfiber (fun z : {x : X & (P x * Q x)%type} => (z.1; fst z.2) : sig P) w.
Proof.
  refine (_ oE hfiber_fibration w (fun v : sig P => Q v.1)).
  transparent assert (e : ({v : sig P & Q v.1} <~> {x : X & (P x * Q x)%type})).
  { snapply equiv_adjointify.
    - intros [[x p] q]. exact (x;(p,q)).
    - intros [x [p q]]. exact ((x;p);q).
    - intros [x [p q]]. reflexivity.
    - intros [[x p] q]. reflexivity. }
  refine (equiv_functor_hfiber (h:=e) (k:=equiv_idmap _) _ w).
  intros [[x p] q]. reflexivity.
Defined.
Definition flags_over_axis (w : axial) : diagonals w.1.1 <~> hfiber flag_axis w :=
  mark_fiber w.
Definition flags_over_diagonal (w : diagonal_frames) : RotationTorsors.RotationTorsors.axes w.1.1 <~> hfiber flag_diagonal w.
Proof.
  refine (_ oE @mark_fiber frames (fun z => diagonals z.1) (fun z => RotationTorsors.RotationTorsors.axes z.1) w).
  transparent assert (e : ({v : frames & (diagonals v.1 * RotationTorsors.RotationTorsors.axes v.1)%type} <~> flags)).
  { snapply equiv_adjointify.
    - intros [x [q p]]. exact (x;(p,q)).
    - intros [x [p q]]. exact (x;(q,p)).
    - intros [x [p q]]. reflexivity.
    - intros [x [q p]]. reflexivity. }
  refine (equiv_functor_hfiber (h:=e) (k:=equiv_idmap _) _ w).
  intros [x [q p]]. reflexivity.
Defined.
Definition flag_axis_cover : IsTruncMap 0 flag_axis.
Proof. intro w. exact (@istrunc_equiv_istrunc _ _ (flags_over_axis w) 0 (diagonals_set w.1.1)). Defined.
Definition flag_diagonal_cover : IsTruncMap 0 flag_diagonal.
Proof. intro w. exact (@istrunc_equiv_istrunc _ _ (flags_over_diagonal w) 0 (axes_set w.1.1)). Defined.

(** The overlap maps to the space of frames with fiber the complete
    bipartite graph on the axes and the diagonals. *)
Definition incidence_graph (w : frames) := Join (RotationTorsors.RotationTorsors.axes w.1) (diagonals w.1).
Definition overlap_coordinates : sig incidence_graph <~> orbit_overlap :=
  equiv_sigma_pushout (fun w : frames => (RotationTorsors.RotationTorsors.axes w.1 * diagonals w.1)%type)
    (fun w => RotationTorsors.RotationTorsors.axes w.1) (fun w => diagonals w.1) (fun _ => fst) (fun _ => snd).
Definition overlap_projection (z : orbit_overlap) :
  (overlap_coordinates^-1 z).1 = forget_marks z.
Proof.
  revert z. refine (Pushout_ind _ (fun _ => idpath) (fun _ => idpath) _).
  intros [w [a d]]. rewrite transport_paths_FlFr, concat_p1.
  rewrite (ap_compose (fun x : orbit_overlap => overlap_coordinates^-1 x) (@pr1 frames incidence_graph)).
  rewrite (@HoTT.Colimits.Pushout.esp2_beta_pglue frames
    (fun v => (RotationTorsors.RotationTorsors.axes v.1 * diagonals v.1)%type) (fun v => RotationTorsors.RotationTorsors.axes v.1)
    (fun v => diagonals v.1) (fun _ => fst) (fun _ => snd) w (a,d)).
  rewrite ap_pr1_path_sigma.
  unfold forget_marks. rewrite Pushout_rec_beta_pglue. reflexivity.
Defined.
Definition incidence_fiber (w : frames) : hfiber forget_marks w <~> incidence_graph w.
Proof.
  refine ((hfiber_fibration w incidence_graph)^-1 oE _).
  exact (equiv_functor_hfiber (h:=overlap_coordinates^-1%equiv) (k:=equiv_idmap _)
    (g:=pr1) (f:=forget_marks) (fun z => (overlap_projection z)^) w).
Defined.
End Marks.
End OctahedralOrbits.
