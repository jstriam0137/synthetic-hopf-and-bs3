From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces Require Import Nat.Core.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require BinaryOctahedral OctahedralAction.
Require Import TorsorCoordinates.

Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Module RotationTorsors.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

(** The fourth power of a is the central quaternion -1. Reducing its
    exponent modulo four gives one representative for each rotation. *)
Definition rotation := (Fin 3 * (Fin 2 * Fin 4))%type.
Definition lift (r : rotation) : BinaryOctahedral.BinaryOctahedral.form :=
  (fst r, (fst (snd r), BinaryOctahedral.BinaryOctahedral.literal 7 (fin_to_nat (snd (snd r))))).
Definition quotient (g : BinaryOctahedral.BinaryOctahedral.form) : rotation :=
  let i := fin_to_nat (snd (snd g)) in
  let k := match i with S(S(S(S n))) => n | _ => i end in
  (fst g,(fst (snd g), BinaryOctahedral.BinaryOctahedral.literal 3 k)).
Definition compose (r s : rotation) := quotient (BinaryOctahedral.BinaryOctahedral.multiply (lift r) (lift s)).
Definition identity := quotient BinaryOctahedral.BinaryOctahedral.identity.
Definition inverse (r : rotation) := quotient (BinaryOctahedral.BinaryOctahedral.inverse (lift r)).
Local Definition all_rot (f : rotation -> Bool) :=
  BinaryOctahedral.BinaryOctahedral.all_fin 3 (fun t => BinaryOctahedral.BinaryOctahedral.all_fin 2 (fun j => BinaryOctahedral.BinaryOctahedral.all_fin 4 (fun i => f (t,(j,i))))).
Local Definition all_rot_sound (f : rotation -> Bool) (p : all_rot f = true) (r : rotation) :
  f r = true :=
  BinaryOctahedral.BinaryOctahedral.all_fin_sound 4 _ (BinaryOctahedral.BinaryOctahedral.all_fin_sound 2 _ (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3 _ p (fst r)) (fst (snd r))) (snd (snd r)).
Local Ltac each_rot r := OctahedralAction.OctahedralAction.enumerate_by all_rot_sound r.

Definition quotient_section (r : rotation) : quotient (lift r) = r.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_rot r. vm_compute; reflexivity. Qed.
Definition quotient_compose (g h : BinaryOctahedral.BinaryOctahedral.form) :
  quotient (BinaryOctahedral.BinaryOctahedral.multiply g h) = compose (quotient g) (quotient h).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OctahedralAction.OctahedralAction.each_element h. OctahedralAction.OctahedralAction.each_element g. vm_compute; reflexivity. Qed.

(** The projection is split surjective and preserves multiplication. All five
    group laws therefore follow from the laws of the binary octahedral group. *)
Definition rotation_group : Group.
Proof.
  apply (Build_Group rotation compose identity inverse). repeat split.
  - exact _.
  - intros x y z.
    refine ((ap (fun t => compose t (compose y z)) (quotient_section x))^ @ _).
    refine ((quotient_compose (lift x) (BinaryOctahedral.BinaryOctahedral.multiply (lift y) (lift z)))^ @ _).
    refine (ap quotient (@grp_assoc BinaryOctahedral.BinaryOctahedral.group (lift x) (lift y) (lift z)) @ _).
    exact (quotient_compose (BinaryOctahedral.BinaryOctahedral.multiply (lift x) (lift y)) (lift z)
      @ ap (compose (compose x y)) (quotient_section z)).
  - intro x. exact ((ap (compose identity) (quotient_section x))^ @
      (quotient_compose BinaryOctahedral.BinaryOctahedral.identity (lift x))^ @
      ap quotient (@grp_unit_l BinaryOctahedral.BinaryOctahedral.group (lift x)) @ quotient_section x).
  - intro x. exact ((ap (fun t => compose t identity) (quotient_section x))^ @
      (quotient_compose (lift x) BinaryOctahedral.BinaryOctahedral.identity)^ @
      ap quotient (@grp_unit_r BinaryOctahedral.BinaryOctahedral.group (lift x)) @ quotient_section x).
  - intro x. exact ((ap (compose (inverse x)) (quotient_section x))^ @
      (quotient_compose (BinaryOctahedral.BinaryOctahedral.inverse (lift x)) (lift x))^ @
      ap quotient (@grp_inv_l BinaryOctahedral.BinaryOctahedral.group (lift x))).
  - intro x. exact ((ap (fun t => compose t (inverse x)) (quotient_section x))^ @
      (quotient_compose (lift x) (BinaryOctahedral.BinaryOctahedral.inverse (lift x)))^ @
      ap quotient (@grp_inv_r BinaryOctahedral.BinaryOctahedral.group (lift x))).
Defined.
Definition quotient_hom : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group rotation_group.
Proof. exact (@Build_GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group rotation_group quotient quotient_compose). Defined.

Local Instance finite_rotations : Finite rotation := finite_prod _ _.
Definition rotation_order : @fcard rotation finite_rotations = 24 :=
  fcard_prod (Fin 3) (Fin 2 * Fin 4) @
  ap (fun n => (3*n)%nat) (fcard_prod (Fin 2) (Fin 4)).

Definition act (r : rotation) := OctahedralAction.OctahedralAction.rotate (lift r).
Definition act_axis (r : rotation) := OctahedralAction.OctahedralAction.rotate_axis (lift r).
Definition factors (g : BinaryOctahedral.BinaryOctahedral.form) (v : OctahedralAction.OctahedralAction.vertex) : act (quotient g) v = OctahedralAction.OctahedralAction.rotate g v.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OctahedralAction.OctahedralAction.each_vertex v. OctahedralAction.OctahedralAction.each_element g. vm_compute; reflexivity. Qed.
Definition action_product (r s : rotation) (v : OctahedralAction.OctahedralAction.vertex) :
  act (compose r s) v = act r (act s v) :=
  factors (BinaryOctahedral.BinaryOctahedral.multiply (lift r) (lift s)) v @ OctahedralAction.OctahedralAction.rotate_product (lift r) (lift s) v.
Definition action_projects (r : rotation) := OctahedralAction.OctahedralAction.rotate_projects (lift r).
Section AxisAction.
Local Opaque OctahedralAction.OctahedralAction.rotate lift compose.
Definition axis_product (r s : rotation) (i : OctahedralAction.OctahedralAction.axis) :
  act_axis (compose r s) i = act_axis r (act_axis s i).
Proof.
  exact (ap fst (action_product r s (i,true)) @ action_projects r (act s (i,true))).
Qed.
End AxisAction.
Definition faithful (r : rotation) :
  OctahedralAction.OctahedralAction.fixes_frame (lift r) = BinaryOctahedral.BinaryOctahedral.eqb r identity.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_rot r. reflexivity. Qed.

(** A positive frame is a triple of distinct signed axes whose coordinate
    matrix has determinant +1. Cycling three columns preserves the sign,
    reversing any column changes it, and repeated axes have zero volume. *)
Definition positive_frame (v w u : OctahedralAction.OctahedralAction.vertex) : Bool :=
  let i := fst v in let j := fst w in let k := fst u in
  if orb (BinaryOctahedral.BinaryOctahedral.eqb i j) (orb (BinaryOctahedral.BinaryOctahedral.eqb j k) (BinaryOctahedral.BinaryOctahedral.eqb i k)) then false else
  let even := BinaryOctahedral.BinaryOctahedral.eqb j (fst (OctahedralAction.OctahedralAction.third_turn (i,true))) in
  let sign := if snd v then even else negb even in
  let sign := if snd w then sign else negb sign in
  if snd u then sign else negb sign.
Definition preserves_orientation (r : rotation) (v w u : OctahedralAction.OctahedralAction.vertex) :
  positive_frame (act r v) (act r w) (act r u) = positive_frame v w u.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OctahedralAction.OctahedralAction.each_vertex u. OctahedralAction.OctahedralAction.each_vertex w. OctahedralAction.OctahedralAction.each_vertex v.
  each_rot r. vm_compute; reflexivity. Qed.

Definition base := group_torsors rotation_group.
Definition origin : base := trivial_torsor rotation_group.
Definition axes (T : base) := torsor_coordinates rotation_group OctahedralAction.OctahedralAction.axis act_axis T.
Definition vertices (T : base) := torsor_coordinates rotation_group OctahedralAction.OctahedralAction.vertex act T.
Definition forget_sign (T : base) : vertices T -> axes T :=
  map_coordinates rotation_group fst action_projects T.
Definition signs (T : base) (i : axes T) := hfiber (forget_sign T) i.
Definition axes_at_origin `{Funext} : axes origin <~> Fin 3 :=
  coordinate_equiv rotation_group act_axis (fun _ => idpath) axis_product.
Definition vertices_at_origin `{Funext} : vertices origin <~> OctahedralAction.OctahedralAction.vertex :=
  coordinate_equiv rotation_group act (fun _ => idpath) action_product.
Definition signs_at_origin `{Funext} (i : axes origin) : signs origin i <~> Bool.
Proof.
  refine (_ oE coordinate_fiber_equiv rotation_group act act_axis (fun _ => idpath)
    (fun _ => idpath) action_product axis_product fst action_projects i).
  set (j := eval_coordinates _ _). snapply equiv_adjointify.
  - exact (fun v => snd v.1).
  - exact (fun b => ((j,b);idpath)).
  - reflexivity.
  - intros [[k b] p]. cbn in p. destruct p. reflexivity.
Defined.

Definition signed_shape := {I : Type & I -> Type}.
Definition standard_shape : signed_shape := (Fin 3; fun _ => Bool).
Definition shape (T : base) : signed_shape := (axes T; signs T).
Definition shape_path `{Univalence} {I J : Type} (L : I -> Type) (M : J -> Type)
  (e : I <~> J) (f : forall x, L x <~> M (e x)) : (I;L) = (J;M) :> signed_shape.
Proof.
  revert M f. induction J, e using equiv_induction. intros M f.
  apply (path_sigma' _ idpath), path_forall. intro x. exact (path_universe_uncurried (f x)).
Defined.
Definition shape_at_origin `{Univalence} : shape origin = standard_shape :=
  shape_path (signs origin) (fun _ => Bool) axes_at_origin signs_at_origin.
Definition shape_locally `{Univalence} (T : base) : merely (shape T = standard_shape).
Proof.
  destruct T as [T e]. strip_truncations. destruct e. exact (tr shape_at_origin).
Defined.

Definition vertex_monodromy `{Univalence} (r : rotation) (v : vertices origin) :
  vertices_at_origin (transport vertices (torsor_turn rotation_group r) v)
  = act r (vertices_at_origin v) := turn_on_coordinates rotation_group act r v.
End RotationTorsors.
