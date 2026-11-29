From HoTT Require Import Basics Types HSet.
From HoTT.Spaces Require Import Finite.Fin.
From HoTT.Algebra.Groups Require Import Group Subgroup.
Require BinaryOctahedral OctahedralAction.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Module OctahedralRelations.
Module OA := OctahedralAction.OctahedralAction.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

(** Quarter turns about the three coordinate axes are conjugate. Two
    short words express the other normal-form generators using them. *)
Local Definition conjugate (g h : BinaryOctahedral.BinaryOctahedral.form) := BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.multiply g h) (BinaryOctahedral.BinaryOctahedral.inverse g).
Local Definition qx := conjugate BinaryOctahedral.BinaryOctahedral.c BinaryOctahedral.BinaryOctahedral.a.
Local Definition qy := conjugate (BinaryOctahedral.BinaryOctahedral.power BinaryOctahedral.BinaryOctahedral.c 2) BinaryOctahedral.BinaryOctahedral.a.
Local Definition u_word : BinaryOctahedral.BinaryOctahedral.u = BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.a (BinaryOctahedral.BinaryOctahedral.power qy 2) := idpath.
Local Definition c_word : BinaryOctahedral.BinaryOctahedral.c = BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.power BinaryOctahedral.BinaryOctahedral.a 5) qx := idpath.

Definition quarter_turn_normally_generates {K : Group} (f : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group K)
  (zero_a : f BinaryOctahedral.BinaryOctahedral.a = mon_unit) (x : BinaryOctahedral.BinaryOctahedral.form) : f x = mon_unit.
Proof.
  assert (p : forall (g h : BinaryOctahedral.BinaryOctahedral.form), f g = mon_unit -> f h = mon_unit -> f (BinaryOctahedral.BinaryOctahedral.multiply g h) = mon_unit).
  { intros g h e d. exact (grp_homo_op f g h @ ap011 (.*.) e d @ grp_unit_l mon_unit). }
  assert (q : forall g n, f g = mon_unit -> f (BinaryOctahedral.BinaryOctahedral.power g n) = mon_unit).
  { intros g n e. induction n as [|n IH]; [exact (grp_homo_unit f) | exact (p _ _ e IH)]. }
  assert (r : forall g, f (conjugate g BinaryOctahedral.BinaryOctahedral.a) = mon_unit).
  { intro g. unfold conjugate. refine (grp_homo_op f _ _ @ _).
    rewrite (grp_homo_op f g BinaryOctahedral.BinaryOctahedral.a), zero_a, grp_unit_r, (grp_homo_inv f g). apply grp_inv_r. }
  assert (zu : f BinaryOctahedral.BinaryOctahedral.u = mon_unit) by exact (ap f u_word @ p _ _ zero_a (q _ _ (r _))).
  assert (zc : f BinaryOctahedral.BinaryOctahedral.c = mon_unit) by exact (ap f c_word @ p _ _ (q _ _ zero_a) (r _)).
  refine (ap f (BinaryOctahedral.BinaryOctahedral.normal_form x) @ _). apply p.
  - apply p; apply q; assumption.
  - apply q. exact zc.
Defined.

(** The sign characters are induced by a stabilizer's action on the
    two ends of the marked line. The algebraic cocone has trivial
    fundamental-group candidate. *)
Local Definition times (x y : Bool) := if x then y else negb y.
Definition sign_group : Group.
Proof.
  apply (Build_Group Bool times true idmap). repeat split.
  all: first [exact _ | solve [intros [|] [|] [|]; reflexivity] | solve [intros [|]; reflexivity]].
Defined.
Local Definition axial (g : BinaryOctahedral.BinaryOctahedral.form) := snd (OA.rotate g (OA.z_axis,true)).
Local Definition diagonal (g : BinaryOctahedral.BinaryOctahedral.form) := snd (OA.rotate g (OA.x_axis,true)).
Local Definition character (S : Subgroup BinaryOctahedral.BinaryOctahedral.group) (member : BinaryOctahedral.BinaryOctahedral.form -> Bool)
  (test : forall g : S, member g.1 = true) (sign : BinaryOctahedral.BinaryOctahedral.form -> Bool)
  (hom : BinaryOctahedral.BinaryOctahedral.all_forms (fun x => BinaryOctahedral.BinaryOctahedral.all_forms (fun y => implb (member x) (implb (member y)
    (BinaryOctahedral.BinaryOctahedral.eqb (sign (BinaryOctahedral.BinaryOctahedral.multiply x y)) (times (sign x) (sign y)))))) = true) :
  GroupHomomorphism S sign_group.
Proof.
  snapply (@Build_GroupHomomorphism S sign_group (fun g => sign g.1)). intros x y.
  apply BinaryOctahedral.BinaryOctahedral.eqb_sound. pose (m := BinaryOctahedral.BinaryOctahedral.all_forms_sound _ (BinaryOctahedral.BinaryOctahedral.all_forms_sound _ hom x.1) y.1).
  exact (fst (@implb_impl _ _) (fst (@implb_impl _ _) m (test x)) (test y)).
Defined.
Definition axial_character : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 sign_group :=
  character BinaryOctahedral.BinaryOctahedral.q16 BinaryOctahedral.BinaryOctahedral.q16_member (fun x => x.2) axial idpath.
Definition diagonal_character : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 sign_group :=
  character BinaryOctahedral.BinaryOctahedral.dic3 BinaryOctahedral.BinaryOctahedral.dic3_member (fun x => x.2) diagonal idpath.
Local Definition signs_test :
  BinaryOctahedral.BinaryOctahedral.all_forms (fun x => implb (BinaryOctahedral.BinaryOctahedral.q16_member x) (implb (BinaryOctahedral.BinaryOctahedral.dic3_member x)
    (BinaryOctahedral.BinaryOctahedral.eqb (axial x) (diagonal x)))) = true := idpath.
Definition signs_agree (x : BinaryOctahedral.BinaryOctahedral.common) :
  axial_character (BinaryOctahedral.BinaryOctahedral.common_q16 x) = diagonal_character (BinaryOctahedral.BinaryOctahedral.common_dic3 x).
Proof.
  apply BinaryOctahedral.BinaryOctahedral.eqb_sound.
  exact (fst (@implb_impl _ _) (fst (@implb_impl _ _) (BinaryOctahedral.BinaryOctahedral.all_forms_sound _ signs_test x.1)
    (fst x.2)) (snd x.2)).
Defined.

Definition compatible_homomorphisms (K : Group) :=
  {h : GroupHomomorphism sign_group K * GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group K &
    (forall g : BinaryOctahedral.BinaryOctahedral.q16, fst h (axial_character g) = snd h g.1) *
    (forall g : BinaryOctahedral.BinaryOctahedral.dic3, fst h (diagonal_character g) = snd h g.1)}%type.
Definition all_compatible_trivial {K : Group} (h : compatible_homomorphisms K) :
  (forall s, fst h.1 s = mon_unit) * (forall g, snd h.1 g = mon_unit).
Proof.
  destruct h as [[z f] [e d]]. cbn beta iota in *.
  pose (a4 := ((BinaryOctahedral.BinaryOctahedral.a;idpath) : BinaryOctahedral.BinaryOctahedral.q16)). pose (u4 := ((BinaryOctahedral.BinaryOctahedral.u;idpath) : BinaryOctahedral.BinaryOctahedral.q16)).
  assert (kill : forall g, f g = mon_unit).
  { apply (quarter_turn_normally_generates f).
    exact ((e a4)^ @ grp_homo_unit z). }
  split. 2: exact kill. intros [|].
  - exact (grp_homo_unit z).
  - exact (e u4 @ kill BinaryOctahedral.BinaryOctahedral.u).
Defined.
End OctahedralRelations.
