(** A norm-based sharpening of the ternary chart bound.  Keeping the
    quaternion norm instead of bounding the intermediate coordinates
    separately reduces 48*N^2 to 24*N^2, so radius 64 suffices. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core
  Classes.interfaces.canonical_names Classes.interfaces.abstract_algebra
  Classes.tactics.ring_quote Classes.tactics.ring_tac Classes.theory.rings.
From SyntheticHopf Require Import Algebra.CoordinateScalars
  Algebra.OctonionNorm Geometry.Cells.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation qa := (qadd R).

(** The same verified polynomial normalizer as the coordinate core.
    Here it proves the two additive identities needed for telescoping. *)
Local Fixpoint directional_index_lt (i j : nat) : Type0 :=
  match i,j with O,S _ => Unit | S n,S m => directional_index_lt n m | _,_ => Empty end.
Local Definition directional_index_compare : Trichotomy directional_index_lt.
Proof.
  intros i. induction i as [|i IH]; intros [|j].
  - right. left. reflexivity.
  - left. exact tt.
  - right. right. exact tt.
  - destruct (IH j) as [p|[p|p]].
    + left. exact p.
    + right. left. exact (ap S p).
    + right. right. exact p.
Defined.
Local Definition directional_coeff_hom : AlmostRingPreserving (integer_scalar R) :=
  @ring_mor_almostring_mor integer_ring _ _ _ _ _ (scalar_laws integer_ring)
    R _ _ _ _ _ (scalar_laws R) _ (scalar_map_laws R).
Local Definition directional_certify := @prove_prequoted integer_ring decidable_paths_int R
  (integer_scalar R) _ _ _ _ _ _ _ _ _ _ directional_coeff_hom
  (@ring_almostring R _ _ _ _ _ (scalar_laws R)) nat _ directional_index_compare.

Local Ltac directional_quote env t :=
  lazymatch t with
  | @plus _ _ ?u ?v =>
    let p := directional_quote env u in let q := directional_quote env v in
    constr:(Quoting.Plus p q)
  | @mult _ _ ?u ?v =>
    let p := directional_quote env u in let q := directional_quote env v in
    constr:(Quoting.Mult p q)
  | @negate _ _ ?u =>
    let p := directional_quote env u in constr:(Quoting.Neg p)
  | @zero _ _ => constr:(@Quoting.Zero nat)
  | @one _ _ => constr:(@Quoting.One nat)
  | _ =>
    let rec lookup n :=
      let v := eval cbv beta iota in (env n) in
      lazymatch t with
      | v => constr:(Quoting.Var n)
      | _ => lazymatch n with
             | 15%nat => fail 1 "unrecognized scalar:" t
             | _ => let m := constr:(S n) in lookup m
             end
      end in lookup constr:(O)
  end.
Local Ltac directional_polys a b c d :=
  cbv beta iota zeta delta [qproduct qadd qneg re qi qj qk];
  let env := constr:(fun n : nat => match n with
    | 0%nat => re R a | 1%nat => qi R a | 2%nat => qj R a | 3%nat => qk R a
    | 4%nat => re R b | 5%nat => qi R b | 6%nat => qj R b | 7%nat => qk R b
    | 8%nat => re R c | 9%nat => qi R c | 10%nat => qj R c | 11%nat => qk R c
    | 12%nat => re R d | 13%nat => qi R d | 14%nat => qj R d | _ => qk R d
    end) in
  lazymatch goal with |- ?u = ?v =>
    let p := directional_quote env u in let q := directional_quote env v in
    apply (directional_certify p q env); reflexivity
  end.

Definition quaternion_difference (x y : H4) := qa x (qneg R y).

Lemma quaternion_product_add_left (x y z : H4) :
  qm (qa x y) z = qa (qm x z) (qm y z).
Proof.
  apply quaternion_ext; directional_polys x y z z.
Qed.

Lemma quaternion_product_difference (x x' y y' : H4) :
  quaternion_difference (qm x y) (qm x' y') =
  qa (qm (quaternion_difference x x') y) (qm x' (quaternion_difference y y')).
Proof.
  unfold quaternion_difference.
  apply quaternion_ext; directional_polys x x' y y'.
Qed.

Lemma quaternion_ternary_difference (x x' y y' z z' : H4) :
  quaternion_difference (qm (qm x y) z) (qm (qm x' y') z') =
  qa (qa (qm (qm (quaternion_difference x x') y) z)
         (qm (qm x' (quaternion_difference y y')) z))
     (qm (qm x' y') (quaternion_difference z z')).
Proof.
  rewrite (quaternion_product_difference (qm x y) (qm x' y') z z'),
    (quaternion_product_difference x x' y y'), quaternion_product_add_left.
  reflexivity.
Qed.

Lemma quaternion_add_coordinate (x y : H4) i :
  quaternion_coordinate (qa x y) i =
  (quaternion_coordinate x i + quaternion_coordinate y i)%int.
Proof. destruct i; reflexivity. Qed.

Lemma quaternion_difference_coordinate (x y : H4) i :
  quaternion_coordinate (quaternion_difference x y) i =
  (quaternion_coordinate x i - quaternion_coordinate y i)%int.
Proof. destruct i; reflexivity. Qed.

Definition quaternion_difference_cube D (x y : H4) (h : quaternion_near D x y) :
  quaternion_cube D (quaternion_difference x y).
Proof. intro i. rewrite quaternion_difference_coordinate. exact (h i). Defined.

Lemma quaternion_coordinate_from_energy (x : H4) B
  (bound : quaternion_energy x <= sq B) i :
  magnitude (quaternion_coordinate x i) <= B.
Proof.
  destruct (leq_dichotomy (magnitude (quaternion_coordinate x i)) B) as [h|h].
  - exact h.
  - apply Empty_rec. apply (lt_irrefl (sq B)).
    exact (lt_lt_leq_trans (nat_mul_strictly_monotone h h)
      (leq_trans (quaternion_coordinate_lower x i) bound)).
Qed.

Local Lemma fine_mul_shuffle a b c d : (a*b)*(c*d) = (a*c)*(b*d).
Proof.
  rewrite <- (nat_mul_assoc a b (c*d)), (nat_mul_assoc b c d),
    (nat_mul_comm b c), <- (nat_mul_assoc c b d).
  apply nat_mul_assoc.
Qed.

Local Lemma fine_sq_scale a b : sq (a*b) = sq a * sq b.
Proof. exact (fine_mul_shuffle a b a b). Qed.

Lemma quaternion_ternary_norm_bound A B C :
  (4*sq A)*(4*sq B)*(4*sq C) = sq (8*(A*B*C)).
Proof.
  rewrite (fine_mul_shuffle 4 (sq A) 4 (sq B)).
  rewrite (fine_mul_shuffle (4*4) (sq A*sq B) 4 (sq C)).
  rewrite (fine_sq_scale 8 (A*B*C)), (fine_sq_scale (A*B) C), (fine_sq_scale A B).
  reflexivity.
Qed.

Theorem quaternion_ternary_coordinate_bound A B C (x y z : H4)
  (hx : quaternion_cube A x) (hy : quaternion_cube B y)
  (hz : quaternion_cube C z) i :
  magnitude (quaternion_coordinate (qm (qm x y) z) i) <= 8*(A*B*C).
Proof.
  apply quaternion_coordinate_from_energy.
  rewrite 2 quaternion_energy_product, <- quaternion_ternary_norm_bound.
  exact (nat_mul_monotone
    (nat_mul_monotone (quaternion_energy_upper x A hx) (quaternion_energy_upper y B hy))
    (quaternion_energy_upper z C hz)).
Qed.

Lemma quaternion_three_terms_error N :
  (8*(1*N*N)+8*(N*1*N))+8*(N*N*1) = 24*(N*N).
Proof.
  rewrite nat_mul_one_l, !nat_mul_one_r.
  cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

(** Multiplicativity of the quaternion norm bounds each telescoping
    summand by 8*N^2.  The coordinate triangle inequality then gives 24. *)
Theorem quaternion_ternary_fine_variation N (x x' y y' z z' : H4)
  (hx' : quaternion_cube N x')
  (hy : quaternion_cube N y) (hy' : quaternion_cube N y')
  (hz : quaternion_cube N z)
  (dx : quaternion_near 1 x x') (dy : quaternion_near 1 y y')
  (dz : quaternion_near 1 z z') :
  quaternion_near (24*(N*N)) (qm (qm x y) z) (qm (qm x' y') z').
Proof.
  intro i. unfold delta.
  rewrite <- quaternion_difference_coordinate, quaternion_ternary_difference,
    !quaternion_add_coordinate.
  refine (transport (fun t => _ <= t) (quaternion_three_terms_error N) _).
  refine (leq_trans (magnitude_add _ _) (nat_add_monotone _ _)).
  - refine (leq_trans (magnitude_add _ _) (nat_add_monotone _ _)).
    + exact (quaternion_ternary_coordinate_bound 1 N N _ y z
        (quaternion_difference_cube 1 x x' dx) hy hz i).
    + exact (quaternion_ternary_coordinate_bound N 1 N x' _ z hx'
        (quaternion_difference_cube 1 y y' dy) hz i).
  - exact (quaternion_ternary_coordinate_bound N N 1 x' y' _ hx' hy'
      (quaternion_difference_cube 1 z z' dz) i).
Qed.

Lemma quaternion_ternary_fine_gap N (wide : 48 < N) :
  4*sq (24*sq N) < sq (sq N)*sq N.
Proof.
  rewrite (fine_sq_scale 24 (sq N)), (nat_mul_assoc 4 (sq 24) (sq (sq N))).
  rewrite (nat_mul_comm (sq (sq N)) (sq N)).
  apply (nat_mul_r_strictly_monotone (l:=0) (sq (sq N))).
  - assert (positive : 0 < N) by exact (leq_trans (_ : 1 <= 49) wide).
    pose (square_positive := nat_mul_strictly_monotone positive positive).
    exact (nat_mul_strictly_monotone square_positive square_positive).
  - change (4*sq 24) with (sq 2*sq 24).
    rewrite <- fine_sq_scale.
    exact (nat_mul_strictly_monotone wide wide).
Qed.

Theorem quaternion_ternary_fine_signed_chart N (wide : 48 < N)
  (x y z : H4) ix iy iz
  (hy : quaternion_cube N y) (hz : quaternion_cube N z)
  (bx : N <= magnitude (quaternion_coordinate x ix))
  (by_ : N <= magnitude (quaternion_coordinate y iy))
  (bz : N <= magnitude (quaternion_coordinate z iz)) :
  {i : QuaternionAxis & {b : Bool & forall x' y' z',
    quaternion_cube N x' -> quaternion_cube N y' ->
    quaternion_near 1 x x' -> quaternion_near 1 y y' -> quaternion_near 1 z z' ->
    has_sign b (quaternion_coordinate (qm (qm x' y') z') i)}}.
Proof.
  destruct (quaternion_ternary_margin N (24*sq N) x y z ix iy iz
    bx by_ bz (quaternion_ternary_fine_gap N wide)) as [i big].
  exists i, (positive_sign (quaternion_coordinate (qm (qm x y) z) i)).
  intros x' y' z' hx' hy' dx dy dz.
  exact (margin_keeps_sign _ _ _ big
    (quaternion_ternary_fine_variation N x x' y y' z z' hx' hy hy' hz dx dy dz i)).
Defined.

Definition quaternion_ternary_signed_chart64 :=
  quaternion_ternary_fine_signed_chart 64 (_ : 48 < 64).

Print Assumptions quaternion_ternary_fine_variation.
Print Assumptions quaternion_ternary_signed_chart64.
