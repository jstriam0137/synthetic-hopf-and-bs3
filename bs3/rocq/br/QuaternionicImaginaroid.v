(** The second spherical Cayley--Dickson doubling needs only an associative
    H-space multiplication on the 3-sphere. Its imaginary 2-sphere has
    the suspension antipode, homotopic to reflection in one coordinate. *)
From HoTT Require Import Basics Types Pointed.
From HoTT Require Import Classes.interfaces.abstract_algebra Homotopy.Suspension
  Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.CayleyDickson
  Homotopy.Join.Core Homotopy.Join.JoinSusp
  Spaces.Spheres.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Local Definition ap_pair_diagonal {X Y : Type} (m : X -> X -> Y)
  (j : X -> X) {x y : X} (p : x = y)
  : ap (fun v => m (j v) v) p = ap011 m (ap j p) p.
Proof. destruct p. reflexivity. Defined.

(** In a coherent H-space, moving oppositely along a path in the two
    factors cancels up to the unit paths. *)
Local Definition opposite_pair_unit {X : Type} (e : X) (m : X -> X -> X)
  (l : forall x, m e x = x) (r : forall x, m x e = x)
  (c : l e = r e) {s : X} (p : e = s)
  : ap011 m p^ p @ l s = r s.
Proof. destruct p. exact (concat_1p _ @ c). Defined.

(** Adjust the right unitor at all points so that it agrees with the left
    unitor at the unit. This retains the original binary operation. *)
Local Definition adjusted_right {X : Type} {e : X} (m : X -> X -> X)
  (l : forall x, m e x = x) (r : forall x, m x e = x) (x : X)
  : m x e = x
  := (ap (m x) (r e))^ @ (ap (m x) (l e) @ r x).

Local Definition adjusted_right_coherent {X : Type} {e : X} (m : X -> X -> X)
  (l : forall x, m e x = x) (r : forall x, m x e = x)
  : l e = adjusted_right m l r e.
Proof.
  unfold adjusted_right.
  apply moveL_Vp.
  lhs napply concat_A1p.
  refine (_ @@ 1).
  apply (cancelR _ _ (l e)).
  symmetry. apply concat_A1p.
Defined.

(** Suspension reflection acts as inversion for any unital multiplication on
    a suspension with an inhabited equator. The intermediate constant is
    South. Moving it to North uses the chosen equatorial point. *)
Definition reflection_left_inverse {A : Type} (a0 : A)
  (m : Susp A -> Susp A -> Susp A)
  (l : forall x, m North x = x) (r : forall x, m x North = x)
  (x : Susp A) : m (susp_neg A x) x = North.
Proof.
  refine (_ @ (merid a0)^).
  revert x.
  refine (Susp_ind_FlFr (fun v => m (susp_neg A v) v) (fun _ => South)
            (adjusted_right m l r South) (l South) _).
  intro a.
  rewrite ap_const, concat_p1.
  rewrite ap_pair_diagonal.
  unfold susp_neg. rewrite Susp_rec_beta_merid.
  apply opposite_pair_unit, adjusted_right_coherent.
Defined.

Local Definition reverse_product {X : Type} {e : X} (m : X -> X -> X)
  (l : forall x, m e x = x) (r : forall x, m x e = x)
  (a : forall x y z, m x (m y z) = m (m x y) z)
  (j : X -> X) (li : forall x, m (j x) x = e)
  (ri : forall x, m x (j x) = e) (x y : X)
  : j (m x y) = m (j y) (j x).
Proof.
  assert (p : m (m x y) (m (j y) (j x)) = e).
  { rewrite <- (a x y _), (a y (j y) _), (ri y), (l (j x)).
    apply ri. }
  refine ((r _)^ @ _).
  refine (ap (m _) p^ @ _).
  refine (a _ _ _ @ _).
  rewrite li. apply l.
Defined.

Section DoubleSuspension.
  Context {B : Type} (M : IsHSpace (psusp (Susp B))).
  Local Existing Instance M.

  Context (j : Negate (Susp B)) (j_inv : Involutive j) (h : j == susp_neg B).
  Local Definition star := conjugate_susp (Susp B) j.
  Local Definition minus := negate_susp (Susp B) j.
  Local Definition mult := @hspace_op (psusp (Susp B)) M.

  Local Definition star_to_reflection (x : Susp (Susp B))
    : star x = susp_neg (Susp B) x
    := functor2_susp h x @ susp_neg_stable B x.

  Local Definition minus_to_identity (x : Susp (Susp B)) : minus x = x
    := ap (susp_neg (Susp B)) (star_to_reflection x) @ susp_neg_inv _ x.

  Local Definition star_left_inverse (x : Susp (Susp B)) : mult (star x) x = North
    := ap (fun t => mult t x) (star_to_reflection x)
       @ reflection_left_inverse North mult hspace_left_identity hspace_right_identity x.

  Local Definition star_right_inverse (x : Susp (Susp B)) : mult x (star x) = North
    := ap (fun t => mult t (star x))
         (@involutive_conjugate_susp (Susp B) j j_inv x)^
       @ star_left_inverse (star x).

  Definition imaginaroid_double_suspension (assocM : Associative mult)
    : CayleyDicksonImaginaroid (Susp B).
  Proof.
    refine {| cdi_negate := j; cdi_negate_involutive := j_inv;
              cdi_susp_hspace := M |}.
    - exact (fun x y => ap (mult x) (minus_to_identity y) @ (minus_to_identity _)^).
    - exact star_left_inverse.
    - exact (reverse_product mult hspace_left_identity hspace_right_identity
              assocM star star_left_inverse star_right_inverse).
  Defined.
End DoubleSuspension.

Definition circle_antipode := negate_susp (Sphere 0) (susp_neg Empty).
Definition imaginary_antipode := negate_susp (Sphere 1) circle_antipode.

Local Definition circle_antipode_to_id (x : Sphere 1) : circle_antipode x = x
  := ap (susp_neg (Sphere 0)) (susp_neg_stable Empty x) @ susp_neg_inv _ x.

Definition imaginary_antipode_to_reflection (x : Sphere 2)
  : imaginary_antipode x = susp_neg (Sphere 1) x
  := ap (susp_neg (Sphere 1))
       (functor2_susp circle_antipode_to_id x @ functor_susp_idmap x).

Definition quaternionic_imaginaroid (M : IsHSpace (psphere 3))
  (a : Associative (@hspace_op (psphere 3) M))
  : CayleyDicksonImaginaroid (Sphere 2)
  := @imaginaroid_double_suspension (Sphere 1) M imaginary_antipode
       (@involutive_negate_susp (Sphere 1) circle_antipode
          (@involutive_negate_susp (Sphere 0) (susp_neg Empty) (susp_neg_inv Empty)))
       imaginary_antipode_to_reflection a.

Definition octonionic_join_hspace (M : IsHSpace (psphere 3))
  (a : Associative (@hspace_op (psphere 3) M))
  : IsHSpace (pjoin (psphere 3) (psphere 3))
  := @hspace_cdi_susp_assoc (Sphere 2) (quaternionic_imaginaroid M a) a.

(** First doubling, starting with the circle operation in Coq-HoTT. Here
    the associator required by doubling is already a theorem of the library. *)
Require HopfStage.
Definition circle_imaginaroid `{Univalence} : CayleyDicksonImaginaroid (Sphere 0) := HopfStage.real_imaginaroid.

Definition quaternionic_join_product `{Univalence}
  : IsHSpace (pjoin (psphere 1) (psphere 1))
  := @hspace_cdi_susp_assoc (Sphere 0) circle_imaginaroid associative_sgop_s1.

Definition pointed_quaternionic_join
  : pjoin (psphere 1) (psphere 1) <~>* psphere 3
  := Build_pEquiv' (equiv_join_sphere 2 2) 1.

Definition quaternionic_product `{Univalence} : IsHSpace (psphere 3)
  := @ishspace_equiv_hspace _ _ quaternionic_join_product
       pointed_quaternionic_join^-1*.

Definition pointed_octonionic_join
  : pjoin (psphere 3) (psphere 3) <~>* psphere 7
  := Build_pEquiv' (equiv_join_sphere 4 4) 1.

Definition octonionic_product_from_associator `{Univalence}
  (a : Associative (@hspace_op (psphere 3) quaternionic_product))
  : IsHSpace (psphere 7)
  := @ishspace_equiv_hspace _ _ (octonionic_join_hspace quaternionic_product a)
       pointed_octonionic_join^-1*.
