(** Associativity of the Buchholtz--Rijke multiplication on the two
    circle inclusions in the quaternionic join. *)
From HoTT Require Import Basics Types Pointed Homotopy.Join.Core
  Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.Suspension
  Homotopy.CayleyDickson Spaces.Spheres Classes.interfaces.abstract_algebra.
From Octonionic Require Import QuaternionicImaginaroid.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section PhaseProducts.
  Context {C : Type} (m : C -> C -> C) (star neg : C -> C).
  Local Notation "x ** y" := (m x y) (at level 30, right associativity).
  Context (assoc : forall x y z, x ** (y ** z) = (x ** y) ** z)
    (comm : forall x y, x ** y = y ** x)
    (star_m : forall x y, star (x ** y) = star y ** star x)
    (star2 : forall x, star (star x) = x)
    (star_neg : forall x, star (neg x) = neg (star x))
    (neg_l : forall x y, neg x ** y = neg (x ** y))
    (neg_r : forall x y, x ** neg y = neg (x ** y)).

  Definition vertex_product (a b : C + C) : C + C :=
    match a,b with
    | inl x,inl y => inl (x ** y)
    | inl x,inr y => inr (star x ** y)
    | inr x,inl y => inr (y ** x)
    | inr x,inr y => inl (neg y ** star x)
    end.

  Local Definition swap_head x y z : x ** (y ** z) = y ** (x ** z)
    := assoc x y z @ ap (fun t => t ** z) (comm x y) @ (assoc y x z)^.
  Local Definition swap_tail x y z : x ** (y ** z) = x ** (z ** y)
    := ap (m x) (comm y z).

  Definition vertex_associative (a b c : C + C)
    : vertex_product a (vertex_product b c) = vertex_product (vertex_product a b) c.
  Proof.
    destruct a as [x|x], b as [y|y], c as [z|z]; simpl; apply ap.
    all: repeat first [rewrite star_m | rewrite star_neg | rewrite star2
                      |rewrite neg_l | rewrite neg_r].
    all: try apply (ap neg); repeat rewrite <- assoc.
    all: solve [reflexivity | apply swap_head | apply swap_tail
      | etransitivity; [apply swap_head | apply swap_tail]
      | etransitivity; [apply swap_tail | apply swap_head]
      | etransitivity; [apply swap_head | etransitivity; [apply swap_tail|apply swap_head]]].
  Defined.
End PhaseProducts.

Section QuaternionicVertices.
  Context `{Univalence}.
  Local Existing Instance circle_imaginaroid.
  Local Notation C := (psphere 1).
  Local Notation J := (pjoin C C).
  Local Notation mul := (@hspace_op J quaternionic_join_product).
  Local Notation cm := (@hspace_op C hspace_s1).
  Local Notation cj := (conjugate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation cn := (negate_susp (Sphere 0) (susp_neg Empty)).

  Definition phase_vertex (v : C + C) : J :=
    match v with inl a => joinl a | inr b => joinr b end.
  Local Notation vp := (vertex_product cm cj cn).

  Definition phase_vertex_product (a b : C + C)
    : mul (phase_vertex a) (phase_vertex b) = phase_vertex (vp a b).
  Proof. destruct a,b; reflexivity. Defined.

  Definition phase_vertex_assoc (a b c : C + C)
    : vp a (vp b c) = vp (vp a b) c.
  Proof.
    exact (@vertex_associative C cm cj cn associative_sgop_s1 commutative_sgop_s1
      (@cdi_susp_conjug_distr _ circle_imaginaroid)
      (@involutive_conjugate_susp (Sphere 0) (susp_neg Empty) (susp_neg_inv Empty))
      (@swapop_conjugate_susp (Sphere 0) (susp_neg Empty))
      (@cds_factorneg_l C (@cds_susp_cdi (Sphere 0) circle_imaginaroid))
      (@cdi_susp_factorneg_r _ circle_imaginaroid) a b c).
  Defined.

  Definition phase_value (u : C + C) : C := match u with inl x | inr x => x end.
  Local Definition phases_associate a b c := ap phase_value (phase_vertex_assoc a b c).
  Local Opaque phases_associate.

  Definition br_assoc_vertices (a b c : C + C)
    : mul (phase_vertex a) (mul (phase_vertex b) (phase_vertex c))
      = mul (mul (phase_vertex a) (phase_vertex b)) (phase_vertex c).
  Proof.
    destruct a as [x|x], b as [y|y], c as [z|z].
    - exact (ap joinl (phases_associate (inl x) (inl y) (inl z))).
    - exact (ap joinr (phases_associate (inl x) (inl y) (inr z))).
    - exact (ap joinr (phases_associate (inl x) (inr y) (inl z))).
    - exact (ap joinl (phases_associate (inl x) (inr y) (inr z))).
    - exact (ap joinr (phases_associate (inr x) (inl y) (inl z))).
    - exact (ap joinl (phases_associate (inr x) (inl y) (inr z))).
    - exact (ap joinl (phases_associate (inr x) (inr y) (inl z))).
    - exact (ap joinr (phases_associate (inr x) (inr y) (inr z))).
  Defined.

  Local Definition br_L_glue (a x y : C)
    : ap (mul (joinl a)) (jglue x y) = jglue (cm a x) (cm (cj a) y)
    := Join_rec_beta_jglue _ _ _ x y.
  Local Definition br_R_glue (a x y : C)
    : ap (mul (joinr a)) (jglue x y) = (jglue (cm (cn y) (cj a)) (cm x a))^
    := Join_rec_beta_jglue _ _ _ x y.
  Local Definition br_glue_L (a x y : C)
    : ap (fun t => mul t (joinl a)) (jglue x y) = jglue (cm x a) (cm a y)
    := Join_rec_beta_jglue _ _ _ x y.
  Local Definition br_glue_R (a x y : C)
    : ap (fun t => mul t (joinr a)) (jglue x y) = (jglue (cm (cn a) (cj y)) (cm (cj x) a))^
    := Join_rec_beta_jglue _ _ _ x y.

  Local Definition join_natsq_reverse {a a' b b' : C} (p : a = a') (q : b = b')
    : (jglue a b)^ @ ap joinl p = ap joinr q @ (jglue a' b')^.
  Proof. destruct p,q. apply concat_p1_1p. Defined.

  Local Definition mapped_reverse {P Q : Type} (f : P -> Q) {x y : P}
    (p : x = y) {r : f x = f y} (h : ap f p = r) : ap f p^ = r^
    := ap_V f p @ inverse2 h.
  Local Definition edge_forward {a a' b b' : C} {u : joinl a = joinr b}
    {v : joinl a' = joinr b'} (p : a = a') (q : b = b')
    (l : u = jglue a b) (r : v = jglue a' b')
    : u @ ap joinr q = ap joinl p @ v
    := (l @@ 1) @ (join_natsq p q)^ @ (1 @@ r^).
  Local Definition edge_reverse {a a' b b' : C} {u : joinr b = joinl a}
    {v : joinr b' = joinl a'} (p : a = a') (q : b = b')
    (l : u = (jglue a b)^) (r : v = (jglue a' b')^)
    : u @ ap joinl p = ap joinr q @ v
    := (l @@ 1) @ join_natsq_reverse p q @ (1 @@ r^).

  Definition br_assoc_right_variable (a b : C + C) (z : J)
    : mul (phase_vertex a) (mul (phase_vertex b) z)
        = mul (mul (phase_vertex a) (phase_vertex b)) z.
  Proof.
    revert z.
    refine (Join_ind_FlFr (mul (phase_vertex a) o mul (phase_vertex b))
      (mul (mul (phase_vertex a) (phase_vertex b)))
      (fun x => br_assoc_vertices a b (inl x)) (fun y => br_assoc_vertices a b (inr y)) _).
    intros x y. rewrite ap_compose.
    destruct a as [a|a], b as [b|b]; cbn [phase_vertex br_assoc_vertices].
    - refine (edge_forward _ _ _ (br_L_glue (cm a b) x y)).
      exact (ap (ap (mul (joinl a))) (br_L_glue b x y) @ br_L_glue a _ _).
    - refine (edge_reverse _ _ _ (br_R_glue (cm (cj a) b) x y)).
      exact (ap (ap (mul (joinl a))) (br_R_glue b x y) @
        mapped_reverse _ _ (br_L_glue a _ _)).
    - refine (edge_reverse _ _ _ (br_R_glue (cm b a) x y)).
      exact (ap (ap (mul (joinr a))) (br_L_glue b x y) @ br_R_glue a _ _).
    - refine (edge_forward _ _ _ (br_L_glue (cm (cn b) (cj a)) x y)).
      exact (ap (ap (mul (joinr a))) (br_R_glue b x y) @
        mapped_reverse _ _ (br_R_glue a _ _) @ inv_V _).
  Defined.

  Definition br_assoc_left_variable (x : J) (b c : C + C)
    : mul x (mul (phase_vertex b) (phase_vertex c))
        = mul (mul x (phase_vertex b)) (phase_vertex c).
  Proof.
    revert x.
    refine (Join_ind_FlFr (fun x => mul x (mul (phase_vertex b) (phase_vertex c)))
      ((fun t => mul t (phase_vertex c)) o (fun t => mul t (phase_vertex b)))
      (fun x => br_assoc_vertices (inl x) b c) (fun y => br_assoc_vertices (inr y) b c) _).
    intros x y. rewrite (ap_compose (fun t => mul t (phase_vertex b))
      (fun t => mul t (phase_vertex c)) (jglue x y)).
    destruct b as [b|b], c as [c|c]; cbn [phase_vertex br_assoc_vertices].
    - refine (edge_forward _ _ (br_glue_L (cm b c) x y) _).
      exact (ap (ap (fun t => mul t (joinl c))) (br_glue_L b x y) @ br_glue_L c _ _).
    - refine (edge_reverse _ _ (br_glue_R (cm (cj b) c) x y) _).
      exact (ap (ap (fun t => mul t (joinr c))) (br_glue_L b x y) @ br_glue_R c _ _).
    - refine (edge_reverse _ _ (br_glue_R (cm c b) x y) _).
      exact (ap (ap (fun t => mul t (joinl c))) (br_glue_R b x y) @
        mapped_reverse _ _ (br_glue_L c _ _)).
    - refine (edge_forward _ _ (br_glue_L (cm (cn c) (cj b)) x y) _).
      exact (ap (ap (fun t => mul t (joinr c))) (br_glue_R b x y) @
        mapped_reverse _ _ (br_glue_R c _ _) @ inv_V _).
  Defined.

  Definition br_assoc_middle_variable (a : C + C) (y : J) (c : C + C)
    : mul (phase_vertex a) (mul y (phase_vertex c))
        = mul (mul (phase_vertex a) y) (phase_vertex c).
  Proof.
    revert y.
    refine (Join_ind_FlFr ((mul (phase_vertex a)) o (fun t => mul t (phase_vertex c)))
      ((fun t => mul t (phase_vertex c)) o mul (phase_vertex a))
      (fun x => br_assoc_vertices a (inl x) c) (fun y => br_assoc_vertices a (inr y) c) _).
    intros x y. rewrite (ap_compose (fun t => mul t (phase_vertex c)) (mul (phase_vertex a))
      (jglue x y)), (ap_compose (mul (phase_vertex a)) (fun t => mul t (phase_vertex c))
      (jglue x y)).
    destruct a as [a|a], c as [c|c]; cbn [phase_vertex br_assoc_vertices].
    - refine (edge_forward _ _ _ _).
      + exact (ap (ap (mul (joinl a))) (br_glue_L c x y) @ br_L_glue a _ _).
      + exact (ap (ap (fun t => mul t (joinl c))) (br_L_glue a x y) @ br_glue_L c _ _).
    - refine (edge_reverse _ _ _ _).
      + exact (ap (ap (mul (joinl a))) (br_glue_R c x y) @
          mapped_reverse _ _ (br_L_glue a _ _)).
      + exact (ap (ap (fun t => mul t (joinr c))) (br_L_glue a x y) @ br_glue_R c _ _).
    - refine (edge_reverse _ _ _ _).
      + exact (ap (ap (mul (joinr a))) (br_glue_L c x y) @ br_R_glue a _ _).
      + exact (ap (ap (fun t => mul t (joinl c))) (br_R_glue a x y) @
          mapped_reverse _ _ (br_glue_L c _ _)).
    - refine (edge_forward _ _ _ _).
      + exact (ap (ap (mul (joinr a))) (br_glue_R c x y) @
          mapped_reverse _ _ (br_R_glue a _ _) @ inv_V _).
      + exact (ap (ap (fun t => mul t (joinr c))) (br_R_glue a x y) @
          mapped_reverse _ _ (br_glue_R c _ _) @ inv_V _).
  Defined.
End QuaternionicVertices.
