Require CDNormalizerProjectiveSweep.
From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension HSpace HSpaceS1.
From HoTT.Spaces Require Import Spheres Circle BAut.Bool.
From HoTT.Universes Require Import TruncType BAut.
Require Import ProjectivePlane PlaneCofiber HopfStage.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDProjectiveRotations.
Local Notation C := (Sphere@{Set} 1).
Local Notation J t := (Join (PlaneCofiber.U t) (PlaneCofiber.U t)).
Section Rotation.
Context `{Univalence}.
Let I (t:two_point_sets):BAut Bool :=
  (trunctype_type t.1;Trunc_functor (-1) (ap (@trunctype_type 0)) t.2).
Let flip (t:two_point_sets):I t->I t:=negb_baut_bool (I t).
Local Definition origin_flip : flip two_point_origin=negb.
Proof.
  exact (ap (fun z:Bool <~> Bool=>(z:Bool->Bool)) negb_baut_bool_bool_negb).
Defined.
Local Definition square_is_circle (t:two_point_sets):merely (J t=Circle :> Type).
Proof.
  destruct t as [T c]. change (merely (Join T T=Circle :> Type)).
  strip_truncations. destruct c^. exact (tr (path_universe_uncurried PlaneCofiber.to_square^-1%equiv)).
Defined.
Local Instance square_trunc (t:two_point_sets):IsTrunc 1 (J t).
Proof. pose proof (square_is_circle t) as h. strip_truncations. rewrite h. exact _. Defined.

(** Both semicircles from a vertex to its opposite are determined without
    choosing which of the two signs is positive. *)
Let half (t:two_point_sets):J t->J t:=functor_join (flip t) (flip t).
Let left (t:two_point_sets)(b:Bool)(i:I t):half t (joinl i)=joinl i :=
  zigzag (flip t i) i (if b then flip t i else i).
Let right (t:two_point_sets)(b:Bool)(i:I t):half t (joinr i)=joinr i :=
  (jglue (if b then i else flip t i) (flip t i))^ @ jglue (if b then i else flip t i) i.
Local Definition square_sweep (t:two_point_sets)(b:Bool):half t == idmap.
Proof.
  snapply Join_ind_FlFr.
  - exact (left t b).
  - exact (right t b).
  - assert (reduce:forall i j:I t,
      ap (half t) (jglue i j) @ right t b j = left t b i @ ap idmap (jglue i j)).
    { assert (c:merely (t=two_point_origin)) by
        (exact (Trunc_functor (-1) (fun p=>path_sigma_hprop t two_point_origin p) t.2)).
      strip_truncations. destruct c^.
      unfold half, left, right, zigzag.
      change (forall i j:Bool,
        ap (functor_join (flip two_point_origin) (flip two_point_origin)) (jglue i j) @
          ((jglue (if b then j else flip two_point_origin j) (flip two_point_origin j))^ @
           jglue (if b then j else flip two_point_origin j) j)
        = (jglue (flip two_point_origin i) (if b then flip two_point_origin i else i) @
           (jglue i (if b then flip two_point_origin i else i))^) @ ap idmap (jglue i j)).
      rewrite origin_flip. intros [] []; destruct b;
      rewrite functor_join_beta_jglue, ap_idmap; cbn; hott_simpl. }
    exact reduce.
Defined.
Definition rotate (t:two_point_sets)(c:C)(z:J t):J t :=
  @Susp_rec _ _ z (half t z) (fun a=>(square_sweep t (S0_to_Bool a) z)^) c.
Definition rotate_unit t z : rotate t North z=z:=1.
Definition rotate_half t z : rotate t South z=functor_join (flip t) (flip t) z:=1.
Definition rotate_mul (t:two_point_sets) (a b:C)(z:J t) :
  rotate t (sgop_s1 a b) z=rotate t a (rotate t b z).
Proof.
  revert a b.
  simple refine (@wedge_incl_elim _ (-1) (-1) C North (isconnected_sn (-1))
    C North (isconnected_sn (-1)) (fun a b=>rotate t (sgop_s1 a b) z=rotate t a (rotate t b z))
    _ _ _ _).
  - intro b. exact (ap (fun v=>rotate t v z) (leftidentity_s1 b)).
  - intro a. exact (ap (fun v=>rotate t v z) (rightidentity_s1 a)).
  - reflexivity.
Defined.
Let mirror (t:two_point_sets):J t->J t:=functor_join (flip t) idmap.
Local Definition mirror_half (t:two_point_sets)(z:J t):
  mirror t (half t z)=half t (mirror t z) :=
  (functor_join_compose (flip t) (flip t) (flip t) idmap z)^ @
  functor_join_compose (flip t) idmap (flip t) (flip t) z.
Local Definition mirror_sweep (t:two_point_sets)(b:Bool)(z:J t):
  ap (mirror t) (square_sweep t b z)^ @ mirror_half t z =
    (square_sweep t (negb b) (mirror t z))^.
Proof.
  assert (w:merely (t=two_point_origin)) by
    (exact (Trunc_functor (-1) (fun p=>path_sigma_hprop t two_point_origin p) t.2)).
  strip_truncations. destruct w^.
  pose (conn:=isconnected_equiv' (Tr 0) Circle PlaneCofiber.to_square _).
  pose proof (@merely_path_is0connected _ _ conn (joinl true) z) as u.
  strip_truncations. destruct u.
  change (ap (mirror two_point_origin) (left two_point_origin b true)^ @ 1 =
    (left two_point_origin (negb b) (flip two_point_origin true))^).
  unfold left, mirror, half, zigzag. rewrite origin_flip.
  destruct b; rewrite ap_V, ap_pp, ap_V, !functor_join_beta_jglue; hott_simpl.
Defined.
Definition mirror_rotate (t:two_point_sets)(c:C)(z:J t):
  mirror t (rotate t c z)=rotate t (HopfStage.complex_conj c) (mirror t z).
Proof.
  refine (@Susp_ind_FFlFFr _ _ _ _ (fun v=>rotate t v z) HopfStage.complex_conj
    (mirror t) (fun v=>rotate t v (mirror t z)) 1 (mirror_half t z) _ c).
  intro a. unfold HopfStage.complex_conj, CayleyDickson.conjugate_susp.
  rewrite functor_susp_beta_merid, concat_1p.
  unfold rotate. rewrite !Susp_rec_beta_merid.
  refine (mirror_sweep t (S0_to_Bool a) z @ _).
  refine (ap (fun b=>(square_sweep t b (mirror t z))^) _).
  revert a. snapply Susp_ind. 1,2:reflexivity. intros [].
Defined.

Local Notation mul := sgop_s1.
Local Notation bar := HopfStage.complex_conj.
Local Definition interchange (x y z w:C) :
  mul (mul x y) (mul z w)=mul (mul x z) (mul y w).
Proof.
  rewrite <- (associative_sgop_s1 x y (mul z w)),
    (associative_sgop_s1 y z w), (commutative_sgop_s1 y z),
    <- (associative_sgop_s1 z y w), (associative_sgop_s1 x z (mul y w)).
  reflexivity.
Defined.
Local Definition bar_involution (c:C):bar (bar c)=c :=
  @CayleyDickson.involutive_conjugate_susp _ HopfStage.real_neg (susp_neg_inv Empty) c.
Local Definition phase_sum (a b:C) :
  mul (mul a b) (mul a (bar b))=mul a a.
Proof.
  rewrite interchange, (commutative_sgop_s1 b (bar b)), HopfStage.complex_left_inverse.
  apply rightidentity_s1.
Defined.
Local Definition phase_difference (a b:C) :
  mul (mul a b) (bar (mul a (bar b)))=mul b b.
Proof.
  refine (ap (mul (mul a b)) (HopfStage.complex_conj_distr a (bar b)) @ _).
  change (mul (mul a b) (mul (bar (bar b)) (bar a))=mul b b).
  rewrite bar_involution, (commutative_sgop_s1 b (bar a)),
    interchange, (commutative_sgop_s1 a (bar a)), HopfStage.complex_left_inverse.
  apply leftidentity_s1.
Defined.

Let S (t:two_point_sets):=Join (I t) (J t).
Let Zturn (t:two_point_sets)(c:C):S t->S t:=functor_join idmap (rotate t c).
Let Xhalf (t:two_point_sets):S t->S t:=functor_join (flip t) (mirror t).
Local Definition Zmul t (a b:C) (x:S t) :
  Zturn t (mul a b) x=Zturn t a (Zturn t b x) :=
  functor2_join (fun _=>1) (rotate_mul t a b) x @ functor_join_compose idmap (rotate t b) idmap (rotate t a) x.
Local Definition XZ t (a:C) (x:S t) :
  Xhalf t (Zturn t a x)=Zturn t (bar a) (Xhalf t x) :=
  (functor_join_compose idmap (rotate t a) (flip t) (mirror t) x)^ @
  functor2_join (fun _=>1) (mirror_rotate t a) x @
  functor_join_compose (flip t) (mirror t) idmap (rotate t (bar a)) x.
Local Definition Xsweep t (x:S t) : Xhalf t x=x.
Proof.
  exact (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.sweep (I t) (flip t) (square_sweep t false) (I t) x).
Defined.
Local Definition edge t (a b:C) (x:S t) :
  Zturn t (mul a a) x=Zturn t (mul b b) (Xhalf t x).
Proof.
  pose (p:=mul a b). pose (s:=mul a (bar b)).
  refine (ap (fun v=>Zturn t v x) (phase_sum a b)^ @ Zmul t p s x @ _).
  refine (ap (Zturn t p) ((Xsweep t (Zturn t s x))^ @ XZ t s x) @ _).
  exact ((Zmul t p (bar s) (Xhalf t x))^ @ ap (fun v=>Zturn t v (Xhalf t x)) (phase_difference a b)).
Defined.

(** Euler's two axial rotations give a parameterized map on the unordered
    projective directions. The transition uses the half-turn about the
    transverse axis. The two pole formulas compute by reduction. *)
Definition euler (t:two_point_sets)(a:Join C C)(x:S t):S t :=
  Join_rec (fun v=>Zturn t (mul v v) x) (fun v=>Zturn t (mul (bar v) (bar v)) (Xhalf t x))
    (fun v w=>edge t v (bar w) x) a.
Let expanded := equiv_functor_sigma_id (fun t:two_point_sets=>equiv_join_powers (I t) 2).
Definition projective_euler (a:psphere@{Set} 3)(y:real_projective_plane):real_projective_plane :=
  expanded^-1 (functor_sigma idmap (fun t=>euler t (HopfStage.join_circles_sphere3^-1 a)) (expanded y)).
End Rotation.
End CDProjectiveRotations.
