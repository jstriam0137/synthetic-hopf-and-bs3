(** The complex Hopf fibration, the suspension quotient and the two marked elements. *)
From HoTT Require Import Basics Types HSet HFiber Pointed Truncations Spaces.Circle
  Spaces.Spheres Spaces.Int Spaces.Nat.Core Homotopy.HomotopyGroup
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From HoTT.WildCat Require Import Core Equiv.
From HopfResearch Require Import SphereDegree ProjectionClasses SuspensionKernel BrunerieTheorem.
Require ProjectivePlane SuspendedComplexHopf.
Require Import StableSuspension.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** The complex Hopf fibration as a marked integral generator.
    The circle fibres also identify the higher groups of S³ and S². *)
(** Looping three times turns a map with groupoid fibres into an
    equivalence. Higher homotopy groups therefore see an isomorphism. *)
Section GroupoidFibres.
  Context {X Y : pType} (p : X ->* Y) (fibres : IsTruncMap 1 p).

  Local Definition loops_equiv {A B : pType} (f : A ->* B) (e : IsEquiv f) :
    IsEquiv (fmap loops f) := equiv_isequiv (emap loops (Build_pEquiv f e)).

  Local Definition triple_and_above (k : nat) :
    IsEquiv (fmap (iterated_loops k.+3) p).
  Proof.
    induction k as [|k IH].
    - apply isequiv_contr_map.
      apply istrunc_fmap_loops, istrunc_fmap_loops, istrunc_fmap_loops.
      exact fibres.
    - exact (loops_equiv _ IH).
  Defined.

  Definition pi_groupoid_fibres (k : nat) :
    GroupIsomorphism (Pi k.+3 X) (Pi k.+3 Y) :=
    Build_GroupIsomorphism _ _ (fmap (Pi k.+3) p)
      (@Trunc_functor_isequiv 0 _ _ _ (triple_and_above k)).
End GroupoidFibres.

Section Hopf.
  Context `{Univalence}.
  Local Notation family := ProjectivePlane.complex_hopf.
  Local Notation chart := ProjectivePlane.complex_total_sphere.

  Definition complex_eta : psphere@{Set} 3 ->* psphere@{Set} 2 :=
    SuspendedComplexHopf.SuspendedComplexHopf.eta.

  (** In the join presentation, the projection is the first map
      of a dependent sum. Connectivity reduces the fibre check to
      the circle at the north pole. *)
  Local Definition circle_fibres : IsTruncMap 1 complex_eta.
  Proof.
    napply (istruncmap_compose 1 (chart^-1*) (@pr1 _ family)).
    - intro b.
      napply (istrunc_equiv_istrunc _ (hfiber_fibration b family)).
      refine (conn_point_elim (-1) (fun b => IsTrunc 1 (family b)) _ b).
      napply (istrunc_equiv_istrunc _ equiv_S1_Circle^-1).
      exact _.
    - intro z. apply istrunc_contr.
  Defined.

  Definition hopf_pi (k : nat) :
    GroupIsomorphism (Pi k.+3 (psphere 3)) (Pi k.+3 (psphere 2)) :=
    pi_groupoid_fibres complex_eta circle_fibres k.

  Definition hopf_pi_apply (k : nat) (z : Pi k.+3 (psphere 3)) :
    hopf_pi k z =
    (fmap (Pi k.+3) complex_eta : GroupHomomorphism _ _) z := idpath.

  Definition hopf_pi3 : GroupIsomorphism abgroup_Z (Pi 3 (psphere 2)) :=
    grp_iso_compose (hopf_pi 0) (grp_iso_inverse (sphere_degree 2)).

  Definition hopf_generator : Pi 3 (psphere 2) :=
    (fmap (Pi 3) complex_eta : GroupHomomorphism _ _) (sphere_generator 2).

  (** Compute with an arbitrary argument first, so that comparing
      the two maps need not unfold the universal sphere class. *)
  Local Definition gen_image {G : Group} (g : GroupIsomorphism (Pi 3 (psphere 3)) G) :
    grp_iso_compose g (grp_iso_inverse (sphere_degree 2)) 1%int =
    g (sphere_generator 2) := idpath.

  Definition hopf_pi3_one : hopf_pi3 1%int = hopf_generator :=
    gen_image (hopf_pi 0) @ hopf_pi_apply 0 (sphere_generator 2).

  Local Definition forget_pointing (p : psphere 3 ->* psphere 2) (z : Pi 3 (psphere 3)) :
    fmap (pPi 3) (Build_pMap p (point_eq p)) z =
    (fmap (Pi 3) p : GroupHomomorphism _ _) z := idpath.

  Definition hopf_projection : projection_class 2 (psphere 2) (isconnected_sn 0) complex_eta =
    hopf_generator := projection_class_computes 2 (psphere 2) (isconnected_sn 0)
      complex_eta (point_eq complex_eta) @ forget_pointing complex_eta (sphere_generator 2).

  (** A pointwise square-nullhomotopy of a map into a loop space
      survives looping. Apply this three times, then pass to classes. *)
  Local Open Scope mc_mult_scope.
  Local Definition double_loop_map {X Y : pType} (f : X ->* loops Y)
    (sq : forall x, f x @ f x = idpath) (z : Pi 3 X) :
    let a := (fmap (Pi 3) f : GroupHomomorphism (Pi 3 X) (Pi 3 (loops Y))) z in a * a = point _.
  Proof.
    pose (h := @SuspendedComplexHopf.SuspendedComplexHopf.loops_square_null H).
    revert z. rapply Trunc_ind.
    intro p.
    exact (ap tr (h _ _ _ (h _ _ _ (h _ _ f sq)) p)).
  Defined.

  Local Definition double_pow {G : Group} (x : G) : grp_pow x 2%int = x * x :=
    grp_pow_succ 1%int x @ ap (sg_op x) (grp_pow_succ 0%int x @ grp_unit_r x).

  Local Definition double_critical (p : psphere 3 ->* psphere 2)
    (sq : forall x, loop_susp_unit (psphere 2) (p x) @ loop_susp_unit (psphere 2) (p x) = idpath)
    (z : Pi 3 (psphere 3)) :
    grp_pow (critical_suspension 0 ((fmap (Pi 3) p : GroupHomomorphism _ _) z)
      : Pi 4 (psphere 3)) 2%int = point _.
  Proof.
    pose (u := loop_susp_unit (psphere 2)).
    pose (c := grp_iso_inverse (groupiso_pi_loops 2 (psphere 3))).
    refine (double_pow _ @ _).
    refine (ap (fun a : Pi 3 (loops (psphere 3)) => c a * c a) (fmap_comp (pPi 3) p u z)^ @ _).
    exact ((grp_homo_op c _ _)^ @ ap c (double_loop_map (u o* p) sq z) @ grp_homo_unit c).
  Defined.

  (** The reflection lemma of SuspendedComplexHopf gives the
      pointwise square-nullhomotopy for the suspension unit after η.
      This bounds the order of the suspended generator by two. *)
  Definition double_eta :
    grp_pow (critical_suspension 0 hopf_generator : Pi 4 (psphere 3)) 2%int = point _ :=
    double_critical complex_eta SuspendedComplexHopf.SuspendedComplexHopf.pair_down
      (sphere_generator 2).
End Hopf.

(** The suspension on positive homotopy groups. Naturality holds
    before imposing any connectivity or stability assumptions. *)
Definition suspension_hom (n : nat) (X : pType) :
  GroupHomomorphism (Pi n.+1 X) (Pi n.+2 (psusp X)) :=
  grp_homo_compose (grp_iso_inverse (groupiso_pi_loops n (psusp X)))
    (fmap (Pi n.+1) (loop_susp_unit X)).

Definition suspension_hom_natural (n : nat) {X Y : pType} (f : X ->* Y) (x : Pi n.+1 X) :
  suspension_hom n Y (fmap (pPi n.+1) f x) =
  fmap (pPi n.+2) (@fmap pType pType _ _ psusp _ X Y f) (suspension_hom n X x).
Proof.
  pose (g := @fmap pType pType _ _ psusp _ X Y f).
  pose (u := loop_susp_unit X).
  pose (v := loop_susp_unit Y).
  pose (E := pi_loops n.+1 (psusp X)).
  pose (F := pi_loops n.+1 (psusp Y)).
  apply (equiv_inj F).
  refine (eisretr F _ @ _ @ (fmap_pi_loops n.+1 g _)^).
  refine ((fmap_comp (pPi n.+1) f v x)^ @ _).
  refine (fmap2 (pPi n.+1) (loop_susp_unit_natural f) x @ _).
  refine (fmap_comp (pPi n.+1) u (fmap loops g) x @ _).
  exact (ap (fmap (pPi n.+1) (fmap loops g)) (eisretr E _)^).
Defined.

Section Square.
  Context `{Univalence}.
  Local Notation sigma_eta := SuspendedComplexHopf.SuspendedComplexHopf.sigma_eta.

  Definition suspended_eta : Pi 4 (psphere 3) := critical_suspension 0 hopf_generator.

  Definition suspend_four_two :
    GroupHomomorphism (Pi 4 (psphere 2)) (Pi 5 (psphere 3)) := suspension_hom 3 (psphere 2).

  (** The marked square η₃ ∘ η₄. Here η₃ is the actual suspended
      complex Hopf map and η₄ is the second suspension of the class. *)
  Definition eta_square : Pi 5 (psphere 3) :=
    fmap (pPi 5) sigma_eta (stable_suspension 1 0 suspended_eta).

  Definition suspend_after_hopf (x : Pi 4 (psphere 3)) :
    suspend_four_two (hopf_pi 1 x) = fmap (pPi 5) sigma_eta (stable_suspension 1 0 x).
  Proof.
    refine (ap suspend_four_two (hopf_pi_apply 1 x) @ _).
    exact (suspension_hom_natural 3 complex_eta x).
  Defined.

  Definition eta_square_naturality :
    suspend_four_two (hopf_pi 1 suspended_eta) = eta_square :=
    suspend_after_hopf suspended_eta.

  (** Factoring through the homomorphism π₄(S³) → π₄(S²) → π₅(S³)
      transfers the doubling law and reflects nonvanishing. *)
  Local Definition through_hopf : GroupHomomorphism (Pi 4 (psphere 3)) (Pi 5 (psphere 3))
    := grp_homo_compose suspend_four_two (hopf_pi 1).

  Local Definition through_hopf_apply (x : Pi 4 (psphere 3)) :
    through_hopf x = suspend_four_two (hopf_pi 1 x) := idpath.

  Local Definition through_hopf_mark :
    through_hopf suspended_eta = eta_square :=
    through_hopf_apply suspended_eta @ eta_square_naturality.

  Definition double_eta_square : grp_pow eta_square 2%int = point _.
  Proof.
    refine (ap (fun x : Pi 5 (psphere 3) => grp_pow x 2%int) through_hopf_mark^ @ _).
    exact ((grp_pow_natural through_hopf 2%int suspended_eta)^
      @ ap through_hopf double_eta @ grp_homo_unit through_hopf).
  Defined.

  Definition eta_square_detects (nonzero : eta_square = point _ -> Empty) :
    suspended_eta = point _ -> Empty.
  Proof.
    intro e.
    exact (nonzero (through_hopf_mark^ @ ap through_hopf e @ grp_homo_unit through_hopf)).
  Defined.

  (** Only this final step invokes surjectivity outside the
      Freudenthal range. Lift along the Hopf isomorphism before
      eliminating the two alternatives in π₄(S³). *)
  Definition eta_square_cases (onto : IsSurjection suspend_four_two)
    (cases : forall x : Pi 4 (psphere 3), merely ((x = point _) + (x = suspended_eta)))
    (y : Pi 5 (psphere 3)) : merely ((y = point _) + (y = eta_square)).
  Proof.
    refine (Trunc_rec _ (@center _ (onto y))). intros [u p].
    pose (x := (hopf_pi 1)^-1 u).
    assert (q : through_hopf x = y).
    { exact (through_hopf_apply x @ ap suspend_four_two (eisretr (hopf_pi 1) u) @ p). }
    refine (Trunc_rec _ (cases x)). intros [e|e].
    - exact (tr (inl (q^ @ ap through_hopf e @ grp_homo_unit through_hopf))).
    - exact (tr (inr (q^ @ ap through_hopf e @ through_hopf_mark))).
  Defined.
End Square.

(** The first suspension quotient, with its generator kept visible. *)
(** The two-element group with false as zero and true as one. *)
Definition cyclic_two : AbGroup@{Set}.
Proof.
  snapply Build_AbGroup'.
  - exact Bool.
  - exact false.
  - exact idmap.
  - exact (fun a b : Bool => if a then negb b else b).
  - exact hset_bool.
  - intros [] []; reflexivity.
  - intros [] [] []; reflexivity.
  - intro b; reflexivity.
  - intros []; reflexivity.
Defined.

Section TwoElements.
  Context {G : Group} (x : G).

  Definition stem_two_map (square : x * x = point G) :
    GroupHomomorphism cyclic_two G.
  Proof.
    refine (@Build_GroupHomomorphism cyclic_two G (fun b => if b then x else point G) _).
    intros [] [].
    - exact square^.
    - exact (grp_unit_r x)^.
    - exact (grp_unit_l x)^.
    - exact (grp_unit_l (point G))^.
  Defined.

  Definition stem_two_iso (square : x * x = point G) (nonzero : x <> point G)
    (covers : forall y : G, merely ((y = point G) + (y = x))) :
    GroupIsomorphism cyclic_two G.
  Proof.
    refine (Build_GroupIsomorphism _ _ (stem_two_map square) _).
    snapply isequiv_surj_emb.
    - apply BuildIsSurjection. intro y.
      refine (Trunc_rec _ (covers y)).
      intros [p | p].
      + exact (tr (false; p^)).
      + exact (tr (true; p^)).
    - apply isembedding_isinj_hset.
      intros [] [] p.
      + reflexivity.
      + contradiction (nonzero p).
      + contradiction (nonzero p^).
      + reflexivity.
  Defined.

  (** Exhaustion alone supplies the order bound by cancellation. *)
  Definition stem_two_chart (nonzero : x <> point G)
    (covers : forall y : G, merely ((y = point G) + (y = x))) :
    GroupIsomorphism cyclic_two G.
  Proof.
    refine (stem_two_iso _ nonzero covers).
    refine (Trunc_rec _ (covers (x * x))).
    intros [p | p].
    - exact p.
    - contradiction (nonzero ((grp_cancelL1 (z:=x))^-1 p)).
  Defined.
End TwoElements.

(** The integer coordinate used below is read modulo two by raising the
    distinguished Boolean to the given power. *)
Definition parity_hom : GroupHomomorphism abgroup_Z cyclic_two :=
  @grp_pow_homo cyclic_two true.

Definition parity_double (n : Int) (s : (n = 2%int) + (n = (-2)%int)) :
  parity_hom n = false.
Proof.
  destruct s as [p|p]; exact (ap parity_hom p).
Defined.

Section BinaryImage.
  Context {G H : Group} (q : GroupHomomorphism G H) (onto : IsSurjection q)
    (chart : GroupIsomorphism abgroup_Z G)
    (x : H) (mark : q (chart 1%int) = x) (twice : grp_pow x 2%int = point H).

  Local Definition order_bound : x * x = point H :=
    (grp_pow_succ 1%int x @ ap (sg_op x) (grp_pow_succ 0%int x @ grp_unit_r x))^ @ twice.

  (** Every element lifts. The parity of any lift tells us which of
      the two possible values we have, even if they coincide. *)
  Local Definition binary_image (y : H) : merely ((y = point H) + (y = x)).
  Proof.
    refine (Trunc_rec _ (center (Tr (-1) (hfiber q y)))).
    intros [a p].
    pose (f := stem_two_map x order_bound).
    pose (n := grp_iso_inverse chart a).
    assert (read : f (parity_hom n) = y).
    { refine (grp_pow_natural f n true @ ap (fun v => grp_pow v n) mark^ @ _).
      refine ((grp_pow_natural q n (chart 1%int))^ @ ap q _ @ p).
      refine ((grp_pow_natural chart n 1%int)^ @ _).
      refine (ap chart (abgroup_Z_ab_mul _ _ @ int_mul_1_r _) @ _).
      exact (eisretr chart a). }
    destruct (parity_hom n).
    - exact (tr (inr read^)).
    - exact (tr (inl read^)).
  Defined.
End BinaryImage.

(** A parity test vanishing on a generator of the kernel vanishes
    on all of it. An odd class therefore survives the quotient. *)
Local Definition odd_survives {G H : Group} (q : G -> H) (w : G)
  (kernel : forall y : G, (q y = point H) <~> merely {n : Int & grp_pow w n = y})
  (read : GroupHomomorphism G cyclic_two) (x : G) (odd : read x = true)
  (even : read w = false) : q x <> point H.
Proof.
  intro e.
  refine (Trunc_rec _ (kernel x e)). intros [n p].
  apply true_ne_false.
  exact (odd^ @ ap read p^ @ grp_pow_natural read n w
    @ ap (fun v => grp_pow (G:=cyclic_two) v n) even @ grp_pow_unit n).
Defined.

Definition pi4_suspension : GroupHomomorphism
    (Pi 3 (psphere@{Set} 2)) (Pi 4 (psphere@{Set} 3)) :=
  grp_homo_compose (grp_iso_inverse (groupiso_pi_loops 2 (psphere 3)))
    (fmap (Pi 3) (loop_susp_unit (psphere 2))).

Definition pi4_suspension_beta (x : Pi 3 (psphere@{Set} 2)) :
  pi4_suspension x = critical_suspension 0 x := idpath.

Local Definition first_model `{Univalence}
  (chart : GroupIsomorphism abgroup_Z (Pi 3 (psphere@{Set} 2)))
  (z : Pi 3 (psphere@{Set} 2)) (mark : chart 1%int = z)
  (twice : grp_pow (critical_suspension 0 z : Pi 4 (psphere@{Set} 3)) 2%int = point _) :
  forall y : Pi 4 (psphere@{Set} 3),
    merely ((y = point _) + (y = critical_suspension 0 z)).
Proof.
  refine (binary_image pi4_suspension (brunerie_suspension_surjective 0) chart
    (critical_suspension 0 z) _ twice).
  exact (ap pi4_suspension mark @ pi4_suspension_beta z).
Defined.

Local Definition generator_odd {G : Group} (chart : GroupIsomorphism abgroup_Z G)
  (z : G) (mark : chart 1%int = z) : parity_hom (grp_iso_inverse chart z) = true :=
  ap parity_hom (ap (grp_iso_inverse chart) mark^ @ eissect chart 1%int).

Local Definition generator_survives `{Univalence}
  (chart : GroupIsomorphism abgroup_Z (Pi 3 (psphere@{Set} 2)))
  (z : Pi 3 (psphere@{Set} 2)) (mark : chart 1%int = z)
  (e : parity_hom (grp_iso_inverse chart (whitehead_square_class 0)) = false) :
  critical_suspension 0 z <> point (Pi 4 (psphere@{Set} 3)) :=
  @odd_survives (Pi 3 (psphere 2)) (Pi 4 (psphere 3)) (critical_suspension 0)
    (whitehead_square_class 0) (brunerie_suspension_kernel 0)
    (grp_homo_compose parity_hom (grp_iso_inverse chart)) z (generator_odd chart z mark) e.

Section MarkedBinary.
  Context {G : Group} (x : G)
    (covers : forall y : G, merely ((y = point G) + (y = x)))
    {P : Type} (nonzero : P -> x <> point G).
  Local Definition marked_base (e : P) := stem_two_chart x (nonzero e) covers.
  Local Definition marked_base_one (e : P) : marked_base e true = x := idpath.
End MarkedBinary.

Section FirstStem.
  Context `{Univalence}.
  Let w := whitehead_square_class 0.
  Local Notation B := (Pi 4 (psphere@{Set} 3)).

  (** The order bound and the two possible values are unconditional.
      They do not yet distinguish zero from the suspended Hopf class. *)
  Definition first_covers := first_model _ _ hopf_pi3_one double_eta.

  (** For the reverse bound the parity of the Whitehead coefficient
      suffices. No orientation of the square has to be chosen. *)
  Definition whitehead_even := parity_hom (grp_iso_inverse hopf_pi3 w) = false.

  Definition whitehead_degree_even
    (degree : (grp_iso_inverse hopf_pi3 w = 2%int) + (grp_iso_inverse hopf_pi3 w = (-2)%int)) :
    whitehead_even := parity_double _ degree.

  Definition first_nonzero := generator_survives _ _ hopf_pi3_one.

  Definition first_quotient := @marked_base B _ first_covers _ first_nonzero.
  Definition first_quotient_at_one := @marked_base_one B _ first_covers _ first_nonzero.
End FirstStem.

(** Any two generators of a cyclic group have the same image in ℤ/2.
    This lets us change the orientation of a fundamental class freely. *)
Local Definition parity_ext (x y : Bool)
  (xy : x = false -> y = false) (yx : y = false -> x = false) : x = y.
Proof.
  destruct x, y.
  - reflexivity.
  - exact (yx idpath).
  - exact (xy idpath)^.
  - reflexivity.
Defined.

Section Cyclic.
  Context {G : Group} (g : G) (degree : G -> Int)
    (generate : forall x : G, grp_pow g (degree x) = x).

  Local Definition zero_on_generator (f : GroupHomomorphism G cyclic_two)
    (p : f g = false) (x : G) : f x = false :=
    ap f (generate x)^ @ grp_pow_natural f (degree x) g
      @ ap (fun v => grp_pow (G:=cyclic_two) v (degree x)) p
      @ grp_pow_unit (degree x).

  Definition cyclic_generator_parity (f : GroupHomomorphism G cyclic_two)
    (e : GroupIsomorphism G G) : f (e g) = f g.
  Proof.
    refine (parity_ext _ _ _ _).
    - intro p.
      exact (ap f (eisretr e g)^
        @ zero_on_generator (grp_homo_compose f e) p (grp_iso_inverse e g)).
    - intro p. exact (zero_on_generator f p (e g)).
  Defined.
End Cyclic.

Section Spheres.
  Context `{Univalence} (k : nat).
  Local Notation A := (Pi k.+1 (psphere@{Set} k.+1)).

  Definition sphere_generator_parity (f : GroupHomomorphism A cyclic_two)
    (e : GroupIsomorphism A A) : f (e (sphere_generator k)) = f (sphere_generator k) :=
    cyclic_generator_parity (sphere_generator k) (sphere_degree k)
      (sphere_degree_decomposition k) f e.
End Spheres.
