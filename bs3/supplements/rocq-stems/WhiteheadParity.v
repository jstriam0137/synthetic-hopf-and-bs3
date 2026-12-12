(** The Whitehead square of S² has even Hopf coefficient. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres
  Homotopy.Suspension Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.Hopf
  Homotopy.Join Homotopy.HomotopyGroup Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT.WildCat Require Import Core Equiv PointedCat.
From WhiteheadCell Require Import WhiteheadSphere BrunerieConvention.
From HopfResearch Require Import SphereDegree BrunerieTheorem.
Require ProjectivePlane HopfSpinLift HopfStage.
Require Import HopfClasses SphereMaps.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** The Whitehead square of S², expressed using the complex Hopf fibration.
    Our join edge runs from the first circle to the second. The folded
    Whitehead word reads the second suspension unit before the first. *)
Local Notation C := (psphere@{Set} 1).
Local Notation T := (psphere@{Set} 2).
Local Notation J := (pjoin C C).
Local Notation u := (loop_susp_unit C).
Local Notation bar := HopfStage.complex_conj.
Local Notation mul := sgop_s1.

(** Both vertices go to the base point of X. The family f supplies
    the image of each join edge. *)
Definition join_loops {X : pType} (f : C -> C -> loops X) : J ->* X :=
  Build_pMap (Join_rec (fun _ => point X) (fun _ => point X) f) 1.

(** Compare the concatenated units and the unit of the product. *)
Definition defect (a b : C) : loops T := (u a @ u b) @ (u (mul a b))^.

(** Conjugation preserves the chosen point and is homotopic to
    reflection. Reflection inverts the loop assigned by the unit. *)
Local Definition reflection (a : C) : susp_neg (Sphere 0) a = bar a :=
  ap (susp_neg _) (HopfStage.complex_neg_id a)^ @ susp_neg_inv _ (bar a).

Definition flip_first : J <~>* J.
Proof.
  pose (c := Build_Equiv _ _ bar (isequiv_homotopic (susp_neg _) reflection)).
  exact (Build_pEquiv' (equiv_functor_join c equiv_idmap) 1).
Defined.

Local Definition inverse_unit (a : C) : u (bar a) = (u a)^.
Proof.
  refine (ap u (reflection a)^ @ _).
  apply moveL_V1.
  exact (HopfSpinLift.reflected_norm_null (point T) u (point_eq u)
    (ap u (merid (point (psphere 0)))^ @ point_eq u) a).
Defined.

Local Definition cancel_tail {X : Type} {x : X} (p q r : x = x) :
  ((p @ q) @ r^) @ ((q @ p) @ r^)^ = (p @ q) @ (p^ @ q^).
Proof.
  rewrite inv_pp, inv_V, inv_pp.
  rewrite concat_pp_p, concat_V_pp.
  reflexivity.
Defined.

Section Difference.
  Context `{Univalence}.

  (** After conjugating the first input, the endpoint homotopies
      turn the word into a commutator. Its two factors share the
      same final unit by commutativity on the circle. *)
  Local Definition difference_edge (a b : C) :
    (u b @ u (bar a)) @ (u b)^ = (u a)^ @ (defect a b @ (defect b a)^).
  Proof.
    unfold defect.
    rewrite (commutative_sgop_s1 b a), cancel_tail, inverse_unit.
    rewrite (concat_pp_p (u a) (u b)), concat_V_pp, concat_pp_p.
    reflexivity.
  Defined.

  Definition word_difference :
    brunerie_word C o* flip_first ==*
      join_loops (X:=T) (fun a b => defect a b @ (defect b a)^).
  Proof.
    snapply Build_pHomotopy.
    - snapply (Join_ind_FFlFr (functor_join bar idmap) (brunerie_word C)
        (join_loops (X:=T) (fun a b => defect a b @ (defect b a)^))).
      + exact (fun a => (u a)^).
      + exact (fun b => (u b)^).
      + intros a b.
        cbn beta.
        rewrite functor_join_beta_jglue, !Join_rec_beta_jglue.
        exact (difference_edge a b).
    - cbn.
      exact (ap inverse (point_eq u)).
  Defined.
End Difference.

Section Lift.
  Context `{Univalence}.
  Local Notation e := (point C).
  Local Notation family := ProjectivePlane.complex_hopf.
  Local Notation E := (psigma family).
  Local Notation chart := ProjectivePlane.complex_total_sphere.

  (** Transport along u(a) is left multiplication by a. The first
      two parts of the defect take the marked fibre point e to ba.
      The reverse path for ab then takes it back to e. *)
  Local Definition unit_transport (a x : C) :
    transport family (u a) x = mul a x.
  Proof.
    refine (transport_pp family (merid a) (merid e)^ x @ _).
    apply moveR_transport_V.
    refine (@transport_hopf_construction H C hspace_s1 _ a x @ _).
    exact (@transport_hopf_construction H C hspace_s1 _ e (mul a x))^.
  Defined.

  Local Definition closed_defect (a b : C) :
    transport family (defect a b) e = e.
  Proof.
    refine (transport_pp family (u a @ u b) (u (mul a b))^ e @ _).
    apply moveR_transport_V.
    refine (transport_pp family (u a) (u b) e @ _).
    rewrite !unit_transport, !rightidentity_s1.
    exact (commutative_sgop_s1 b a).
  Defined.

  Local Definition lifted (a b : C) : loops E :=
    path_sigma family (point E) (point E) (defect a b) (closed_defect a b).

  Definition defect_lift (a b : C) : loops (psphere 3) :=
    fmap loops chart (lifted a b).

  Local Definition project := Build_pMap (A:=E) (B:=T) pr1 1.

  (** Pass through the pointed equivalence between the total space
      and S³. Keeping the projection and equivalence abstract here
      avoids computing the join chart on individual loops. *)
  Local Definition chart_loop {A B D : pType} (f : A ->* D) (i : A <~>* B) (p : loops A) :
    fmap loops (f o* i^-1*) (fmap loops i p) = fmap loops f p.
  Proof.
    refine ((fmap_comp loops i (f o* i^-1*) p)^ @ _).
    exact (fmap2 loops (pmap_compose_assoc f i^-1* i @*
      pmap_postwhisker f (peissect i) @* pmap_precompose_idmap f) p).
  Defined.

  Local Definition project_loop (p : loops E) :
    fmap loops project p = ap pr1 p :=
    concat_1p _ @ concat_p1 _.

  Definition defect_projects (a b : C) :
    fmap loops complex_eta (defect_lift a b) = defect a b :=
    chart_loop project chart (lifted a b) @ project_loop (lifted a b) @
    @ap_pr1_path_sigma T family (point E) (point E) (defect a b) (closed_defect a b).
End Lift.

(** Parity of the Whitehead square of S². The lifted defect and its
    swapped copy have the same image under every homomorphism to ℤ/2.
    Their pointwise product therefore vanishes modulo two. *)
Local Notation P := (pPi 3).
Local Notation S3 := (psphere@{Set} 3).
Local Notation S2 := (psphere@{Set} 2).

Definition swap_join : J <~>* J.
Proof.
  snapply Build_pEquiv'.
  - exact (equiv_join_sym C C).
  - exact (jglue (point C) (point C))^.
Defined.

Local Definition map_pair {X Y : Type} (m : Y -> Y -> Y)
    (f g : X -> Y) {x y : X} (p : x = y) :
    ap (fun z => m (f z) (g z)) p =
    ap (fun u => m u (g x)) (ap f p) @ ap (m (f y)) (ap g p).
Proof. destruct p. reflexivity. Defined.

(** On join edges, multiplication of the two maps concatenates the
    loops. Swapping the two factors reverses the second edge. *)
Section JoinProduct.
  Context {X : pType} (h : IsHSpace X).
  Local Notation m := (@hspace_op _ h).
  Local Notation r := (@hspace_right_identity _ h).
  Local Notation l := (@hspace_left_identity _ h).

  Local Definition corner (agree : l (point X) = r (point X)) (p q : loops X) :
    (ap (fun x => m x (point X)) p @ ap (m (point X)) q) @ r (point X)
    = r (point X) @ (p @ q).
  Proof.
    rewrite concat_pp_p.
    refine (ap (fun t => ap (fun x => m x (point X)) p @ t) _ @ _).
    2: { refine (concat_p_pp _ (r (point X)) q @ _).
         refine (ap (fun t => t @ q) (concat_A1p r p) @ _).
         apply concat_pp_p. }
    exact ((1 @@ agree^) @ concat_A1p l q @ (agree @@ 1)).
  Defined.

  Local Definition multiplication (agree : l (point X) = r (point X))
    (d : C -> C -> loops X) (z : J) :
    join_loops (X:=X) (fun a b => d a b @ (d b a)^) z =
    m (join_loops d z) (join_loops d (swap_join z)).
  Proof.
    symmetry. revert z. snapply Join_ind_FlFr.
    - exact (fun _ => r (point X)).
    - exact (fun _ => r (point X)).
    - intros a b. rewrite map_pair.
      refine (ap (fun p => _ @ ap (m (point X)) p @ r (point X))
        (ap_compose (join_sym C C) (join_loops d) (jglue a b)) @ _).
      rewrite join_sym_beta_jglue, ap_V.
      unfold join_loops. cbn beta.
      rewrite !Join_rec_beta_jglue.
      apply corner, agree.
  Defined.
End JoinProduct.

Section Parity.
  Context `{Univalence}.

  (** Simple connectivity supplies mere agreement of the two unit
      paths. We eliminate it only into equality in a homotopy group. *)
  Local Definition product_class {X : pType} (m : IsHSpace X) (conn : IsConnected (Tr 1) X)
    (d : C -> C -> loops X) (z : Pi 3 J) :
    (fmap P (join_loops (X:=X) (fun a b => d a b @ (d b a)^)) z : Pi 3 X) =
    (fmap P (join_loops d) z : Pi 3 X) *
    (fmap P (join_loops d o* swap_join) z : Pi 3 X).
  Proof.
    refine (Trunc_rec _ (@merely_path_is0connected _ _
      (@isconnected_paths _ 0 X conn
        (@hspace_op _ m (point X) (point X)) (point X))
      (@hspace_left_identity _ m (point X)) (@hspace_right_identity _ m (point X)))).
    intro agree.
    exact (pi3_pointwise m (join_loops d) (join_loops d o* swap_join)
      (join_loops (X:=X) (fun a b => d a b @ (d b a)^)) (multiplication m agree d) z).
  Defined.

  Local Definition project_join {X Y : pType} (p : X ->* Y) (d : C -> C -> loops X) :
    p o* join_loops d ==* join_loops (X:=Y) (fun a b => fmap loops p (d a b)).
  Proof.
    snapply Build_pHomotopy.
    - refine (@Join_ind_FFlFr C C X Y (join_loops d) p _
        (fun _ => point_eq p) (fun _ => point_eq p) _).
      intros a b. unfold join_loops. cbn beta.
      rewrite !Join_rec_beta_jglue.
      apply moveL_Mp. reflexivity.
    - cbn. rewrite concat_1p, concat_p1. reflexivity.
  Defined.

  Local Definition project_inv {X Y : pType} (p : X ->* Y) (x : loops X) :
    fmap loops p (x^) = (fmap loops p x)^.
  Proof. pointed_reduce_rewrite. apply ap_V. Defined.

  Local Definition difference {X : pType} (d : C -> C -> loops X) (a b : C) :=
    d a b @ (d b a)^.

  Local Definition project_difference {X Y : pType} (p : X ->* Y)
    (d : C -> C -> loops X) (e : C -> C -> loops Y)
    (edge : forall a b, fmap loops p (d a b) = e a b) :
    p o* join_loops (X:=X) (difference d) ==* join_loops (X:=Y) (difference e).
  Proof.
    refine (project_join p (difference d) @* phomotopy_path _).
    apply (ap (@join_loops Y)).
    apply path_forall. intro a. apply path_forall. intro b.
    exact (fmap_loops_pp p (d a b) (d b a)^ @
      (edge a b @@ (project_inv p (d b a) @ ap inverse (edge b a)))).
  Defined.

  Local Definition fundamental : Pi 3 J :=
    fmap P (whitehead_sphere_join 0) (sphere_generator 2).

  (** Transfer orientation independence from the sphere to the join. *)
  Local Definition change_generator {G : Group}
    (e : GroupIsomorphism (Pi 3 S3) G) (f : GroupHomomorphism G cyclic_two)
    (t : GroupIsomorphism G G) :
    f (t (e (sphere_generator 2))) = f (e (sphere_generator 2)) :=
    ap f (eisretr e (t (e (sphere_generator 2))))^ @
    sphere_generator_parity 2 (grp_homo_compose f e)
      (grp_iso_compose (grp_iso_inverse e) (grp_iso_compose t e)).

  Local Definition iso_pi {X Y : pType} (s : X <~>* Y) (z : Pi 3 X) :
    (groupiso_pi_functor 2 s : GroupIsomorphism _ _) z = fmap P s z := idpath.

  Local Definition oriented {X : pType@{Set}} (e : S3 <~>* X)
    (f : GroupHomomorphism (Pi 3 X) cyclic_two) (s : X <~>* X) :
    f (fmap P s (fmap P e (sphere_generator 2))) = f (fmap P e (sphere_generator 2)).
  Proof.
    pose (b := iso_pi e (sphere_generator 2)).
    refine (ap (fun x => f (fmap P s x)) b^ @ _ @ ap f b).
    refine (ap f (iso_pi s _)^ @ _).
    exact (change_generator (groupiso_pi_functor 2 e) f (groupiso_pi_functor 2 s)).
  Defined.
  Local Definition invariant (f : GroupHomomorphism (Pi 3 J) cyclic_two)
    (s : J <~>* J) : f (fmap P s fundamental) = f fundamental :=
    oriented (whitehead_sphere_join 0) f s.

  Local Definition parity_cancel (x y : cyclic_two) (p : y = x) :
    x * y = false.
  Proof. destruct p. destruct y; reflexivity. Defined.

  Local Definition difference_even {X : pType@{Set}} (m : IsHSpace X)
    (conn : IsConnected (Tr 1) X) (d : C -> C -> loops X)
    (f : GroupHomomorphism (Pi 3 X) cyclic_two) :
    f (fmap P (join_loops (X:=X) (difference d)) fundamental) = false.
  Proof.
    refine (ap f (product_class m conn d fundamental) @ _).
    refine (grp_homo_op f _ _ @ parity_cancel _ _ _).
    refine (ap f (fmap_comp P swap_join (join_loops d) fundamental) @ _).
    exact (invariant (grp_homo_compose f (fmap (Pi 3) (join_loops d))) swap_join).
  Defined.

  Local Definition orient_map {Y : pType@{Set}} (w : J ->* Y)
    (s : J <~>* J) (f : GroupHomomorphism (Pi 3 Y) cyclic_two) :
    f (fmap P w fundamental) = f (fmap P w (fmap P s fundamental)) :=
    (invariant (grp_homo_compose f (fmap (Pi 3) w)) s)^.

  Local Definition pi_comp {X Y Z : pType@{Set}} (f : X ->* Y) (g : Y ->* Z)
    (x : Pi 3 X) : fmap P (g o* f) x = fmap P g (fmap P f x) :=
    fmap_comp P f g x.

  Local Definition pi_hom {X Y : pType@{Set}} {f g : X ->* Y} (h : f ==* g)
    (x : Pi 3 X) : fmap P f x = fmap P g x := fmap2 P h x.

  Local Definition projected_even {X Y : pType@{Set}} (m : IsHSpace X)
    (conn : IsConnected (Tr 1) X) (p : X ->* Y) (d : C -> C -> loops X)
    (e : C -> C -> loops Y) (edge : forall a b, fmap loops p (d a b) = e a b)
    (w : J ->* Y) (s : J <~>* J)
    (h : w o* s ==* join_loops (X:=Y) (difference e))
    (f : GroupHomomorphism (Pi 3 Y) cyclic_two) :
    f (fmap P w fundamental) = false.
  Proof.
    refine (orient_map w s f @ _).
    refine (ap f (pi_comp s w fundamental)^ @ _).
    refine (ap f (pi_hom h fundamental) @ _).
    refine (ap f (pi_hom (project_difference p d e edge) fundamental)^ @ _).
    refine (ap f (pi_comp (join_loops (X:=X) (difference d)) p fundamental) @ _).
    exact (difference_even m conn d (grp_homo_compose f (fmap (Pi 3) p))).
  Defined.

  Local Definition word_even (f : GroupHomomorphism (Pi 3 S2) cyclic_two) :
    f (fmap P (brunerie_word C) fundamental) = false.
  Proof.
    refine (projected_even HopfStage.sphere3_hspace (@isconnected_pred 1 S3 (isconnected_sn 1))
      complex_eta defect_lift defect defect_projects (brunerie_word C) flip_first _ f).
    exact word_difference.
  Defined.


  (** Compute with an arbitrary argument before inserting the
      fundamental class, to keep kernel conversion inexpensive. *)
  Local Definition compute_word (z : Pi 3 S3) :
    (fmap (Pi (Core.nat_add 0 2).+1) (brunerie_sphere_square 0) : GroupHomomorphism _ _) z =
    fmap P (brunerie_word C) (fmap P (whitehead_sphere_join 0) z) :=
    pi_comp (whitehead_sphere_join 0) (brunerie_word C) z.

  Local Definition compute_class :
    whitehead_square_class 0 = fmap P (brunerie_word C) fundamental :=
    compute_word (sphere_generator (Core.nat_add 0 2)).

  Definition whitehead_parity (f : GroupHomomorphism (Pi 3 S2) cyclic_two) :
    f (whitehead_square_class 0) = false :=
    ap f compute_class @ word_even f.

  Local Definition read_parity {G : Group} (h : GroupHomomorphism G cyclic_two)
    (e : GroupHomomorphism (Pi 3 S2) G) (z : Pi 3 S2) :
    h (e z) = grp_homo_compose h e z := idpath.

  Definition square_even : whitehead_even :=
    read_parity parity_hom (grp_iso_inverse hopf_pi3) (whitehead_square_class 0) @
    whitehead_parity (grp_homo_compose parity_hom (grp_iso_inverse hopf_pi3)).
End Parity.
