(** The suspension isomorphism taking η ∘ Ση to Ση ∘ Σ²η. *)
From HoTT Require Import Basics Types HSet HFiber Pointed Truncations Spaces.Spheres Spaces.Int
  Homotopy.Suspension Homotopy.HSpace Homotopy.HSpaceS1 Homotopy.Hopf Homotopy.Join
  Homotopy.Wedge Homotopy.HomotopyGroup Algebra.Groups.Group Algebra.AbGroups.AbelianGroup
  Algebra.AbGroups.Z.
From HoTT.WildCat Require Import Core Equiv.
From WhiteheadCell Require Import WhiteheadFiber WhiteheadCommutator
  WhiteheadSphere BrunerieConvention.
From HopfResearch Require Import SphereDegree BrunerieTheorem JamesKernel.
Require HopfStage ProjectivePlane OrbitTorusReading TorusHopfCoordinates.
Require Import SphereMaps HopfClasses WhiteheadParity JamesComparison.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** The universal folded Whitehead map for S² factors through the
    Whitehead square. A quaternionic action gives centrality of the
    loops lifted along the complex Hopf fibration. *)
Local Notation C := (psphere@{Set} 1).
Local Notation T := (psphere@{Set} 2).
Local Notation Q := (psphere@{Set} 3).
Local Notation u := (loop_susp_unit C).

(** A loop through an orbit map commutes with every loop. It is
    enough that the map acting at the base point be an equivalence. *)
Local Definition orbit_central `{Funext} {A B X : Type}
  (f : A -> B -> X) (a : A) (b : B) (e : IsEquiv (f a))
  (g : A -> X) (h : forall x, f x b = g x)
  (p : a = a) (q : g a = g a) : ap g p @ q = q @ ap g p.
Proof.
  destruct (path_forall (fun x => f x b) g h).
  pose (j := @equiv_ap _ _ (f a) e b b).
  rewrite <- (eisretr j q).
  exact (concat_Ap (fun x => ap (fun y => f y x) p) (j^-1 q))^.
Defined.

Local Notation family := ProjectivePlane.complex_hopf.
Local Notation E := (psigma family).
Local Notation chart := ProjectivePlane.complex_total_sphere.

Section ActionOnSphere.
  Import OrbitTorusReading.OrbitTorusReading.
  Context `{Univalence}.
  Local Notation phase := TorusHopfCoordinates.phase_coordinate.
  Local Notation zero := (point A.K).
  Local Notation coord := (A.coordinate phase).
  Local Notation act := (A.left_action phase).
  Local Instance quaternion_hspace : IsHSpace Q := HopfStage.sphere3_hspace.
  Local Instance K_connected : IsConnected (Tr 0) A.K :=
    @isconnected_pred 0 _ (@isconnected_trunc T 1 2 (isconnected_sn 0)).

  (** The action is fibrewise over K = Tr₂S². Since K is connected,
      it suffices to check invertibility on the distinguished fibre,
      where the action is left multiplication on S³. *)
  Local Definition act_equiv (a : Q) (k : A.K) : IsEquiv (act a k).
  Proof.
    refine (conn_point_elim (-1) (A:=A.K) (fun z => IsEquiv (act a z)) _ k).
    pose (e := equiv_isequiv (equiv_functor_join phase phase oE
      (pointed_equiv_equiv HopfStage.join_circles_sphere3)^-1)).
    refine (@cancelR_isequiv _ _ _ coord (act a zero) e _).
    exact (@isequiv_homotopic _ _ (coord o hspace_op a) _
      (@isequiv_compose _ _ _ (hspace_op a)
        (@isequiv_hspace_left_op _ Q quaternion_hspace _ a) coord e)
      (fun x => (A.action_at phase a x)^)).
  Defined.

  Local Definition rotate (a : Q) : sig A.fiber <~> T :=
    surface oE equiv_functor_sigma_id (fun k => Build_Equiv _ _ (act a k) (act_equiv a k)).
  Local Definition north : sig A.fiber := (zero;coord (point Q)).

  Local Definition rotate_north (x : E) : rotate (chart x) north = x.1.
  Proof.
    change (surface (zero;act (chart x) zero (coord (point Q))) = x.1).
    refine (ap (fun y => surface (zero;y)) (A.action_at phase (chart x) (point Q)) @ _).
    refine (ap (fun z => surface (zero;coord z)) (right_identity (chart x)) @ _).
    refine (projection_at (chart x) @ _).
    exact (ap pr1 (eissect chart x)).
  Defined.

  Definition hopf_central (p : loops E) (q : loops T) :
    ap pr1 p @ q = q @ ap pr1 p :=
    orbit_central (fun x : E => rotate (chart x)) (point E) north _ pr1 rotate_north p q.
End ActionOnSphere.

(** The fibre coordinate records the part contributed by the
    suspension unit. Its removal leaves a loop lifting to S³. *)
Section Factorization.
  Context `{Univalence}.
  Local Definition angle (p : loops T) : C := transport family p (point C).
  Local Definition residue (p : loops T) : loops T := p @ (u (angle p))^.

  Local Definition closed (p : loops T) : angle (residue p) = point C.
  Proof.
    refine (transport_pp family p (u (angle p))^ (point C) @ _).
    apply moveR_transport_V.
    exact (hopf_retraction C (angle p))^.
  Defined.

  Local Definition commutes (p q : loops T) : residue p @ q = q @ residue p.
  Proof.
    pose (l := path_sigma family (point E) (point E) (residue p) (closed p)).
    pose (c := hopf_central l q).
    unfold l in c.
    rewrite ap_pr1_path_sigma in c.
    exact c.
  Defined.

  Local Definition edge (p r : loops T) :
    (r @ p) @ (residue r)^ = residue p @ (u (angle r) @ u (angle p)).
  Proof.
    refine (_ @ concat_pp_p (residue p) _ _).
    rewrite (commutes p (u (angle r))), (concat_pp_p (u (angle r))).
    refine (_ @ whiskerL _ (concat_pp_p p _ _ @ whiskerL p (concat_Vp _) @ concat_p1 _)^).
    apply moveR_pV.
    rewrite <- (commutes r _), concat_p_pp.
    unfold residue. rewrite concat_pV_p. reflexivity.
  Defined.

  Local Notation J := (pjoin (loops T) (loops T)).
  Local Notation W := (brunerie_word C).
  Local Notation V := (@pointed_join_wedge_fiber T T).
  Local Notation fold := (wedge_rec (@pmap_idmap T) (@pmap_idmap T)).
  Local Notation F := (fold o whitehead_join (X:=T) (Y:=T) (point T,point T)).

  (** Under the wedge-fibre equivalence, the second edge coordinate
      occurs with the opposite orientation. The central residues give
      the two vertex homotopies on the join. *)
  Local Definition angles : J ->* pjoin C C :=
    Build_pMap (functor_join angle (angle o inverse)) 1.

  Local Definition on_join :
    james_boundary 0 o* V ==* W o* angles.
  Proof.
    snapply Build_pHomotopy.
    - snapply (Join_ind_FlFFr angles W F).
      + exact residue.
      + exact (fun q => (residue q^)^).
      + intros p q.
        change (ap F (jglue p q) @ (residue q^)^ =
          residue p @ ap W (ap (functor_join angle (angle o inverse)) (jglue p q))).
        refine (whiskerR (whitehead_fold_edge p q) _ @ edge p q^ @ _).
        apply whiskerL. symmetry.
        refine (ap (ap W) (functor_join_beta_jglue _ _ p q) @ _).
        exact (Join_rec_beta_jglue (fun _ : C => point T) (fun _ : C => point T)
          (fun a b => u b @ u a) (angle p) (angle q^)).
    - exact (whiskerL 1 (ap inverse (point_eq u))).
  Defined.

  Definition boundary_parameter : pfiber (wedge_incl T T) ->* Q :=
    whitehead_join_to_sphere 0 o* (angles o* V^-1*).

  Definition boundary_factor : james_boundary 0 ==*
    brunerie_sphere_square 0 o* boundary_parameter.
  Proof.
    refine ((pmap_precompose_idmap (james_boundary 0))^* @* _).
    refine (pmap_postwhisker _ (peisretr V)^* @* _).
    refine ((pmap_compose_assoc _ _ _)^* @* pmap_prewhisker _ on_join @* _).
    refine (pmap_compose_assoc _ _ _ @* _).
    refine (_ @* (pmap_compose_assoc _ _ _)^*).
    apply pmap_postwhisker.
    refine ((pmap_postcompose_idmap _)^* @* _).
    refine (pmap_prewhisker _ (peissect (whitehead_join_to_sphere 0))^* @* _).
    exact (pmap_compose_assoc _ _ _).
  Defined.
End Factorization.

(** Suspension π₄(S²) → π₅(S³) has zero kernel. The power map determined
    by the Whitehead coefficient vanishes on the first stem. *)
Local Notation S2 := (psphere@{Set} 2).
Local Notation S3 := (psphere@{Set} 3).
Local Notation P := (pPi 4).

Local Definition read_power {G : Group} (e : GroupIsomorphism abgroup_Z G)
  (x : G) (mark : e 1%int = x) (y : G) :
  grp_pow x (grp_iso_inverse e y) = y.
Proof.
  refine (ap (fun z : G => grp_pow z _) mark^ @ _).
  refine ((grp_pow_natural e _ 1%int)^ @ _).
  exact (ap e (abgroup_Z_ab_mul _ _ @ int_mul_1_r _) @ eisretr e y).
Defined.

Local Definition even_power {G : Group} (e : GroupIsomorphism cyclic_two G)
  (k : Int) (even : parity_hom k = false) (z : G) : grp_pow z k = point G.
Proof.
  refine (ap (fun a : G => grp_pow a k) (eisretr e z)^ @ _).
  refine ((grp_pow_natural e k _)^ @ _ @ grp_homo_unit e).
  apply (ap e). destruct (e^-1 z).
  - exact even.
  - exact (grp_pow_unit (G:=cyclic_two) k).
Defined.

Local Definition iso_of_kernel {A B : Group} (f : GroupHomomorphism A B)
  (onto : IsSurjection f) (kernel : forall x : A, f x = point B -> x = point A) :
  GroupIsomorphism A B.
Proof.
  refine (Build_GroupIsomorphism _ _ f (@isequiv_surj_emb _ _ f onto _)).
  apply isembedding_isinj_hset.
  intros x y p. apply grp_moveL_M1. apply kernel.
  exact (grp_homo_op f _ _ @ ap011 (@sg_op B _) (grp_homo_inv f y) p @ grp_inv_l _).
Defined.

Section Second.
  Context `{Univalence}.
  Local Notation coeff := (grp_iso_inverse hopf_pi3 (whitehead_square_class 0)).
  Local Notation square := (brunerie_sphere_square 0).

  Local Definition conn3 : IsConnected (Tr 0) S3 :=
    @isconnected_pred 0 S3 (@isconnected_pred 1 S3 (isconnected_sn 1)).
  Local Notation pow := (power_map HopfStage.sphere3_hspace conn3).

  Local Definition hopf_power (p : S3 ->* S2) (k : Int) (z : Pi 3 S3) :
    fmap (pPi 3) (p o* pow k) z =
    grp_pow ((fmap (Pi 3) p : GroupHomomorphism _ _) z) k.
  Proof.
    refine (fmap_comp (pPi 3) (pow k) p z @ _).
    refine (ap (fmap (pPi 3) p) (power_map_pi HopfStage.sphere3_hspace conn3 k 2 z) @ _).
    exact (grp_pow_natural (fmap (Pi 3) p) k z).
  Defined.

  Local Definition square_class (z : Pi 3 S3) :
    fmap (pPi 3) square z =
    (fmap (Pi (Core.nat_add 0 2).+1) square : GroupHomomorphism _ _) z :=
    idpath.

  (** Recover the pointed map up to mere homotopy from its value on
      the sphere generator. No integer sign convention is needed. *)
  Local Definition compare_power (w p : S3 ->* S2) (k : Int)
    (coef : grp_pow ((fmap (Pi 3) p : GroupHomomorphism _ _) (sphere_generator 2)) k =
            fmap (pPi 3) w (sphere_generator 2)) : merely (w ==* p o* pow k) :=
    sphere_detects 2 w (p o* pow k) (coef^ @ (hopf_power p k (sphere_generator 2))^).

  Local Definition square_value :
    fmap (pPi 3) square (sphere_generator 2) = whitehead_square_class 0 :=
    square_class (sphere_generator (Core.nat_add 0 2)).

  Local Definition coefficient :
    grp_pow hopf_generator coeff = fmap (pPi 3) square (sphere_generator 2) :=
    read_power hopf_pi3 hopf_generator hopf_pi3_one (whitehead_square_class 0) @ square_value^.

  (** Expand the name of the Hopf class before computing any powers. *)
  Local Strategy -100 [hopf_generator].
  Local Definition square_factor : merely (square ==* complex_eta o* pow coeff) :=
    compare_power square complex_eta coeff coefficient.

  Definition square_kills_four (z : Pi 4 S3) :
    fmap P square z = point _.
  Proof.
    refine (Trunc_rec _ square_factor). intro h.
    refine (fmap2 P h z @ fmap_comp P (pow coeff) complex_eta z @ _).
    refine (ap (fmap P complex_eta) _ @ point_eq (fmap P complex_eta)).
    exact (power_map_pi HopfStage.sphere3_hspace conn3 coeff 3 z @
      even_power (first_quotient square_even) coeff square_even z).
  Defined.

  (** The James comparison lifts each kernel class to the folded
      boundary. Its factorization through the square now kills it. *)
  Definition suspension_four_injective_at_zero (x : Pi 4 S2)
    (v : suspend_four_two x = point _) : x = point _.
  Proof.
    refine (Trunc_rec _ (j2_four_kernel_boundary x (suspension_four_kernel x v))).
    intros [a p].
    refine (p^ @ fmap2 P boundary_factor a @ _).
    exact (fmap_comp P boundary_parameter square a @
      square_kills_four (fmap P boundary_parameter a)).
  Defined.

  (** In this particular degree suspension is an isomorphism even
      though the general stable range starts later. *)
  Definition suspension_four_iso : GroupIsomorphism (Pi 4 S2) (Pi 5 S3) :=
    iso_of_kernel suspend_four_two
      (suspend_four_two_onto j2_bottom_onto (james_four_onto S2 (isconnected_sn 0)))
      suspension_four_injective_at_zero.

  Definition suspension_four_beta (z : Pi 4 S2) :
    suspension_four_iso z = suspend_four_two z := idpath.
End Second.
