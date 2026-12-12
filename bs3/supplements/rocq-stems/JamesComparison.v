(** The degree-four comparison for the second James stage, its bottom and its boundary. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber Extensions Colimits.Pushout
  Modalities.Descent Spaces.Spheres Spaces.Int Spaces.Nat.Core Homotopy.Wedge
  Homotopy.HomotopyGroup Homotopy.Suspension Homotopy.ExactSequence Homotopy.BlakersMassey
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From HoTT.WildCat Require Import Core Equiv.
From WhiteheadCell Require Import BrunerieConvention.
From JamesStage Require Import JamesTwo.
From HopfResearch Require Import SphereDegree SuspensionKernel JamesKernel BrunerieTheorem.
Require Import HopfClasses.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** The bottom inclusion S² → J₂(S²) is onto on π₄. *)
(** The connecting map in degree four factors through the kernel
    of the fibre inclusion in degree three. *)
Definition fourth_onto_of_third_kernel `{Univalence} {X Y : pType}
  (f : X ->* Y)
  (ker : forall z, fmap (pPi 3) (pfib f) z = point _ -> z = point _) :
  IsSurjection (fmap (pPi 4) f).
Proof.
  pose (i := fmap (iterated_loops 3) (pfib f)).
  pose (j := fmap (iterated_loops 3) f).
  pose (fiber := @isexact_iterated_loops _ _ _ (pfib f) f (isexact_pfib f) 3).
  pose (boundary := @connecting_map _ _ _ i j fiber).
  pose (left := @isexact_connect_R _ _ _ i j fiber).
  pose (right := isexact_purely_fiberseq (@connect_fiberseq _ _ _ i j fiber)).
  pose (exact4 := @isexact_ptr_purely _ (-1) _ _ _ _ _ left).
  pose (complex3 := iscomplex_ptr 0 boundary i (@cx_isexact _ _ _ _ _ _ right)).
  apply BuildIsSurjection. intro y.
  refine (@isexact_preimage (Tr (-1)) _ _ _ _ _ exact4 y _).
  exact (ker _ (complex3 y)).
Defined.

(** In the integers the only element equal to its negative is zero. *)
Local Definition double_zero (n : Int) (h : (n+n)%int = 0%int) : n = 0%int.
Proof.
  pose (e := @grp_moveL_1V abgroup_Z n n h).
  pose (positive := fun z : Int => match z with posS _ => true | _ => false end).
  destruct n as [k| |k].
  - contradiction (false_ne_true (ap positive e)).
  - reflexivity.
  - contradiction (true_ne_false (ap positive e)).
Defined.

(** A class whose powers contain twice a generator has infinite order.
    Truncation elimination is into a proposition, so no exponent is chosen. *)
Definition contains_double_infinite {G : Group}
  (chart : GroupIsomorphism abgroup_Z G) (w : G)
  (rel : merely {a : Int & grp_pow w a = chart 2%int}) (n : Int)
  (h : grp_pow w n = point G) : n = 0%int.
Proof.
  refine (Trunc_rec _ rel). intros [a p].
  apply double_zero.
  apply (equiv_inj chart).
  pose (twice := abgroup_Z_ab_mul n 2%int @ int_mul_succ_r n 1%int
                    @ ap (int_add n) (int_mul_1_r n)).
  refine (ap chart twice^ @ _ @ (grp_homo_unit chart)^).
  refine (grp_pow_natural chart n 2%int @ ap (fun v => grp_pow v n) p^ @ _).
  exact ((grp_pow_int_mul a n w)^ @ ap (grp_pow w) (int_mul_comm a n)
      @ grp_pow_int_mul n a w @ ap (fun v => grp_pow v a) h @ grp_pow_unit a).
Defined.

(** The order bound on the suspended Hopf class puts twice the
    generator in the kernel of the critical suspension. *)
Local Definition double_in_kernel
  (chart : GroupIsomorphism abgroup_Z (Pi 3 (psphere@{Set} 2)))
  (z : Pi 3 (psphere@{Set} 2)) (mark : chart 1%int = z)
  (twice : grp_pow (critical_suspension 0 z : Pi 4 (psphere@{Set} 3)) 2%int = point _) :
  critical_suspension 0 (chart 2%int) = point _.
Proof.
  pose (f := grp_homo_compose pi4_suspension chart).
  refine ((pi4_suspension_beta _)^ @ ap f (abgroup_Z_ab_mul 2%int 1%int @ int_mul_1_r _)^ @ _).
  refine (grp_pow_natural f 2%int 1%int @ _ @ twice).
  exact (ap (fun a => grp_pow a 2%int) (ap pi4_suspension mark @ pi4_suspension_beta z)).
Defined.
Section Bottom.
  Context `{Univalence} (k : nat).
  Local Notation A := (psphere@{Set} k.+2).
  Local Notation r := ((k+k.+2)%nat).
  Local Notation P := (pPi@{Set _} (S r)).

  Local Definition kernel_of_infinite {Y : pType} (f : psphere@{Set} (S r) ->* Y)
    (inf : forall n : Int,
      grp_pow ((fmap (Pi (S r)) f : GroupHomomorphism _ _) (sphere_generator r)) n = point _
        -> n = 0%int)
    (z : P (psphere (S r))) (p : fmap P f z = point _) : z = point _.
  Proof.
    pose (n := sphere_degree r z).
    assert (e : n = 0%int).
    { apply inf.
      exact ((grp_pow_natural (fmap (Pi (S r)) f) n (sphere_generator r))^
        @ ap (fmap P f) (sphere_degree_decomposition r z) @ p). }
    exact ((sphere_degree_decomposition r z)^ @ ap (grp_pow (sphere_generator r)) e).
  Defined.

  Local Definition infinite_model (chart : GroupIsomorphism abgroup_Z (Pi (S r) A))
    (p : critical_suspension k (chart 2%int) = point _) :=
    contains_double_infinite chart (whitehead_square_class k)
      (brunerie_suspension_kernel k _ p).

  Local Definition kernel_model (chart : GroupIsomorphism abgroup_Z (Pi (S r) A))
    (p : critical_suspension k (chart 2%int) = point _) : forall z : P (psphere (S r)),
      fmap P (brunerie_sphere_square k) z = point _ -> z = point _ :=
    kernel_of_infinite (brunerie_sphere_square k)
      (infinite_model chart p).

  (** Every class of the fibre comes from a sphere class through
      Brunerie's lift and the excision gap map. Its projection to
      the bottom sphere is the image of the sphere class under the
      Whitehead square. *)
  Local Definition fiber_kernel_model
    (ker : forall z : P (psphere (S r)),
      fmap P (brunerie_sphere_square k) z = point _ -> z = point _)
    (z : P (pfiber (j2_bottom A)))
    (p : fmap P (pfib (j2_bottom A)) z = point _) : z = point _.
  Proof.
    pose (i := pfib (j2_bottom A)).
    pose (gap := j2_gap A).
    pose (onto := @issurj_pi_connmap _ r _ _ gap (james_sphere_gap_connected k)).
    refine (Trunc_rec _ (@center _ (onto z))). intros [y q].
    refine (Trunc_rec _ (@center _ (whitehead_fiber_onto k y))). intros [t s].
    assert (e : t = point _).
    { apply ker.
      refine ((fmap2 P (brunerie_lift_boundary k) t)^ @ _).
      refine (fmap_comp P (brunerie_sphere_lift k) (james_boundary k) t @ _).
      refine (ap (fmap P (james_boundary k)) s @ fmap2 P (james_boundary_square k) y @ _).
      exact (fmap_comp P gap i y @ ap (fmap P i) q @ p). }
    refine (q^ @ ap (fmap P gap) _ @ point_eq (fmap P gap)).
    exact (s^ @ ap (fmap P (brunerie_sphere_lift k)) e @ point_eq (fmap P (brunerie_sphere_lift k))).
  Defined.
End Bottom.

(** The Whitehead square in π₃(S²) has infinite order, before
    determining the sign or the exact value of its coordinate. *)
Definition whitehead_infinite `{Univalence} :=
  infinite_model 0 _ (double_in_kernel _ _ hopf_pi3_one double_eta).

Definition whitehead_kernel_trivial `{Univalence} :=
  kernel_model 0 _ (double_in_kernel _ _ hopf_pi3_one double_eta).

Definition j2_bottom_onto `{Univalence} :
  IsSurjection (fmap (pPi 4) (j2_bottom (psphere@{Set} 2))) :=
  fourth_onto_of_third_kernel (j2_bottom (psphere 2))
    (fiber_kernel_model 0 whitehead_kernel_trivial).

(** The kernel in degree four of the inclusion S² → J₂(S²). *)
(** The left inclusion is a 0-connected section of the fold.
    Cancelling it from the identity gives 1-connectivity of the fold. *)
Definition jfold_connected `{Univalence} (A : pType) (c : IsConnected (Tr 1) A) :
  IsConnMap (Tr 1) (jfold A).
Proof.
  pose (wc := @isconnected_wedge _ 1 A A c c).
  pose (sc := @isconnmap_isconnected _ 0 _ _ (@isconnected_pred 0 A c) wc (@wedge_inl A A)).
  exact (OO_cancelR_conn_map (Tr 1) (Tr 0) (@wedge_inl A A) (jfold A)).
Defined.

Section Fourth.
  Context `{Univalence}.
  Local Notation A := (psphere@{Set} 2).
  Local Notation P := (pPi@{Set _} 4).

  (** Excision gains one degree over the critical James argument. *)
  Definition j2_four_gap_connected : IsConnMap (Tr 3) (j2_gap A).
  Proof.
    pose (wc := @conn_map_wedge_incl _ 0 0 A A (isconnected_sn 0) (isconnected_sn 0)).
    pose (fc := jfold_connected A (isconnected_sn 0)).
    exact (fiber_excision_at 3 (j2_square A)
       (@blakers_massey_po' _ 2 0 _ _ _ (wedge_incl A A) (jfold A) wc fc)
       (point A,point A) (point_eq (j2_above A))).
  Defined.

  (** First lift to the fibre of the bottom inclusion by exactness,
      then through the gap map by surjectivity on π₄. *)
  Definition j2_four_kernel_boundary (x : Pi 4 A)
    (v : fmap P (j2_bottom A) x = point _) :
    merely (hfiber (fmap P (james_boundary 0)) x).
  Proof.
    pose (b := j2_bottom A).
    pose (i := pfib b).
    pose (ie := @isexact_iterated_loops _ _ _ i b (isexact_pfib b) 4).
    pose (te := @isexact_ptr_purely _ (-1) _ _ _ _ _ ie).
    refine (Trunc_rec _ (@isexact_preimage (Tr (-1)) _ _ _ _ _ te x v)).
    intros [y p].
    pose (onto := @issurj_pi_connmap _ 3 _ _ (j2_gap A) j2_four_gap_connected).
    refine (Trunc_rec _ (@center _ (onto y))). intros [z q].
    refine (tr (z; _ @ ap (fmap P i) q @ p)).
    exact (fmap2 P (james_boundary_square 0) z @ fmap_comp P (j2_gap A) i z).
  Defined.
End Fourth.

(** The next degree of the James comparison for a simply connected space.
    Extend the multiplication and its compatibility with decoding together.
    The space of these extensions is a set, so pointed elimination suffices.
    This follows the encode/decode construction in JamesStage.JamesTwo. *)
Section NextDegree.
  Context `{Univalence} (A : pType) (ac : IsConnected (Tr 1) A).
  Local Notation J := (j2 A).
  Local Notation L := (loops (psusp A)).
  Local Notation u := (loop_susp_unit A).
  Local Notation T := (Tr 4 J).
  Local Notation sing := (@tr 4 J).
  Local Notation D := (Trunc_functor 4 (@james_map A)).

  Local Definition right_edge (z : J) :
    james_map z @ u (point A) = james_map z :=
    ap (fun p => james_map z @ p) (point_eq u) @ concat_p1 _.

  Local Definition decode_right (b : A) :
    ap james_map (word_right b) = right_edge (letter b).
  Proof.
    unfold word_right, james_map.
    refine (@Pushout_rec_beta_pglue _ _ _ (wedge_incl A A) (jfold A) L _ u _ (wedge_inl b) @ _).
    reflexivity.
  Defined.

  (** Keep the decoding path in the fibre. Extending just the word would
      lose its comparison with concatenation in this degree. *)
  Local Definition F (a : A) (z : J) :=
    { t : T & D t = tr (james_map z @ u a) }.
  Local Definition two_letters (a b : A) : F a (letter b) :=
    (sing (word b a); idpath).
  Local Definition Ext (a : A) := ExtensionAlong letter (F a) (two_letters a).

  Local Definition letter_conn : IsConnMap (Tr 2) (@letter A) :=
    @letter_connected A 2 (@conn_map_wedge_incl _ 0 0 A A ac ac).

  Local Instance ext_set a : IsHSet (Ext a).
  Proof.
    refine (@istrunc_extension_along_conn _ 0 2 _ _ letter letter_conn (F a) _ (two_letters a)).
  Defined.

  (** At the basepoint we append nothing. The pushout computation on
      the right edge makes this a section of the required fibre. *)
  Local Definition at_point : Ext (point A).
  Proof.
    refine ((fun z => (sing z; ap (@tr 4 L) (right_edge z)^)); _).
    intro b.
    refine (path_sigma' _ (ap sing (word_right b)^) _).
    refine (transport_paths_Fl (f:=D) _ _ @ _).
    refine (_ @ concat_Vp _).
    apply (ap (fun q => q^ @ _)).
    refine ((ap_compose sing D _)^ @ _).
    refine (ap_compose james_map (@tr 4 L) _ @ _).
    apply (ap (ap (@tr 4 L))).
    exact (ap_V _ _ @ ap inverse (decode_right b)).
  Defined.

  Local Definition extend (a : A) : Ext a :=
    @conn_point_elim _ 0 A ac Ext ext_set at_point a.

  Local Definition append (a : A) : T -> T :=
    Trunc_rec (fun z => ((extend a).1 z).1).

  Local Definition append_unit : append (point A) == idmap.
  Proof.
    refine (Trunc_ind (fun z => append (point A) z = z) _). intro z.
    exact (ap (fun e : Ext (point A) => (e.1 z).1)
      (@conn_point_elim_comp _ 0 A ac Ext ext_set at_point)).
  Defined.

  Local Definition append_equivalence (a : A) : T <~> T.
  Proof.
    refine (Build_Equiv _ _ (append a) _).
    refine (@conn_point_elim _ 0 A ac (fun b => IsEquiv (append b)) _ _ a).
    exact (isequiv_homotopic idmap (fun t => (append_unit t)^)).
  Defined.

  Local Notation north := (@North A).
  Local Definition codes : Susp A -> Type :=
    Susp_rec T T (fun a => path_universe_uncurried (append_equivalence a)).
  Local Definition paths (x : Susp A) := Tr 4 (north = x).

  Local Definition codes_merid (a : A) (z : T) :
    transport codes (merid a) z = append a z.
  Proof.
    refine (transport_compose idmap codes (merid a) z @ _).
    refine (transport2 idmap (Susp_rec_beta_merid a) z @ _).
    apply (ap10 (transport_idmap_path_universe_uncurried (append_equivalence a))).
  Defined.

  Local Definition on_south : T -> paths South :=
    Trunc_functor 4 (fun l : L => l @ merid (point A)) o D.

  Local Definition move_path {x y : Susp A} (p : x = y) (q : north = x) :
    transport paths p (tr q) = tr (q @ p).
  Proof. destruct p. exact (ap tr (concat_p1 q)^). Defined.

  Local Definition meridian (a : A) (t : T) :
    transport paths (merid a) (D t) = on_south (append a t).
  Proof.
    revert t. refine (Trunc_ind _ _). intro z.
    refine (move_path (merid a) (james_map z) @ _).
    refine (_ @ ap (Trunc_functor 4 (fun l : L => l @ merid (point A))) ((extend a).1 z).2^).
    apply (ap (@tr 4 (north = South))).
    change (james_map z @ merid a = (james_map z @ (merid a @ (merid (point A))^)) @ merid (point A)).
    rewrite concat_pp_p, concat_pV_p. reflexivity.
  Defined.

  Local Definition section_path {X} (P Q : X -> Type) {x y : X} (p : x = y)
    (f : P x -> Q x) (g : P y -> Q y)
    (h : forall z, transport Q p (f z) = g (transport P p z)) :
    transport (fun a => P a -> Q a) p f = g.
  Proof. destruct p. exact (path_forall _ _ h). Defined.

  Local Definition decode : forall x : Susp A, codes x -> paths x.
  Proof.
    refine (Susp_ind (fun x => codes x -> paths x) D on_south _).
    intro a. apply section_path. intro z.
    exact (meridian a z @ ap on_south (codes_merid a z)^).
  Defined.

  Local Definition start : codes north := sing (letter (point A)).
  Local Instance codes_truncated (x : Susp A) : IsTrunc 4 (codes x).
  Proof.
    revert x. refine (Susp_ind (fun z => IsTrunc 4 (codes z))
      (istrunc_truncation _ _) (istrunc_truncation _ _) _).
    intro a. apply path_ishprop.
  Defined.

  Local Definition encode (x : Susp A) : paths x -> codes x :=
    Trunc_rec (fun p => transport codes p start).

  Local Definition decode_encode (x : Susp A) (z : paths x) :
    decode x (encode x z) = z.
  Proof.
    revert z. refine (Trunc_ind _ _).
    intro p. destruct p. exact (ap (@tr 4 L) (point_eq u)).
  Defined.

  (** The point comparison reduces to the same cancellation as
      the pointing of the suspension unit. *)
  Definition james_section : pTr 4 L ->* pTr 4 (j2_pointed A) :=
    Build_pMap (encode north) idpath.

  Definition james_retraction :
    fmap (pTr 4) (j2_loop A) o* james_section ==* pmap_idmap.
  Proof.
    snapply Build_pHomotopy.
    - exact (decode_encode north).
    - cbn. rewrite !concat_1p, !concat_p1.
      reflexivity.
  Defined.

  Local Definition encode_back (t : T) :
    transport codes (merid (point A))^ t = t :=
    (ap (transport codes (merid (point A))^)
      (codes_merid (point A) t @ append_unit t))^ @ transport_Vp codes (merid (point A)) t.

  (** In the other direction it suffices to compute on single letters.
      Appending a to the empty word gives the left edge of the pushout. *)
  Local Definition encode_letter (a : A) :
    james_section (tr (u a)) = sing (letter a).
  Proof.
    refine (transport_pp codes (merid a) (merid (point A))^ start @ _).
    exact (encode_back _ @ codes_merid a start
      @ ap pr1 ((extend a).2 (point A)) @ ap sing (word_left a)).
  Defined.

  Local Definition target_connected : IsConnected (Tr 1) T.
  Proof.
    apply isconnected_trunc.
    refine (@OO_isconnected_from_conn_map (Tr 1) (Tr 0) _ _ _ _ letter ac _).
    intro z. exact (@isconnected_pred 0 _ (@isconnected_pred 1 _ (letter_conn z))).
  Defined.
End NextDegree.

(** Transport a section on n-truncations to the nth homotopy groups. *)
Section SectionOnPi.
  Context `{Univalence} (n : nat) {X Y : pType} (f : X ->* Y)
    (s : pTr n Y ->* pTr n X)
    (w : fmap (pTr n) f o* s ==* pmap_idmap).

  Local Notation P := (pPi n).
  Local Notation ex := (pequiv_pi_Tr n X).
  Local Notation ey := (pequiv_pi_Tr n Y).

  Definition section_on_pi (y : P Y) : P X := ex^-1* (fmap P s (ey y)).

  Definition section_on_pi_beta (y : P Y) : fmap P f (section_on_pi y) = y.
  Proof.
    apply (equiv_inj ey).
    set (x := section_on_pi y).
    pose (t := fmap (pTr n) f).
    refine ((fmap_comp P f ptr x)^ @ _).
    refine ((fmap2 P (ptr_natural n f) x)^ @ fmap_comp P ptr t x @ _).
    refine (ap (fmap P t) (eisretr ex (fmap P s (ey y))) @ _).
    exact ((fmap_comp P s t (ey y))^ @ fmap2 P w (ey y) @ fmap_id P _ (ey y)).
  Defined.
End SectionOnPi.

Definition james_four_onto `{Univalence} (A : pType) (ac : IsConnected (Tr 1) A) :
  IsSurjection (fmap (pPi 4) (j2_loop A)).
Proof.
  apply BuildIsSurjection. intro y.
  exact (tr (section_on_pi 4 (james_section A ac) y;
         section_on_pi_beta 4 (j2_loop A) (james_section A ac) (james_retraction A ac) y)).
Defined.

(** When the target is simply connected, a homotopy of pointed maps
    merely admits a pointing. Equality on homotopy groups is a proposition. *)
Local Definition pi_homotopy `{Univalence} (n : nat) {X Y : pType}
  (f g : X ->* Y) (c : IsConnected (Tr 1) Y) (h : f == g) (x : pPi n X) :
  fmap (pPi n) f x = fmap (pPi n) g x.
Proof.
  pose (paths := @isconnected_paths _ 0 Y c (f (point X)) (g (point X))).
  refine (Trunc_rec _ (@merely_path_is0connected _ _ paths
    (h (point X)) (point_eq f @ (point_eq g)^))).
  intro q. exact (fmap2 (pPi n) (Build_pHomotopy h q) x).
Defined.

Definition james_four_kernel `{Univalence} (A : pType) (ac : IsConnected (Tr 1) A)
  (x : Pi 4 A) (v : fmap (pPi 4) (loop_susp_unit A) x = point _) :
  fmap (pPi 4) (j2_bottom A) x = point _.
Proof.
  pose (b := j2_bottom A).
  pose (u := loop_susp_unit A).
  pose (s := james_section A ac o* @ptr 4 (loops (psusp A))).
  pose (p := @ptr 4 (j2_pointed A)).
  apply (equiv_inj (pequiv_pi_Tr 4 (j2_pointed A))).
  refine ((fmap_comp (pPi 4) b p x)^ @ _).
  refine ((pi_homotopy 4 (s o* u) (p o* b) (target_connected A ac)
    (encode_letter A ac) x)^ @ _).
  refine (fmap_comp (pPi 4) u s x @ ap (fmap (pPi 4) s) v @ _).
  exact (point_eq (fmap (pPi 4) s) @ (point_eq (fmap (pPi 4) p))^).
Defined.

Definition suspension_four_kernel `{Univalence} (x : Pi 4 (psphere 2))
  (v : suspend_four_two x = point _) :
  fmap (pPi 4) (j2_bottom (psphere 2)) x = point _.
Proof.
  apply (james_four_kernel (psphere 2) (isconnected_sn 0) x).
  pose (e := (pi_loops 4 (psphere 3))^-1*).
  apply (equiv_inj e).
  exact (v @ (point_eq e)^).
Defined.

(** Transfer surjectivity along the James factorization of the
    suspension unit. The loop reindexing is an equivalence. *)
Definition james_suspension_onto (n : nat) (X : pType)
  (bottom : IsSurjection (fmap (pPi n.+1) (j2_bottom X)))
  (compare : IsSurjection (fmap (pPi n.+1) (j2_loop X))) :
  IsSurjection (suspension_hom n X).
Proof.
  pose (e := (pi_loops n.+1 (psusp X))^-1*).
  refine (@conn_map_compose (Tr (-1)) _ _ _ (fmap (pPi n.+1) (loop_susp_unit X)) e _
            (@conn_map_isequiv (Tr (-1)) _ _ e _)).
  refine (conn_map_homotopic (Tr (-1)) _ _ _
    (@conn_map_compose (Tr (-1)) _ _ _ _ _ bottom compare)).
  intro x.
  exact ((fmap_comp (pPi n.+1) (j2_bottom X) (j2_loop X) x)^
    @ fmap2 (pPi n.+1) (j2_loop_bottom X) x).
Defined.

Definition suspend_four_two_onto
  (bottom : IsSurjection (fmap (pPi 4) (j2_bottom (psphere 2))))
  (compare : IsSurjection (fmap (pPi 4) (j2_loop (psphere 2)))) :
  IsSurjection suspend_four_two := james_suspension_onto 3 (psphere 2) bottom compare.
