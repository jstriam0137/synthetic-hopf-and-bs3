From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HSpace HSpaceS1 Hopf Join Suspension.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Universes Require Import TruncType.
From HoTT.WildCat Require Import Core Equiv Universe.
Require Import ProjectivePlane.

(** Orienting the 2-connected cover of the real projective plane. *)

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** The simultaneous flip rotates the four edges of the join of two
    two-point sets by two steps. *)
Local Definition square_half_turn :
  functor_join negb negb == idmap.
Proof.
  snapply Join_ind_FlFr.
  - intros [|].
    + exact (jglue false false @ (jglue true false)^).
    + exact (jglue true true @ (jglue false true)^).
  - intros [|].
    + exact ((jglue true false)^ @ jglue true true).
    + exact ((jglue false true)^ @ jglue false false).
  - intros [|] [|]; rewrite functor_join_beta_jglue, ap_idmap; cbn; hott_simpl.
Defined.

Local Definition join_both_transport {A B : Type} (p : A = B) (z : Join A A) :
  transport (fun T => Join T T) p z = functor_join (equiv_path A B p) (equiv_path A B p) z.
Proof. destruct p. symmetry. apply functor_join_idmap. Defined.

Local Definition square_action `{Univalence} (p : Bool = Bool) :
  ap (fun T => Join T T) p = 1.
Proof.
  apply (@equiv_inj _ _ (equiv_path _ _) _).
  apply path_equiv, path_forall. intro z.
  refine ((transport_compose idmap (fun T => Join T T) p z)^ @ join_both_transport p z @ _).
  destruct (aut_bool_idmap_or_negb (equiv_path Bool Bool p)) as [q|q]; rewrite q.
  - apply functor_join_idmap.
  - apply square_half_turn.
Defined.

(** Reassociating the four joins brings the two reflecting coordinates
    together. Their action on the middle circle is the half-turn above. *)
Local Definition double_suspension_join (A : Type) :
  Join (Susp A) (Susp A) <~> Susp (Susp (Join A A)).
Proof.
  refine (_ oE equiv_functor_join (equiv_join_susp A)^-1 (equiv_join_susp A)^-1).
  refine (_ oE (join_assoc _ _ _)^-1).
  refine (_ oE equiv_functor_join equiv_idmap (equiv_trijoin_twist _ _ _)).
  exact (emap (A:=Type) (B:=Type) Susp (equiv_join_susp _) oE equiv_join_susp _).
Defined.

Local Definition trivial_loop_via_equiv `{Univalence} {X} {F G : X -> Type}
  (e : forall x, F x <~> G x) {x : X} (p : x = x) (q : ap G p = 1) :
  ap F p = 1.
Proof.
  pose (h := fun x => path_universe_uncurried (e x)).
  apply (cancelR _ _ (h x)). rewrite concat_1p.
  refine (concat_Ap h p @ _). rewrite q. apply concat_p1.
Defined.

Local Definition circle_join_action `{Univalence} (p : Bool = Bool) :
  ap (fun T => Join (Susp T) (Susp T)) p = 1.
Proof.
  napply (trivial_loop_via_equiv double_suspension_join).
  rewrite (ap_compose (fun T => Join T T) (fun T => Susp (Susp T)) p).
  rewrite square_action. reflexivity.
Defined.

Local Definition suspension_unit2 `{Funext} (C : pType) : C ->* loops (pTr 2 (psusp C))
  := loop_susp_adjoint C _ ptr.

Local Definition circle_unit2 `{Univalence} (C : pType) (c : merely (C = psphere 1)) :
  IsEquiv (suspension_unit2 C).
Proof.
  strip_truncations. symmetry in c. destruct c.
  refine (isequiv_homotopic (ptr_loops 1 _ oE licata_finster (m:=-2) (psphere 1)) _).
  intro x. exact (ptr_loops_commutes 1 _ (loop_susp_unit (psphere 1) x)).
Defined.

(** The adjunct of truncation identifies a circle C with the loops of
    Tr_2(Susp C). Thus the fiber of truncation identifies naturally with
    the fiber of the suspension-loop counit, which is a join. All the
    choices of circle coordinates are used only to prove IsEquiv. *)
Local Definition circle_cover_join `{Univalence} (C : pType) (c : merely (C = psphere 1)) :
  pfiber (@ptr 2 (psusp C)) <~> Join C C.
Proof.
  pose (e := Build_pEquiv (suspension_unit2 C) (circle_unit2 C c)).
  refine (equiv_functor_join (pointed_equiv_equiv e)^-1 (pointed_equiv_equiv e)^-1 oE _).
  refine (pointed_equiv_equiv (pequiv_pfiber_loops_susp_counit_join (pTr 2 (psusp C))) oE _).
  refine (pointed_equiv_equiv (pequiv_pfiber (emap psusp e) pequiv_pmap_idmap _)).
  refine (pmap_postcompose_idmap _ @* _).
  apply phomotopy_path. exact (eissect (loop_susp_adjoint C _) ptr)^.
Defined.

Local Definition circle_at (X : two_point_sets) : pType := [Susp X.1, North].
Local Definition is_circle_at `{Univalence} (X : two_point_sets) :
  merely (circle_at X = psphere 1).
Proof.
  destruct X as [X h]. change (merely ([Susp X, North] = psphere 1 :> pType)). strip_truncations. symmetry in h. destruct h.
  apply tr, path_ptype.
  exact (emap psusp pequiv_S0_Bool^-1*).
Defined.

Local Definition cover_at (Y : Type) (y : Y) := hfiber (@tr 2 Y) (tr y).
Local Definition frames (T : Type) := Tr 0 (T <~> Sphere 3).
Local Definition orientations (Y : Type) := forall y : Y, frames (cover_at Y y).

Local Definition orientation_eval `{Univalence} (Y : pType) (c : IsConnected (Tr 1) Y) :
  orientations Y <~> frames (cover_at Y (point Y)).
Proof.
  snapply equiv_adjointify.
  - exact (fun s => s (point Y)).
  - exact (@conn_point_elim _ 0 Y c (fun y => frames (cover_at Y y)) _).
  - exact (@conn_point_elim_comp _ 0 Y c (fun y => frames (cover_at Y y)) _).
  - intro s. apply path_forall.
    refine (@conn_point_elim _ 0 Y c _ _ _).
    exact (conn_point_elim_comp 0 _ (s (point Y))).
Defined.

Local Definition reflected_sphere_orientations `{Univalence} (X : two_point_sets) :
  orientations (psusp (circle_at X)) <~> frames (Join (circle_at X) (circle_at X)).
Proof.
  refine (equiv_transport frames (path_universe_uncurried
            (circle_cover_join (circle_at X) (is_circle_at X))) oE _).
  snapply orientation_eval.
  pose proof (is_circle_at X) as q. strip_truncations. rewrite q.
  exact (isconnected_sn 0).
Defined.

Local Definition ap_binary_family {T A B C} (g : A -> B -> C) (a : T -> A) (b : T -> B)
  {x y : T} (p : x = y) :
  ap (fun t => g (a t) (b t)) p = ap011 g (ap a p) (ap b p).
Proof. destruct p. reflexivity. Defined.

Local Definition fixed_pair (X : Type) : Join X (Join Bool Bool) <~> Susp (Susp X).
Proof.
  refine (_ oE (join_assoc _ _ _)^-1 oE equiv_join_sym _ _).
  exact (emap Susp (equiv_join_susp _) oE equiv_join_susp _).
Defined.

(** Replace the last two coordinates in the triple join by a fixed
    circle along a loop: their simultaneous interchange is null in the
    universe. The remaining reflected coordinate occurs twice in the
    total of the Hopf fibration, so the orientation action also vanishes. *)
Local Definition sphere_orientation_action `{Univalence}
  (p : two_point_origin = two_point_origin) :
  ap (fun X => orientations (plane_family X)) p = 1.
Proof.
  pose (U := fun X : two_point_sets => trunctype_type X.1).
  pose (r := ap U p).
  apply (trivial_loop_via_equiv (fun X => equiv_transport orientations
    (path_universe_uncurried (equiv_join_powers (U X) 2)))).
  change (ap (fun X => orientations (Join (U X) (Join (U X) (U X)))) p = 1).
  assert (s : ap (fun X => Join (U X) (Join (U X) (U X))) p
              = ap (fun X => Join (U X) (Join Bool Bool)) p).
  { rewrite (ap_binary_family Join U (fun X => Join (U X) (U X)) p).
    rewrite (ap_binary_family Join U (fun _ => Join Bool Bool) p), ap_const.
    rewrite (ap_compose U (fun T => Join T T) p).
    change (ap011 Join r (ap (fun T => Join T T) r) = ap011 Join r 1).
    rewrite square_action. reflexivity. }
  refine (ap_compose (fun X => Join (U X) (Join (U X) (U X))) orientations p @ _).
  rewrite s.
  refine ((ap_compose (fun X => Join (U X) (Join Bool Bool)) orientations p)^ @ _).
  apply (trivial_loop_via_equiv (fun X => equiv_transport orientations
    (path_universe_uncurried (fixed_pair (U X))))).
  apply (trivial_loop_via_equiv reflected_sphere_orientations).
  refine (@ap_compose _ Type@{Set} Type (fun X => Join@{Set Set Set} (circle_at X) (circle_at X)) (fun T => frames@{Set Set Set} T) _ _ p @ _).
  refine (ap _ (ap_compose U (fun T => Join@{Set Set Set} (Susp T) (Susp T)) p) @ _).
  exact (ap _ (circle_join_action r)).
Defined.

(** A path-invariant value in a set family on a connected component
    extends over the component by unique choice. *)
Local Definition invariant_section `{Univalence} {B : Type} {b : B}
  (paths : forall x, merely (b = x)) (P : B -> Type) (sets : forall x, IsHSet (P x))
  (v : P b) (inv : forall p : b = b, transport P p v = v) (x : B) : P x.
Proof.
  pose (D := fun y : P x => merely {q : b = x & transport P q v = y}).
  assert (hd : IsHProp (sig D)).
  { snapply hprop_allpath. intros [y hy] [z hz]. apply path_sigma_hprop.
    unfold D in hy, hz. strip_truncations.
    destruct hy as [p h], hz as [q k].
    refine (h^ @ _ @ k).
    refine (_ @ ap (transport P q) (inv (p @ q^))).
    rewrite <- transport_pp. apply (ap (fun r => transport P r v)).
    symmetry. apply concat_pV_p. }
  assert (d : sig D).
  { refine (@Trunc_rec (-1) _ (sig D) hd _ (paths x)). intro w. exists (transport P w v).
    apply tr. exists w. reflexivity. }
  exact d.1.
Defined.

Local Definition plane_orientations `{Univalence} : forall X, orientations (plane_family X).
Proof.
  snapply (@invariant_section _ two_point_sets two_point_origin).
  - intros [Z h]. strip_truncations.
    apply tr, path_sigma_hprop. exact h^.
  - intro X. unfold orientations, frames. exact _.
  - apply (equiv_transport orientations (path_universe_uncurried (equiv_bool_pow_sphere 3))^).
    apply ((orientation_eval (psphere 2) (isconnected_sn 0))^-1).
    apply tr.
    exact (equiv_join_sphere 2 2 oE circle_cover_join (psphere 1) (tr idpath)).
  - intro p.
    refine (transport_compose idmap _ p _ @ _).
    rewrite sphere_orientation_action. reflexivity.
Defined.

(** The inclusion of a sphere fiber induces an equivalence on
    2-connected covers, since the two-point classifier is a 1-type. *)
Local Definition inclusion_cover `{Univalence} (X : two_point_sets) (v : plane_family X) :
  cover_at (plane_family X) v <~> cover_at real_projective_plane (X; v).
Proof.
  set (E := pfiber (@ptr 2 [plane_family X, v])).
  set (g := @exist _ plane_family X o (@pr1 _ (fun x => @tr 2 (plane_family X) x = tr v))).
  napply (pointed_equiv_equiv (@ProjectivePlane.connected_cover_comparison _ E real_projective_plane g _ _)).
  - exact (conn_map_to_O (O:=Tr 2) (plane_family X) (tr v)).
  - napply (istruncmap_compose 1 _ _).
    + intros [Y y].
      napply (istrunc_equiv_istrunc _ (ProjectivePlane.fiber_inclusion_fiber plane_family X Y y)^-1).
      assert (IsTrunc 1 two_point_sets) by (unfold two_point_sets; exact _).
      exact _.
    + intro x.
      napply (istrunc_equiv_istrunc _ (hfiber_fibration x _)).
      exact _.
Defined.

Definition projective_cover_orientation `{Univalence}
  (b : Tr 2 real_projective_plane) : Tr 0 (hfiber (@tr 2 real_projective_plane) b <~> Sphere 3).
Proof.
  change (frames (hfiber (@tr 2 real_projective_plane) b)).
  revert b. snapply Trunc_ind.
  - intros. unfold frames. exact _.
  - intros [X v].
    exact (equiv_transport frames (path_universe_uncurried (inclusion_cover X v))
             (plane_orientations X v)).
Defined.

Local Definition transport_frame `{Funext} {B : Type} (P : B -> Type)
  {a b : B} (p : a = b) (e : P a <~> Sphere 3) :
  transport (fun x => frames (P x)) p (tr e)
    = tr (e oE (equiv_transport P p)^-1).
Proof. destruct p. cbn. apply ap, path_equiv, path_forall. reflexivity. Defined.

Local Definition monodromy_from_orientation `{Univalence} {B : Type}
  (P : B -> Type) (orientation : forall b, frames (P b)) (b : B) (p : b = b) :
  merely (transport P p == idmap).
Proof.
  pose proof (apD orientation p) as h.
  generalize dependent h. generalize (orientation b).
  refine (Trunc_ind (fun s => transport (fun x => frames (P x)) p s = s ->
    merely (transport P p == idmap)) _).
  intros e h.
  pose (q := (equiv_path_Tr (n:=-1) (e oE (equiv_transport P p)^-1) e)^-1
               ((transport_frame P p e)^ @ h)).
  refine (Trunc_functor (-1) _ q).
  intros k x.
  apply (equiv_inj e).
  exact ((ap10_equiv k (transport P p x))^ @
          ap e (eissect (equiv_transport P p) x)).
Defined.

(** Each loop of Tr_2(RP^2) acts on the fiber of RP^2 -> Tr_2(RP^2)
    by an equivalence in the component of the identity. *)
Definition projective_cover_monodromy `{Univalence}
  (b : Tr 2 real_projective_plane) (p : b = b) :
  merely (transport (hfiber (@tr 2 real_projective_plane)) p == idmap) :=
  monodromy_from_orientation _ projective_cover_orientation b p.
