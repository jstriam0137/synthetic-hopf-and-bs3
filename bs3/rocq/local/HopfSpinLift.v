From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Spaces Require Import Circle Spheres BAut.Bool.
From HoTT.Homotopy Require Import WhiteheadsPrinciple.
From HoTT.Homotopy Require Import Cover Suspension HSpace Hopf Join.
From HoTT.Modalities Require Import Descent.
From HoTT.WildCat Require Import Core Equiv.
From HoTT.Universes Require Import TruncType BAut.
Require Import ProjectivePlane PlaneMonodromy PlaneCofiber OrientedClassifier.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

Definition spin_coeff := pTr 2 (psphere 2).
Local Definition spin_loops := loops (pTr 3 (psphere 3)).
Definition spin_coeff_loops `{Univalence} : spin_coeff <~>* spin_loops :=
  ptr_loops 2 (psphere 3) o*E pequiv_ptr_loop_psusp (psphere 2) 0.

(** A component of the space of degree-two cohomology classes. A section
    d of these sets of components specifies the integral orientation. *)
Definition spin_classes (A : Type) (d : Tr 0 (A -> spin_coeff)) :=
  comp (A -> spin_coeff) d.
Definition spin_norm `{Univalence} {A : Type} (a : A -> A)
  (f : A -> spin_coeff) (x : A) : spin_loops :=
  spin_coeff_loops (f x) @ spin_coeff_loops (f (a x)).

Definition spin_lifts `{Univalence} (A : Type) (a : A -> A) (d : Tr 0 (A -> spin_coeff)) :=
  {f : spin_classes A d & spin_norm a f.1 = fun _ => point spin_loops}.

Section SpinFamily.
  Context `{Univalence} {B : Type} (A : B -> Type)
    (a : forall b, A b -> A b) (d : forall b, Tr 0 (A b -> spin_coeff)).
  Definition spin_base := {b : B & spin_lifts (A b) (a b) (d b)}.
  Definition spin_hopf_family (s : spin_base) :=
    hfiber s.2.1.1 (point spin_coeff).
  Definition spin_hopf_total := sig spin_hopf_family.
End SpinFamily.

Definition spin_fiber_at_truncation `{Univalence} :
  hfiber (@tr 2 (Sphere 2)) (point spin_coeff) <~> Sphere 3 :=
  equiv_join_sphere 2 2 oE PlaneMonodromy.circle_cover_join (psphere 1) (tr idpath).

(** Evaluation on any one component of maps from S² to a simply
    connected 2-type is an equivalence. The pointed mapping spaces are
    sets because they are equivalent to double loop spaces. *)
Definition spin_component_eval `{Univalence} (T : Type) (t2 : IsTrunc 2 T)
  (tc : IsConnected (Tr 1) T) (d : Tr 0 (Sphere 2 -> T)) :
  comp (Sphere 2 -> T) d <~> T.
Proof.
  refine (Build_Equiv _ _ (fun f => f.1 North) _).
  napply (OO_isequiv_mapino_isconnected (Tr 1) (Tr 0)).
  - apply O_lex_leq_Tr.
  - exact (conn_map_to_O (O:=Tr 0) (Sphere 2 -> T) d).
  - exact tc.
  - napply (istruncmap_compose 0 pr1 (fun f : Sphere 2 -> T => f North)).
    + intro y.
      pose (e := pmap_from_psphere_iterated_loops 2 [T,y] oE issig_pmap (psphere 2) [T,y]).
      napply (istrunc_equiv_istrunc _ e^-1). exact _.
    + intro f. napply (istrunc_equiv_istrunc _ (hfiber_fibration f _)). exact _.
Defined.

Definition spin_coeff_connected `{Univalence} : IsConnected (Tr 1) spin_coeff.
Proof.
  assert (c : IsConnMap (Tr 1) (@tr 2 (Sphere 2))) by
    (intro k; exact (@isconnected_pred 1 _ (conn_map_to_O (O:=Tr 2) (Sphere 2) k))).
  exact (@contr_equiv _ _ (Trunc_functor 1 (@tr 2 (Sphere 2)))
    (O_inverts_conn_map (Tr 1) (@tr 2 (Sphere 2))) (isconnected_sn 0)).
Defined.

Definition spin_loops_connected `{Univalence} : IsConnected (Tr 1) spin_loops :=
  isconnected_equiv' (Tr 1) spin_coeff spin_coeff_loops spin_coeff_connected.

Definition spin_doubling `{Univalence} (x : spin_coeff) : spin_loops :=
  spin_coeff_loops x @ spin_coeff_loops x.

Definition spin_double_kernel `{Univalence} := hfiber spin_doubling (point spin_loops).

Section Kernel.
  Context `{Univalence} (a : Sphere 2 -> Sphere 2) (aN : a North = North)
    (d : Tr 0 (Sphere 2 -> spin_coeff))
    (d0 : Trunc_functor 0 (spin_norm a) d = tr (fun _ => point spin_loops)).

  Local Definition norm_on_component (f : spin_classes (Sphere 2) d) :
    comp (Sphere 2 -> spin_loops) (tr (fun _ => point spin_loops)) :=
    (spin_norm a f.1; ap (Trunc_functor 0 (spin_norm a)) f.2 @ d0).

  Definition spin_lifts_kernel : spin_lifts (Sphere 2) a d <~> spin_double_kernel.
  Proof.
    pose (u := @exist _ (fun z : Sphere 2 -> spin_loops => @tr 0 _ z = tr (fun _ => point spin_loops))
      (fun _ => point spin_loops) 1).
    refine (_ oE equiv_functor_sigma_id (fun f => equiv_path_sigma_hprop (norm_on_component f) u)).
    pose (e := spin_component_eval spin_coeff _ spin_coeff_connected d).
    pose (v := spin_component_eval spin_loops _ spin_loops_connected (tr (fun _ => point spin_loops))).
    refine (@equiv_functor_hfiber _ _ _ _ norm_on_component spin_doubling e v _ u).
    intro f. exact (ap (fun y => spin_coeff_loops (f.1 North) @ spin_coeff_loops (f.1 y)) aN).
  Defined.
End Kernel.

Local Definition spin_square : spin_loops ->* spin_loops :=
  Build_pMap (fun x : spin_loops => x @ x) 1.
Local Definition spin_kernel_model := pfiber spin_square.

Local Definition spin_kernel_coordinate `{Univalence} :
    spin_double_kernel <~> spin_kernel_model :=
  @equiv_functor_hfiber _ _ _ _ spin_doubling spin_square
    (pointed_equiv_equiv spin_coeff_loops) equiv_idmap (fun _ => 1) (point spin_loops).

Local Definition circle_double_fiber `{Univalence} :
  hfiber PlaneCofiber.double base <~> Bool.
Proof.
  pose (l := PlaneCofiber.read_equiv oE PlaneCofiber.collapse_line).
  pose (s := PlaneCofiber.to_square).
  pose (y := PlaneCofiber.cover (s base)).
  assert (c : hfiber PlaneCofiber.double base <~> hfiber PlaneCofiber.cover y).
  { refine (@equiv_functor_hfiber2 _ _ _ _ PlaneCofiber.double PlaneCofiber.cover s
        l^-1%equiv _ _ y _).
    - intro x. apply (equiv_inj l).
      exact (eisretr l _ @ (PlaneCofiber.winds_twice x)^).
    - apply (equiv_inj l). exact (eisretr l _ @ (PlaneCofiber.winds_twice base)^). }
  refine (_ oE ProjectivePlane.fiber_inclusion_fiber _ two_point_origin two_point_origin (s base) oE c).
  refine ((equiv_bool_aut_bool)^-1 oE (equiv_path_trunctype _ _)^-1 oE
    (equiv_path_sigma_hprop two_point_origin two_point_origin)^-1).
Defined.

Local Definition circle_double_to_square `{Funext} {V : Type} (v : V)
  (f : Circle -> (v = v)) (h : f base = 1) :
  f o PlaneCofiber.double == (fun r => r @ r) o f.
Proof.
  revert h. revert f. equiv_intro (equiv_Circle_rec (v=v)) z.
  destruct z as [u p]. intro h. change (u = 1) in h. symmetry in h. destruct h.
  snapply Circle_ind. 1: reflexivity.
  transport_paths FlFr. apply equiv_p1_1q.
  rewrite (ap_compose PlaneCofiber.double (Circle_rec (v=v) 1 p)),
          (ap_compose (Circle_rec (v=v) 1 p) (fun r : v=v => r@r)).
  unfold PlaneCofiber.double. rewrite Circle_rec_beta_loop, ap_pp.
  change (ap (Circle_rec (v=v) 1 p) loop @ ap (Circle_rec (v=v) 1 p) loop =
    ap (fun r : v=v => r@r) (ap (Circle_rec (v=v) 1 p) loop)).
  rewrite Circle_rec_beta_loop. symmetry. apply OrientedClassifier.ap_loop_square.
Defined.

Local Definition spin_circle_coordinate `{Univalence} : pCircle <~>* loops spin_loops.
Proof.
  refine (emap loops spin_coeff_loops o*E _ o*E pequiv_S1_Circle^-1*).
  exact (Build_pEquiv (PlaneMonodromy.suspension_unit2 (psphere 1))
       (PlaneMonodromy.circle_unit2 (psphere 1) (tr 1))).
Defined.

Definition spin_kernel_loops `{Univalence} : loops spin_kernel_model <~> Bool.
Proof.
  pose (e := spin_circle_coordinate).
  refine (circle_double_fiber oE _ oE (pointed_equiv_equiv (pfiber_fmap_loops spin_square))^-1).
  symmetry.
  refine (@equiv_functor_hfiber2 _ _ _ _ PlaneCofiber.double (fmap loops spin_square)
    (pointed_equiv_equiv e) (pointed_equiv_equiv e) _ base (point (loops spin_loops)) (point_eq e)).
  intro x. refine (circle_double_to_square _ e (point_eq e) x @ _).
  symmetry. refine (concat_1p _ @ concat_p1 _ @ _).
  apply OrientedClassifier.ap_loop_square.
Defined.

Local Definition spin_kernel_connected `{Univalence} : IsConnected (Tr 0) spin_kernel_model.
Proof.
  exact (@isconnmap_isconnected _ 0 _ _ (@isconnected_pred 0 _ spin_loops_connected)
    spin_loops_connected spin_square (point spin_loops)).
Defined.

Local Definition two_point_aut_eval `{Univalence} (V : Type) (p : @paths Type Bool V) (v : V) :
  IsEquiv (fun e : V <~> V => e v).
Proof.
  destruct p. refine (isequiv_homotopic (equiv_equiv_inhab_baut_bool_bool v (point (BAut Bool)))^-1 _).
  exact (equiv_equiv_inhab_baut_bool_bool_bool_inv v).
Defined.

(** The represented path family classifies a connected pointed type
    with exactly two loops as the classifying space of the two-element set. *)
Local Definition delooping_of_two_loops `{Univalence} (X : pType) (c : IsConnected (Tr 0) X)
  (e : loops X <~> Bool) : X <~> BAut Bool.
Proof.
  assert (s : forall x : X, merely ((point X = x) = Bool :> Type)).
  { intro x. refine (Trunc_functor (-1) _ (merely_path_is0connected X (point X) x)).
    intro p. exact (path_universe_uncurried (e oE (equiv_concat_r p (point X))^-1)). }
  pose (C := fun x : X => ((point X = x); s x) : BAut Bool).
  pose (f := Build_pMap (A:=X) (B:=[BAut Bool,C (point X)]) C 1).
  refine (Build_Equiv _ _ f _).
  apply (@isequiv_is0connected_isequiv_loops _ X [BAut Bool,C (point X)] c _ f).
  pose (r := fun p : C (point X) = C (point X) => transport (BAut_pr1 Bool) p (idpath (point X))).
  assert (er : IsEquiv r).
  { apply (@cancelR_isequiv _ _ _ (path_baut (C (point X)) (C (point X))) r _).
    refine (@isequiv_homotopic _ _ (fun g : loops X <~> loops X => g 1) _
      (two_point_aut_eval _ (path_universe_uncurried e)^ 1) _).
    intro g. symmetry. exact (@transport_path_baut _ Bool (C (point X)) (C (point X)) g 1). }
  assert (ac : IsEquiv (@ap _ _ C (point X) (point X))).
  { refine (@cancelL_isequiv _ _ _ r _ er _).
    apply (isequiv_homotopic idmap). intro p. symmetry.
    exact ((transport_compose (BAut_pr1 Bool) C p 1)^ @ transport_paths_r p 1 @ concat_1p p). }
  refine (@isequiv_homotopic _ _ (ap C) _ ac _).
  intro p. symmetry. exact (concat_1p _ @ concat_p1 _).
Defined.

Definition spin_kernel_baut_bool `{Univalence} : spin_double_kernel <~> BAut Bool :=
  delooping_of_two_loops spin_kernel_model spin_kernel_connected spin_kernel_loops oE
    spin_kernel_coordinate.

Definition spin_kernel_of_trivial_action `{Univalence} (a : Sphere 2 -> Sphere 2)
  (aN : a North = North) (d : Tr 0 (Sphere 2 -> spin_coeff))
  (d0 : Trunc_functor 0 (spin_norm a) d = tr (fun _ => point spin_loops)) :
  spin_lifts (Sphere 2) a d <~> BAut Bool :=
  spin_kernel_baut_bool oE spin_lifts_kernel a aN d d0.

Local Definition concat_reverse_edge {V : Type} {v : V} {u w : v=v}
  (U : 1=u) (W : 1=w) (r : u=w) :
  ap011 (@concat V v v v) r r^ @ (W^ @@ U^) = U^ @@ W^.
Proof.
  destruct U, W. cbn.
  rewrite concat_p1, ap011_is_ap.
  refine (_ @ concat_pV r). apply concat2.
  - exact (ap_homotopic_id (@concat_p1 V v v) r @ concat_p1 _ @ concat_1p _).
  - exact (ap_homotopic_id (@concat_1p V v v) r^ @ concat_p1 _ @ concat_1p _).
Defined.

Local Definition reflected_norm_null {A V : Type} (v : V)
  (f : Susp A -> (v=v)) (u : f North=1) (w : f South=1) :
  (fun x => f x @ f (susp_neg A x)) == (fun _ => 1).
Proof.
  refine (Susp_ind_FlFr _ _ ((u^)^ @@ (w^)^) ((w^)^ @@ (u^)^) _).
  intro z. rewrite ap_const, concat_p1.
  rewrite (PlaneMonodromy.ap_binary_family (@concat V v v v) f (f o susp_neg A) (merid z)).
  rewrite (ap_compose (susp_neg A) f). unfold susp_neg.
  rewrite Susp_rec_beta_merid, ap_V. apply concat_reverse_edge.
Defined.

Definition spin_reflection_lift `{Univalence} :
  spin_lifts (Sphere 2) (susp_neg (Sphere 1)) (tr (@tr 2 (Sphere 2))).
Proof.
  exists (@exist _ (fun f : Sphere 2 -> spin_coeff => @tr 0 _ f = tr (@tr 2 (Sphere 2)))
    (@tr 2 (Sphere 2)) 1).
  apply path_forall. refine (reflected_norm_null _ (spin_coeff_loops o tr) (point_eq spin_coeff_loops) _).
  exact (ap (spin_coeff_loops o tr) (merid (point (psphere 1)))^ @ point_eq spin_coeff_loops).
Defined.

Definition spin_reflection_kernel `{Univalence} :
  spin_lifts (Sphere 2) (susp_neg (Sphere 1)) (tr (@tr 2 (Sphere 2))) <~> BAut Bool :=
  spin_kernel_of_trivial_action (susp_neg (Sphere 1)) (merid (point (psphere 1)))^
    (tr (@tr 2 (Sphere 2))) (ap tr spin_reflection_lift.2).

Definition spin_reflection_sphere `{Univalence} :
  hfiber spin_reflection_lift.1.1 (point spin_coeff) <~> Sphere 3 :=
  spin_fiber_at_truncation.

(** An oriented chart identifies the component d with the canonical
    integral class. Its mere existence suffices to recognize each fiber
    of the lifted Hopf family. *)
Definition spin_hopf_sphere_fibers `{Univalence} {B : Type} (A : B -> Type)
  (a : forall b, A b -> A b) (d : forall b, Tr 0 (A b -> spin_coeff))
  (charts : forall b, merely {e : A b <~> Sphere 2 & d b = tr (tr o e)})
  (s : spin_base A a d) : merely (spin_hopf_family A a d s <~> Sphere 3).
Proof.
  destruct s as [b [[f h] n]]. pose proof (charts b) as c. strip_truncations.
  destruct c as [e q].
  pose proof ((equiv_path_Tr (n:=-1) f (tr o e))^-1 (h @ q)) as w.
  strip_truncations. apply tr.
  refine (spin_fiber_at_truncation oE _).
  exact (@equiv_functor_hfiber _ _ _ _ f (@tr 2 (Sphere 2)) e equiv_idmap
    (ap10 w) (point spin_coeff)).
Defined.

(** An antipode in suspension coordinates swaps the poles and rotates
    the square equator by half a turn. The latter rotation is homotopic
    to the identity, as witnessed by its four edge paths. *)
Local Definition square_equator `{Univalence} :
  Sphere 1 <~> Join Bool Bool := PlaneCofiber.to_square oE equiv_S1_Circle.

Local Definition spin_half_turn `{Univalence} (x : Sphere 1) : Sphere 1 :=
  square_equator^-1 (functor_join negb negb (square_equator x)).

Definition spin_antipode `{Univalence} : Sphere 2 -> Sphere 2 :=
  susp_neg (Sphere 1) o functor_susp spin_half_turn.

Definition spin_antipode_reflection `{Univalence} :
  spin_antipode == susp_neg (Sphere 1).
Proof.
  assert (h : spin_half_turn == idmap).
  { intro x. exact (ap square_equator^-1 (PlaneMonodromy.square_half_turn (square_equator x))
                  @ eissect square_equator x). }
  intro x. exact (ap (susp_neg (Sphere 1)) (functor2_susp h x @ functor_susp_idmap x)).
Defined.

Definition spin_antipodal_lift `{Univalence} :
  spin_lifts (Sphere 2) spin_antipode (tr (@tr 2 (Sphere 2))).
Proof.
  exists spin_reflection_lift.1. apply path_forall. intro x.
  refine (_ @ ap10 spin_reflection_lift.2 x).
  exact (ap (fun v => spin_coeff_loops (tr x) @ spin_coeff_loops (tr v))
    (spin_antipode_reflection x)).
Defined.

Definition spin_antipodal_kernel `{Univalence} :
  spin_lifts (Sphere 2) spin_antipode (tr (@tr 2 (Sphere 2))) <~> BAut Bool :=
  spin_kernel_of_trivial_action spin_antipode (merid (point (psphere 1)))^
    (tr (@tr 2 (Sphere 2))) (ap tr spin_antipodal_lift.2).

Definition spin_antipodal_hopf_sphere `{Univalence} :
  [hfiber spin_antipodal_lift.1.1 (point spin_coeff), (North;1)] <~>* psphere 3.
Proof.
  refine (ProjectivePlane.complex_total_sphere o*E _^-1*).
  snapply (@ProjectivePlane.connected_cover_comparison _ (psigma ProjectivePlane.complex_hopf)
    (Sphere 2) (@pr1 _ ProjectivePlane.complex_hopf)).
  - exact (isconnected_equiv' 2 (Sphere 3) ProjectivePlane.complex_total_sphere^-1 (isconnected_sn 1)).
  - intro b. napply (istrunc_equiv_istrunc _ (hfiber_fibration b ProjectivePlane.complex_hopf)).
    refine (conn_point_elim (-1) (fun b => IsTrunc 1 (ProjectivePlane.complex_hopf b)) _ b).
    napply (istrunc_equiv_istrunc _ equiv_S1_Circle^-1). exact _.
Defined.

(** The kernel comparison glues as a mere identification over a family
    of spheres. No global choice of poles or oriented charts is needed. *)
Definition spin_fiberwise_kernel `{Univalence} (V : Type) (a : V -> V)
  (d : Tr 0 (V -> spin_coeff)) (chart : merely (Sphere 2 = V :> Type))
  (d0 : Trunc_functor 0 (spin_norm a) d = tr (fun _ => point spin_loops)) :
  merely (spin_lifts V a d <~> BAut Bool).
Proof.
  strip_truncations. destruct chart.
  pose proof (merely_path_is0connected (Sphere 2) (a North) North) as q.
  strip_truncations. apply tr. exact (spin_kernel_of_trivial_action a q d d0).
Defined.

Definition spin_chosen_lift `{Univalence} {V : Type} (a : V -> V) (d : Tr 0 (V -> spin_coeff))
  (chart : V <~> Sphere 2) (degree : tr (tr o chart) = d)
  (det : spin_norm a (tr o chart) = fun _ => point spin_loops) : spin_lifts V a d :=
  ((tr o chart; degree); det).

Definition spin_chosen_hopf_sphere `{Univalence} {V : Type} (a : V -> V) (d : Tr 0 (V -> spin_coeff))
  (chart : V <~> Sphere 2) (degree : tr (tr o chart) = d)
  (det : spin_norm a (tr o chart) = fun _ => point spin_loops) :
  hfiber (spin_chosen_lift a d chart degree det).1.1 (point spin_coeff) <~> Sphere 3 :=
  spin_fiber_at_truncation oE @equiv_functor_hfiber _ _ _ _ (tr o chart) (@tr 2 (Sphere 2))
     chart equiv_idmap (fun _ => idpath) (point spin_coeff).
