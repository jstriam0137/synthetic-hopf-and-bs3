From HoTT Require Import Basics Types Truncations Pointed Colimits.Coeq.
From HoTT.Homotopy Require Import Suspension.
From HoTT.WildCat Require Import Core Equiv Universe.
From HoTT.Spaces Require Import Circle Spheres.
Require Import ProjectivePlane PlaneCofiber UniversalAxis.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** Walking m edges gives a homotopy on every point of the geometric
    cycle. Its value at a vertex is the concatenation of the m edges. *)
Section Walk.
  Context {X : Type} (next : X -> X).
  Local Notation G := (Coeq idmap next).
  Definition polygon_step : G -> G := Coeq_rec G (fun x => coeq (next x)) (fun x => cglue (next x)).
  Definition polygon_step_path : idmap == polygon_step.
  Proof.
    refine (Coeq_ind _ (fun x => cglue x) _). intro x.
rewrite (transport_paths_FlFr (f:=idmap) (g:=polygon_step) (cglue x)). rewrite ap_idmap.
rewrite concat_Vp, concat_1p. exact (Coeq_rec_beta_cglue (f:=idmap) (g:=next) G
      (fun z => coeq (next z)) (fun z => cglue (next z)) x).
  Defined.
  Fixpoint polygon_advance (m : nat) (y : G) : G :=
    match m with O => y | S n => polygon_advance n (polygon_step y) end.
  Fixpoint polygon_walk (m : nat) (y : G) : y = polygon_advance m y :=
    match m with O => 1 | S n => polygon_step_path y @ polygon_walk n (polygon_step y) end.
End Walk.

(** Reversing just the midpoint-to-corner edges does not change the
    realization of an incidence graph. This construction is functorial
    in its finite input, including the chosen orientation. *)
Section ReverseEdges.
  Context {V E Y : Type} (l r : V -> Y) (l' r' : E -> Y).
  Local Definition choose {A : Type} (f : V -> A) (g : E -> A) : V + E -> A :=
    fun u => match u with inl x => f x | inr x => g x end.
  Local Definition L := choose l l'.
  Local Definition R := choose r r'.
  Local Definition L' := choose l r'.
  Local Definition R' := choose r l'.
  Local Definition fw (u : V + E) : @coeq _ _ L' R' (L u) = coeq (R u) :=
    match u with inl x => cglue (inl x) | inr y => (cglue (inr y))^ end.
  Local Definition bw (u : V + E) : @coeq _ _ L R (L' u) = coeq (R' u) :=
    match u with inl x => cglue (inl x) | inr y => (cglue (inr y))^ end.
  Definition polygon_reverse_edges : Coeq L R <~> Coeq L' R'.
  Proof.
    pose (f := Coeq_rec (Coeq L' R') coeq fw).
    pose (g := Coeq_rec (Coeq L R) coeq bw).
    refine (equiv_adjointify f g _ _).
    - refine (Coeq_ind _ (fun _ => 1) _). intro u.
      rewrite (transport_paths_FlFr (f:=f o g) (g:=idmap) (cglue u)). rewrite concat_p1. apply moveR_Vp. rewrite concat_p1. symmetry. rewrite ap_idmap, ap_compose.
      unfold g. rewrite Coeq_rec_beta_cglue. destruct u as [x|y].
      + exact (Coeq_rec_beta_cglue (Coeq L' R') coeq fw (inl x)).
      + change (ap f (cglue (inr y))^ = cglue (inr y)). rewrite ap_V.
        unfold f. rewrite Coeq_rec_beta_cglue. apply inv_V.
    - refine (Coeq_ind _ (fun _ => 1) _). intro u.
      rewrite (transport_paths_FlFr (f:=g o f) (g:=idmap) (cglue u)). rewrite concat_p1. apply moveR_Vp. rewrite concat_p1. symmetry. rewrite ap_idmap, ap_compose.
      unfold f. rewrite Coeq_rec_beta_cglue. destruct u as [x|y].
      + exact (Coeq_rec_beta_cglue (Coeq L R) coeq bw (inl x)).
      + change (ap g (cglue (inr y))^ = cglue (inr y)). rewrite ap_V.
        unfold g. rewrite Coeq_rec_beta_cglue. apply inv_V.
  Defined.
End ReverseEdges.

Section Bipartite.
  Context {V E D : Type} (v : D -> V) (e : D -> E).
  Definition polygon_incidence_graph := Coeq (fun d => inl (v d)) (fun d => inr (e d)).
  Context (outgoing : V + E <~> D) (corner : forall x, v (outgoing (inl x)) = x)
    (midpoint : forall y, e (outgoing (inr y)) = y).
  Definition polygon_next (w : V + E) : V + E :=
    match w with inl x => inr (e (outgoing (inl x))) | inr y => inl (v (outgoing (inr y))) end.
  Definition directed_incidence_chart : Coeq idmap polygon_next <~> polygon_incidence_graph.
  Proof.
    pose (l := fun x : V => @inl V E (v (outgoing (inl x)))).
    pose (r := fun x : V => @inr V E (e (outgoing (inl x)))).
    pose (l' := fun y : E => @inl V E (v (outgoing (inr y)))).
    pose (r' := fun y : E => @inr V E (e (outgoing (inr y)))).
    refine (_ oE (polygon_reverse_edges l r l' r')^-1 oE _).
    - refine (equiv_functor_coeq' outgoing equiv_idmap _ _); intros [x|y]; reflexivity.
    - refine (equiv_functor_coeq' equiv_idmap equiv_idmap _ _).
      + intro u. destruct u as [x|y]; [exact (ap inl (corner x))^ | exact (ap inr (midpoint y))^].
      + intros [x|y]; reflexivity.
  Defined.
End Bipartite.

(** Transporting a directed half-perimeter to the original incidence
    graph produces a signed semicircle through every point. *)
Definition polygon_signed_walk {X C : Type} (next : X -> X) (n : nat)
  (e : Coeq idmap next <~> C) (a : C -> C)
  (opposite : forall z, e (polygon_advance next n z) = a (e z))
  (y : C) : y = a y :=
  equiv_ind e (fun y => y = a y)
    (fun z => ap e (polygon_walk next n z) @ opposite z) y.

Definition polygon_signed_walk_at {X C : Type} (next : X -> X) (n : nat)
  (e : Coeq idmap next <~> C) (a : C -> C)
  (opposite : forall z, e (polygon_advance next n z) = a (e z)) (z : Coeq idmap next) :
  polygon_signed_walk next n e a opposite (e z) = ap e (polygon_walk next n z) @ opposite z.
Proof. exact (@equiv_ind_comp _ _ e _ (fun y => y = a y)
  (fun w => ap e (polygon_walk next n w) @ opposite w) z). Defined.

Local Definition around_two_edges : Circle <~> Susp Bool :=
  PlaneCofiber.susp_change oE equiv_S1_Circle^-1.
Local Definition around_two_edges_loop : ap around_two_edges loop = merid true @ (merid false)^.
Proof.
change (ap (functor_susp S0_to_Bool o Circle_to_S1) loop = merid true @ (merid false)^).
rewrite (ap_compose Circle_to_S1 (functor_susp S0_to_Bool)). unfold Circle_to_S1. rewrite Circle_rec_beta_loop.
  rewrite ap_pp, ap_V, !functor_susp_beta_merid. reflexivity.
Defined.

Section Arcs.
  Context `{Univalence} (T : two_point_sets) (C : Type) (circle : merely (Sphere 1=C :> Type))
    (a : C -> C) (arc : forall t : T.1, forall y : C, y = a y).
  Definition polygon_semicircle_fold (y : C) : Susp T.1 -> C :=
    Susp_rec y (a y) (fun t => arc t y).
  Definition polygon_tour (y : C) (labels : Bool <~> T.1) :=
    Circle_rec C y (arc (labels true) y @ (arc (labels false) y)^).
  Local Definition fold_tour (y : C) (labels : Bool <~> T.1) :
    polygon_semicircle_fold y o functor_susp labels o around_two_edges == polygon_tour y labels.
  Proof.
    snapply Circle_ind. 1: reflexivity.
    rewrite (transport_paths_FlFr (f:=polygon_semicircle_fold y o functor_susp labels o around_two_edges)
      (g:=polygon_tour y labels) loop). rewrite concat_p1. apply moveR_Vp. rewrite concat_p1. symmetry.
    rewrite (ap_compose around_two_edges (polygon_semicircle_fold y o functor_susp labels)),
      (ap_compose (functor_susp labels) (polygon_semicircle_fold y)), around_two_edges_loop.
    rewrite ap_pp, ap_V, !functor_susp_beta_merid, ap_pp, ap_V.
    unfold polygon_semicircle_fold, polygon_tour. rewrite !Susp_rec_beta_merid, Circle_rec_beta_loop.
    reflexivity.
  Defined.

  Definition polygon_semicircles
    (tour : merely {y : C & {s : Bool <~> T.1 & IsEquiv (polygon_tour y s)}})
    (y : C) : IsEquiv (polygon_semicircle_fold y).
  Proof.
    strip_truncations. destruct tour as [y0 [s w]].
pose proof (transport (IsConnected (Tr 0)) circle (isconnected_sn (-1))) as c.
    pose proof (merely_path_is0connected C y0 y) as p. strip_truncations. destruct p.
pose (q := (emap Susp s : Susp Bool <~> Susp T.1)).
    apply (@cancelR_isequiv _ _ _ (q oE around_two_edges) _ _).
    exact (@isequiv_homotopic _ _ _ _ w (fun z => (fold_tour y0 s z)^)).
  Defined.

  Local Definition polygon_chart tour (y : C) := (Build_Equiv _ _ _ (polygon_semicircles tour y))^-1%equiv.
  Local Definition polygon_north tour (y : C) : polygon_chart tour y y = North :=
    @eissect _ _ _ (polygon_semicircles tour y) North.
  Local Definition polygon_south tour (y : C) : polygon_chart tour y (a y) = South :=
    @eissect _ _ _ (polygon_semicircles tour y) South.
  Definition polygon_polar_class tour : polar_base :=
    polar_semicircle_class T C circle a (polygon_chart tour) (polygon_north tour) (polygon_south tour).
  Definition polygon_polar_equator tour :
    C <~> polar_circle (polygon_polar_class tour) :=
    polar_semicircle_chart T C circle a (polygon_chart tour) (polygon_north tour) (polygon_south tour).

  Definition polygon_polar_antipode
    (tour : merely {y : C & {s : Bool <~> T.1 & IsEquiv (polygon_tour y s)}}) (y : C) :
    polar_halfturn T @ polygon_polar_equator tour y = polygon_polar_equator tour (a y).
  Proof.
    exact (polar_semicircle_antipode T C circle a (polygon_chart tour) (polygon_north tour) (polygon_south tour) y).
  Defined.
End Arcs.






