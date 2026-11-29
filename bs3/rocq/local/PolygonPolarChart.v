From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Spheres Circle BAut.Bool.
From HoTT.Universes Require Import BAut TruncType.
Require Import ProjectivePlane UniversalAxis PolygonSemicircles PolarAssembly.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** An equivariant sphere decomposition and two signed walks around
    its equator supply a polar chart in the projective-plane family. *)
Section Chart.
Universe i.
Context `{Univalence} (T : two_point_sets@{i Set Set Set}) (C V : Set)
  (a : C -> C) (anti : V -> V) (sphere_chart : V <~> Join T.1 C)
  (commutes : sphere_chart o anti == functor_join (polar_swap T) a o sphere_chart)
  (circle : merely (Sphere@{Set} 1 = C :> Set))
  (arc : forall s : T.1, forall y, y = a y)
  (tour : merely {y : C & {s : Bool <~> T.1 & IsEquiv (polygon_tour T C a arc y s)}}).
Definition polar_chart_of_polygon : polar_chart V anti.
Proof.
  pose (e := polygon_polar_equator T C circle a arc tour).
  exists (polygon_polar_class T C circle a arc tour).
  exists (equiv_functor_join (equiv_idmap : T.1 <~> T.1) e oE sphere_chart).
  intro x. refine (ap (functor_join idmap e) (commutes x) @ _).
  refine ((functor_join_compose _ _ _ _ (sphere_chart x))^ @ _).
  refine (functor2_join (fun _ => 1) (fun y => (polygon_polar_antipode T C circle a arc tour y)^) _ @ _).
  exact (functor_join_compose (idmap : T.1 -> T.1) e (polar_swap T) (concat (polar_halfturn T)) _).
Defined.
End Chart.

Section SmallSigns.
Universe i.
Context `{Univalence} (Z : BAut@{Set _} Bool).
Definition polar_labels : two_point_sets@{i Set Set Set}.
Proof.
  exists (Build_HSet Z). refine (Trunc_functor (-1) _ Z.2). intro p.
  apply equiv_path_trunctype. exact (equiv_path _ _ p).
Defined.
Definition polar_label_swap : polar_swap polar_labels == negb_baut_bool Z.
Proof.
  intro x. exact (ap (fun p => (negb_baut_bool (Z.1;p) : Z.1 <~> Z.1) x)
    (path_ishprop (polar_signs polar_labels).2 Z.2)).
Defined.
End SmallSigns.

Section Tour.
Universe i.
Context `{Univalence} (Z : BAut@{Set _} Bool) (C V : Set) (a : C -> C) (anti : V -> V)
  (chart : V <~> Join Z C)
  (commutes : chart o anti == functor_join (negb_baut_bool Z) a o chart)
  (arc : Z -> forall y, y=a y).
Local Notation T := (polar_labels Z).
Context (tour : merely {y : C & {s : Bool <~> Z & IsEquiv (polygon_tour T C a arc y s)}}).
Definition signed_tour_chart : polar_chart V anti.
Proof.
  simple refine (polar_chart_of_polygon T C V a anti chart _ _ arc tour).
  - intro x. refine (commutes x @ _). apply functor2_join; [|reflexivity].
    intro s. exact (polar_label_swap Z s)^.
  - refine (Trunc_functor (-1) _ tour). intros [y [s e]].
    exact (path_universe_uncurried (Build_Equiv _ _ _ e oE equiv_S1_Circle)).
Defined.
End Tour.
