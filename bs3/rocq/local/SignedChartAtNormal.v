From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.WildCat Require Import Core Equiv Universe.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres Circle.
From HoTT.Universes Require Import BAut.
Require Import PolygonMarkedChart PolygonPolarChart PolygonSemicircles UniversalAxis PolarAssembly.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Definition replace_polar_chart `{Univalence} {X:Set} {r:X->X}
  (c:polar_chart X r) (b:polar_base) (p:c.1=b) (g:X<~>polar_sphere b)
  (h:forall x,transport polar_sphere p (c.2.1 x)=g x) :
  {coherent:g o r == polar_antipode b o g &
   c = @exist _ (fun t => {e:X<~>polar_sphere t & e o r == polar_antipode t o e}) b (g;coherent)}.
Proof.
  destruct c as [b0 [f k]]. cbn in p. destruct p.
  assert (e:f=g) by (apply path_equiv, path_forall; exact h).
  destruct e. exists k. reflexivity.
Defined.
Section SignedChart.
Universe i.
Context `{Univalence} (Z:BAut@{Set _} Bool) (C V:Set)
  (a:C->C) (r:V->V) (cap:V<~>Join Z C)
  (commutes:cap o r == functor_join (Bool.negb_baut_bool Z) a o cap)
  (arc:Z -> forall y,y=a y).
Local Notation T := (polar_labels Z).
Context (tour:merely {y:C & {s:Bool<~>Z & IsEquiv (polygon_tour T C a arc y s)}}).
Local Definition circle : merely (Sphere@{Set} 1=C :> Set).
Proof.
  refine (Trunc_functor (-1) _ tour). intros [y [s e]].
  exact (path_universe_uncurried (Build_Equiv _ _ _ e oE equiv_S1_Circle)).
Defined.
Local Notation c := (signed_tour_chart Z C V a r cap commutes arc tour).
Definition signed_chart_equator : C <~> polar_circle c.1 :=
  polygon_polar_equator T C circle a arc tour.
Definition signed_chart_at_normal (v:C) (x:V) :
  transport polar_sphere (based_polar_path T c.1.2 (signed_chart_equator v)) (c.2.1 x) =
  functor_join idmap (polar_radius T o PolygonSemicircles.polygon_chart T C circle a arc tour v) (cap x) :=
  signed_normalization T C circle a arc tour v (cap x).
Definition centered_sphere_equivalence (v:C) : V <~> polar_sphere (T;point (polar_coeff T)) :=
  equiv_functor_join equiv_idmap
    (pointed_equiv_equiv (polar_radius T) oE PolygonSemicircles.polygon_chart T C circle a arc tour v) oE cap.
Definition centered_signed_chart (v:C) :=
  replace_polar_chart c (T;point (polar_coeff T)) (based_polar_path T c.1.2 (signed_chart_equator v))
    (centered_sphere_equivalence v) (signed_chart_at_normal v).
Context (j:Join Bool Z <~> C) (perm:Z<~>Z).
Local Notation v := (j (joinl true)).
Context (south:a v=j (joinl false))
  (halves:forall t:Z, arc t v @ south = ap j (zigzag true false (perm t))).
Definition signed_chart_on_join (x:V) :
  transport polar_sphere (based_polar_path T c.1.2 (signed_chart_equator v)) (c.2.1 x) =
  functor_join idmap (polar_radius T o (emap Susp perm : Susp Z <~> Susp Z)^-1 o equiv_join_susp Z o j^-1) (cap x) :=
  signed_join_normalization T C circle a arc tour j perm south halves (cap x).
Definition normalized_signed_equivalence :
  V <~> polar_sphere (T;point (polar_coeff T)) :=
  equiv_functor_join equiv_idmap
    (pointed_equiv_equiv (polar_radius T) oE (emap Susp perm)^-1 oE equiv_join_susp Z oE j^-1) oE cap.
Definition normalized_signed_chart :=
  replace_polar_chart c (T;point (polar_coeff T))
    (based_polar_path T c.1.2 (signed_chart_equator v)) normalized_signed_equivalence signed_chart_on_join.
End SignedChart.
