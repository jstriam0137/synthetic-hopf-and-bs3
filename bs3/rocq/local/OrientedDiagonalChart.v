From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import UniversalAxis PolarAssembly FlagFrameIsotopy ProjectivePlane.
Require OctahedralPolarCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module OrientedDiagonalChart.
Section Poles.
Context `{Univalence}.
Definition switch_poles (b:polar_base):polar_sphere b <~> polar_sphere b :=
  equiv_functor_join (polar_swap b.1) equiv_idmap.
Definition switch_commutes (b:polar_base) :
  switch_poles b o polar_antipode b == polar_antipode b o switch_poles b.
Proof.
  intro x.
  refine ((functor_join_compose (polar_swap b.1) (concat (polar_halfturn b.1))
            (polar_swap b.1) idmap x)^ @ _).
  exact (functor_join_compose (polar_swap b.1) idmap (polar_swap b.1) (concat (polar_halfturn b.1)) x).
Defined.
Definition switch {V:Type}{a:V->V}(c:polar_chart V a):polar_chart V a :=
  (c.1; (switch_poles c.1 oE c.2.1;
    fun x=>ap (switch_poles c.1) (c.2.2 x) @ switch_commutes c.1 (c.2.1 x))).
End Poles.

Section Normal.
Context `{Univalence} (T:two_point_sets) (Y:Type).
Local Notation V := (trunctype_type T.1).
Local Notation n := (polar_swap T).
Context (angle:Join Bool V->Y).
Local Notation X := (flag_normal_sphere T).
Definition coordinate : X->Join V Y :=
  functor_join idmap angle o trijoin_twist Bool V V.
Definition diagonal : X->Join V Y :=
  coordinate o functor_join idmap (join_sym V V).
Definition oriented : X->Join V Y := functor_join n idmap o diagonal.
Local Definition switch_ray (x:X) :
  coordinate (functor_join idmap (functor_join n idmap) x) =
    functor_join n idmap (coordinate x).
Proof.
  refine (ap (functor_join idmap angle) (trijoin_twist_nat idmap n idmap x) @ _).
  refine ((functor_join_compose n (functor_join idmap idmap) idmap angle _)^ @ _).
  refine (functor2_join (fun _=>1) (fun z=>ap angle (functor_join_idmap z)) _ @ _).
  exact (functor_join_compose idmap angle n idmap _).
Defined.
(** Exchanging the roles of the marked coordinate and diagonal while
    switching the diagonal pole sends x_s to y_s and y_s to x_(-s). *)
Definition oriented_quarter_turn (x:X) : oriented x = coordinate (flag_normal_turn T x) :=
  (switch_ray (functor_join idmap (join_sym V V) x))^ @
    ap coordinate (functor_join_compose (idmap:Bool->Bool) (join_sym V V) idmap (functor_join n idmap) x)^.
Definition oriented_isotopy (x:X) : coordinate x=oriented x :=
  ap coordinate (flag_normal_isotopy T x) @ (oriented_quarter_turn x)^.
Definition coordinate_ray (u:V):coordinate (joinr (joinl u))=joinl u := 1.
Definition diagonal_ray (u:V):diagonal (joinr (joinr u))=joinl u := 1.
Definition switched_diagonal_ray (u:V):oriented (joinr (joinr u))=joinl (n u) := 1.
End Normal.

Local Notation Torsor := OctahedralPolarCharts.OctahedralPolarCharts.R.base.
Local Notation Ds := OctahedralPolarCharts.OctahedralPolarCharts.M.diagonals.
Definition corrected_diagonal `{Univalence} (T:Torsor)(d:Ds T) :=
  switch (OctahedralPolarCharts.OctahedralPolarCharts.diagonal T d).
End OrientedDiagonalChart.
