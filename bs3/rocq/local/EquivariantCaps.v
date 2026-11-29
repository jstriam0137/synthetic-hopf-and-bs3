From HoTT Require Import Basics Types Truncations HSet Colimits.Coeq.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
From HoTT.Spaces.Finite Require Import Finite.
From HoTT.Homotopy Require Import Join.
Require Import AxisCharts DiagonalCharts ChartMonodromy SignedFlags SignedAntipode EquatorPolygon.
Require PolarCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module EquivariantCaps.
Local Opaque PolarCharts.PolarCharts.axis_chart PolarCharts.PolarCharts.diagonal_chart.
Definition signs_model (Z : BAut Bool) : merely (Z <~> Bool) :=
  Trunc_functor (-1) (equiv_path Z Bool) Z.2.
Definition reverse_model (Z : BAut Bool) : merely (Bool <~> Z) :=
  Trunc_functor (-1) (fun p => equiv_path Bool Z p^) Z.2.

Section Axis.
Context `{Univalence} {I : Set} `{IsHSet I, DecidablePaths I} (i : I)
  (three : merely (SignedFlags.Axis <~> I)).
Local Definition equator (z : I -> BAut@{Set _} Bool) := @axis_equator I H0 (fun j => (z j).1) i.
Local Definition chart (z : I -> BAut@{Set _} Bool) :=
  @PolarCharts.PolarCharts.axis_chart _ I IsHSet0 H0 (fun j => (z j).1) i
    (Trunc_functor (-1) idmap three) (fun j => signs_model (z j)).
Context (L : I -> Set) (h : forall i, merely (L i <~> Bool)).
Local Definition z (i : I) := two_signs (L i) (h i).
Definition axis_equivalence : signed_axis_sphere I L <~> Join (L i) (axis_equator L i) := chart z.
Definition axis_equivalence_antipode :
  axis_equivalence o signed_axis_antipode I L h ==
    functor_join (signs_swap (z i)) (coordinate_equator_flip i L h) o axis_equivalence :=
  @polar_projection_commutes _ (I -> BAut Bool) I (fun u => u) (fun u => u i) equator
    (fun u => chart u) z (ChartMonodromy.coordinate_loop z)
    (fun j => apD10_path_forall _ _ _ j) (apD10_path_forall _ _ _ i) h.
End Axis.

Section Diagonal.
Context `{Univalence} {I : Set} `{Finite I} (inh : merely I) (other : forall i, merely (other_axis I i))
  (three : merely (SignedFlags.Axis <~> I)).
Local Notation D := (ChartMonodromy.diagram (I:=I)).
Local Notation signs := ChartMonodromy.diagonal_signs.
Local Notation pole := ChartMonodromy.pole_set.
Local Notation which := ChartMonodromy.side.
Local Existing Instance ChartMonodromy.sign_finite.
Local Definition dchart (d : D) : signed_axis_sphere I (signs d) <~> Join (pole d) (ChartMonodromy.boundary inh other d) :=
  @PolarCharts.PolarCharts.diagonal_chart _ I (pole d) H0 (ChartMonodromy.sign_finite (pole d))
    inh other (signs d) (fun i => (d.2 i).2)
  (Trunc_functor (-1) idmap three) (reverse_model (pole d)).
Context (S : BAut@{Set _} Bool) (L : I -> Set) (h : forall i, merely (L i <~> Bool))
  (side : forall i, L i <~> S).
Local Definition d : D := (S;fun i => (two_signs (L i) (h i);side i)).
Definition diagonal_equivalence : signed_axis_sphere I L <~> Join S (ChartMonodromy.boundary inh other d) := dchart d.
Definition diagonal_equivalence_antipode :
  diagonal_equivalence o signed_axis_antipode I L h ==
  functor_join (signs_swap S) (diagonal_equator_flip inh other S L h side) o diagonal_equivalence :=
  @polar_projection_commutes _ D I ChartMonodromy.sign_at pole (ChartMonodromy.boundary inh other)
    (fun d x => dchart d x) d (ChartMonodromy.pole_loop d) (ChartMonodromy.loop_over_sign d)
    (ChartMonodromy.loop_over_poles d) h.
End Diagonal.

End EquivariantCaps.
