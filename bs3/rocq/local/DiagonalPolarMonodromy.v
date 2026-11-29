From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Universes Require Import BAut.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags SignedAntipode ChartMonodromy.
Require HexagonMonodromy PolarCharts DiagonalCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module DiagonalPolarMonodromy.
Module K := HexagonMonodromy.HexagonMonodromy.
Module PC := PolarCharts.PolarCharts.
Module D := DiagonalCharts.RotatingDiagonal.
Module W := PC.W.
Module R := PC.R.
Local Opaque PC.diagonal_chart.
Section Actual.
Context `{Univalence} (T:R.base).
Local Notation B := (K.base T).
Local Notation I := (R.axes T).
Local Definition small_poles (b:B) : merely (Bool <~> K.P T b) :=
  Trunc_functor (-1) (fun p=>equiv_path _ _ p^) b.1.1.2.
Local Definition chart (b:B) : signed_axis_sphere I (K.L T b) <~> Join (K.P T b) (K.boundary T b) :=
  @PC.diagonal_chart _ I (K.P T b) (D.finite_axes T) b.2 (D.axes_inhabited T) (D.others_exist T)
    (K.L T b) (fun i=>(b.1.2 i).2) (PC.three T) (small_poles b).
Context (d:D.M.diagonals T).
Definition sphere_equivalence : W.sphere T <~> Join (D.poles T d) (D.equatorial_polygon T d) := chart (K.b T d).
Definition equivariant : sphere_equivalence o W.reflection T ==
  functor_join (signs_swap (K.Z T d)) (K.equator_reversal T d) o sphere_equivalence.
Proof.
  simple refine (@polar_projection_commutes _ B I (fun b i=>ChartMonodromy.sign_at b.1 i)
    (fun b=>ChartMonodromy.pole_set b.1) (K.boundary T) (fun b x=>chart b x)
    (K.b T d) (K.q T d) (K.sign_q T d) _ (W.sign_chart T)).
  refine (ap_compose pr1 ChartMonodromy.pole_set (K.q T d) @ _).
  rewrite (K.under_q T d). apply ChartMonodromy.loop_over_poles.
Defined.
Definition agrees_with_polar_chart : sphere_equivalence=PC.diagonal_poles T d.
Proof.
  unfold sphere_equivalence, chart, PC.diagonal_poles.
  apply ap. apply path_ishprop.
Defined.
End Actual.
End DiagonalPolarMonodromy.
