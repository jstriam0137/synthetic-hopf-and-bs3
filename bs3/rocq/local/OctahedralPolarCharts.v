From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces Require Import Spheres.
Require Import PolarAssembly.
Require SquarePolarAssembly HexagonPolarAssembly SquareTour HexagonTour OctahedralFrames.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module OctahedralPolarCharts.
Module W := OctahedralFrames.OctahedralFrames.
Module M := W.M.
Module R := W.R.
Definition axial `{Univalence}(T:R.base)(i:R.axes T) : polar_chart (W.sphere T) (W.reflection T) :=
  SquarePolarAssembly.SquarePolarAssembly.coordinate_polar_chart T i (SquareTour.SquareTour.square_tour T i).
Definition diagonal `{Univalence}(T:R.base)(d:M.diagonals T) : polar_chart (W.sphere T) (W.reflection T) :=
  HexagonPolarAssembly.HexagonPolarAssembly.diagonal_polar_chart T d (HexagonTour.HexagonTour.hexagon_tour T d).

(** Choosing either signed end trivializes the corresponding polar label. *)
Definition coordinate_pole_labels `{Univalence}(T:R.base)(i:R.axes T) :
  R.signs T i <~> (axial T i).1.1.1 := equiv_idmap.
Definition diagonal_pole_labels `{Univalence}(T:R.base)(d:M.diagonals T) :
  DiagonalCharts.RotatingDiagonal.poles T d <~> (diagonal T d).1.1.1 := equiv_idmap.
End OctahedralPolarCharts.
