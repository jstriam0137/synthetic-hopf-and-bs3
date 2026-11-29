From HoTT Require Import Basics Types.
Require FlagwiseFromCells DiagonalChartMarks.
Module FlagwiseDiagonalMarks.
Section Flags.
Polymorphic Universe a b.
Polymorphic Constraint Set<a, a<b.
Context `{Univalence}.
Local Opaque NormalizedTourRays.NormalizedTourRays.ray ExplicitVertexCoordinates.ExplicitVertexCoordinates.physical_ray.
Definition verified : @FlagwiseFromCells.FlagwiseFromCells.diagonal_marks@{a b} H.
Proof.
  intros T i d. exact (@DiagonalChartMarks.DiagonalChartMarks.both@{a} H T i d).
Defined.
End Flags.
End FlagwiseDiagonalMarks.
