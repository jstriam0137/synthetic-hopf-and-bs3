From HoTT Require Import Basics Types.
Require FlagwiseFromCells FlagwiseDiagonalMarks PhysicalCellTarget PhysicalMixedAgreement.

Module IntegralFlagAgreement.
Section Chart.
Polymorphic Universe a b.
Polymorphic Constraint Set < a, a < b.
Context `{Univalence}.
Definition agreement : @FlagwiseComparisonDomain.FlagwiseComparisonDomain.comparison@{a} H.
Proof.
  apply (@FlagwiseFromCells.FlagwiseFromCells.agreement@{a b} H
    (@FlagwiseDiagonalMarks.FlagwiseDiagonalMarks.verified@{a b} H)).
  intros T i d. apply (@PhysicalCellTarget.PhysicalCellTarget.into_mixed@{a b} H T i d).
  exact (@PhysicalMixedAgreement.PhysicalMixedAgreement.comparison@{a} H T i d).
Defined.
End Chart.
End IntegralFlagAgreement.
