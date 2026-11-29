From HoTT Require Import Basics Types HSet Truncations Pointed.
Require Import ProjectivePlane HopfSpinLift BasedDoubleAction CyclicCoefficientParameter.
Require UniversalClassGenerator.
Module UniversalCyclicParameters.
Module U:=UniversalClassGenerator.UniversalClassGenerator.
Module C:=CyclicCoefficientParameter.CyclicCoefficientParameter.
Section Classes.
Context `{Univalence}(Y:pType)(ty:IsTrunc 2 Y)(v:second_loops(point Y)).
Definition classes:merely (C.square_class U.R.sign_group false Y ty v).
Proof.
 pose (f:=U.universal U.signs).
 refine (Trunc_functor (-1) _ (U.normalized_with_chart U.signs)).
 intros [ii [s [p q]]].
 exact (C.parameter U.R.sign_group false spin_coeff _ spin_coeff_connected f ii s p q Y ty v).
Defined.
End Classes.
End UniversalCyclicParameters.
