From HoTT Require Import Basics Types Truncations.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags FlagCells MarkedDimension.
Require OctahedralCellCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SignedFamilyGraphs.
Section Family.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base).
Let I:Set:=RotationTorsors.RotationTorsors.axes T.
Let L:I->Set:=RotationTorsors.RotationTorsors.signs T.
Context (small:I->BAut@{Set _} Bool).
Let signs:I->Set:=fun i=>(small i).1.
Definition change:merely (L=signs).
Proof.
 apply (Trunc_functor (-1) (path_forall L signs)).
 pose (finite:=DiagonalCharts.RotatingDiagonal.finite_axes T).
 refine (@center _ (@finite_sections_connected _ I finite (-1) (fun i=>L i=signs i) _)).
 intro i. refine (contr_inhabited_hprop (merely (L i=signs i)) _).
 pose proof (OctahedralFrames.OctahedralFrames.sign_chart T i) as first.
 pose proof (small i).2 as second.
 strip_truncations. apply tr. exact (path_universe_uncurried first @ second^).
Defined.
Definition rank_graph:IsTrunc 1 (FlagCells.flag_graph (signed_axis_presentation I signs)).
Proof.
 pose proof change as p. strip_truncations.
 exact (transport (fun l:I->Set=>IsTrunc 1 (FlagCells.flag_graph (signed_axis_presentation I l))) p (OctahedralCellCharts.OctahedralCellCharts.rank_graph T)).
Defined.
End Family.
End SignedFamilyGraphs.
