From HoTT Require Import Basics Types Truncations.
From HoTT.Universes Require Import TruncType.
Require Import ProjectivePlane UniversalAxis.
Require FlagAngleTransport.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagLabelPath.
Section Labels.
Context `{Univalence} {T U:two_point_sets}(e:T.1<~>U.1).
Definition by_equivalence : T=U := path_sigma_hprop T U (equiv_path_trunctype T.1 U.1 e).
Definition on_sign (x:T.1) : FlagAngleTransport.FlagAngleTransport.labels_change by_equivalence x = e x.
Proof.
  refine (transport_compose (fun z=>trunctype_type z) (@pr1 _ _) by_equivalence x @ _).
  refine (transport_compose idmap trunctype_type (ap pr1 by_equivalence) x @ _).
  refine (ap (fun p=>transport idmap p x) _ @ transport_path_universe_uncurried e x).
  exact (ap (ap trunctype_type) (ap_pr1_path_sigma_hprop T U (equiv_path_trunctype T.1 U.1 e)) @ @ap_trunctype _ _ _ _ e).
Defined.
End Labels.
End FlagLabelPath.
