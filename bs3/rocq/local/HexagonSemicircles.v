From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Universes Require Import BAut.
Require Import EquatorPolygon PolygonFamily PolygonAdvance PolygonSemicircles.
Require HexagonMonodromy DiagonalPolygonPeriod DiagonalPolygonOrientation.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module HexagonSemicircles.
Module K := HexagonMonodromy.HexagonMonodromy.
Module A := DiagonalPolygonOrientation.DiagonalPolygonOrientation.
Module N := DiagonalPolygonPeriod.DiagonalPolygonPeriod.
Module R := A.R.
Module D := A.D.
Section Hexagon.
Context `{Univalence} (T:R.base) (d:A.M.diagonals T).
Local Existing Instance D.finite_axes.
Local Existing Instance D.finite_poles.
Local Existing Instance K.set_at.
Local Notation B := (K.base T).
Local Notation V := (K.corner T).
Local Notation E := (K.face T).
Local Notation F := (K.flags T).
Local Definition v (a:B)(u:F a) : V a := ((snd u.1;fun j=>fst u.1 j.1);fst u.2).
Local Definition e (a:B)(u:F a) : E a := (fst u.1;snd u.2).
Local Notation b := (K.b T d).
Local Notation q := (K.q T d).
Definition graph := polygon_incidence_graph (v b) (e b).
Definition reversal : graph->graph := family_relabel V E F v e b q.
Local Definition unique (x y:F b) : v b x=v b y -> e b x=e b y -> x=y.
Proof.
  intros u w. apply path_sigma_hprop,path_prod.
  - exact (ap pr1 w).
  - exact (ap (fun k:V b=>k.1.1) u).
Defined.
Context (s:D.poles T d).
Local Notation outgoing := (A.hex_outgoing T d s).
Local Notation c := (outgoing_corner (v b) (e b) (A.flag_bit T d s) (A.positive T d s) (A.negative T d s)).
Local Notation m := (outgoing_side (v b) (e b) (A.flag_bit T d s) (A.positive T d s) (A.negative T d s)).
Local Notation n := (polygon_next (v b) (e b) outgoing).
Local Definition half (x:V b + E b) :
  iterate n 6 x = transport (fun t=> (V t + E t)%type) q x :=
  (same_iteration _ _ (N.node_is_incidence T d s) 6 x)^ @ N.hex_node_half T d s x @ (K.node_transport T d s x)^.
Definition opposite := family_opposite V E F v e b q unique outgoing c m 6 half.
Definition opposite_node (x:V b + E b) : opposite (coeq x)=ap coeq (half x).
Proof. exact (family_opposite_node V E F v e b q unique outgoing c m 6 half x @ concat_1p _). Defined.
Definition signed_walk (x:graph) : x=reversal x :=
  polygon_signed_walk n 6 (A.hex_directed T d s) reversal opposite x.
End Hexagon.
End HexagonSemicircles.
