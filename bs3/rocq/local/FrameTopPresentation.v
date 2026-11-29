From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Finite.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import FlagCells FlagDimension MarkedDimension SpinAxis.
Require FrameTopCohomology FrameOrientation FlagCoboundary TopCochainRestriction FlagTopCochains EdgeOrbits.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FrameTopPresentation.
Module H:=FrameTopCohomology.FrameTopCohomology.
Module F:=H.F.
Module D:=H.D.
Module W:=H.W.
Module R:=H.R.
Module O:=FrameOrientation.FrameOrientation.
Module C:=FlagTopCochains.FlagTopCochains.
Module B:=FlagCoboundary.FlagCoboundary.
Module N:=TopCochainRestriction.TopCochainRestriction.
Local Definition edge_orientation `{Univalence} (e:B.edge_indices F.presentation):=
 O.direction_orientation e.1 (pushl (coeq (flag_tgt (F.presentation e.1) e.2))).
Definition edge_charts `{Univalence}:merely {ec:B.edge_charts F.presentation D.direction &
 forall e,tr (ec e)=edge_orientation e}.
Proof.
 pose (P:=fun e:B.edge_indices F.presentation=>{c:Circle<~>B.Qedge F.presentation D.direction e & tr c=edge_orientation e}).
 pose proof (B.choose EdgeOrbits.EdgeOrbits.finite_edge_orbits
 (fun e=>O.chart_in_component (edge_orientation e))) as h. strip_truncations.
 exact (tr ((fun i=>(h i).1);(fun i=>(h i).2))).
Defined.
Section Marked.
Context `{Univalence} (M:R.base->Type)(fin:forall t,Finite (M t)).
Local Notation P:=(H.presentation M).
Local Notation Q:=(H.tangent M).
Local Definition marked_edges: {x:sig EdgeOrbits.EdgeOrbits.sides & M x.1}<~>B.edge_indices P.
Proof. snapply equiv_adjointify.
 - intros [[t e] m]. exact ((t;m);e).
 - intros [[t m] e]. exact ((t;e);m).
 - intros [[t m] e]. reflexivity.
 - intros [[t e] m]. reflexivity.
Defined.
Local Definition edge_finite:=finite_equiv' _ marked_edges
 (@finite_sigma _ (fun x:sig EdgeOrbits.EdgeOrbits.sides=>M x.1) EdgeOrbits.EdgeOrbits.finite_edge_orbits (fun x=>fin x.1)).
Definition forget (u:C.total P Q):W.octahedral_frames:=(u.1.1;u.2).
Definition forget_face (u:C.regions P):C.regions F.presentation:=(u.1.1;u.2).
Definition forget_edge (u:B.edge_indices P):B.edge_indices F.presentation:=(u.1.1;u.2).
Context (fc:C.region_charts F.presentation D.direction)(ec:B.edge_charts F.presentation D.direction)(A:AbGroup).
Definition restriction (a:C.regions F.presentation->A):
 C.realize P Q A (fc o forget_face) (a o forget_face)=C.realize F.presentation D.direction A fc a o forget :=
 N.restriction F.presentation D.direction A fc a (@pr1 _ M).
Definition presentation (a b:C.regions P->A):
 merely(C.realize P Q A (fc o forget_face) a = C.realize P Q A (fc o forget_face) b)
 <-> merely {w:B.edge_indices P->A & a=B.add_edge P Q A (fc o forget_face) (ec o forget_edge) w b} :=
 B.exact_relations P Q A (fc o forget_face) (ec o forget_edge) (H.corner_dim M fin) (H.face_dim M fin)
 edge_finite (H.chamber_indices M fin) a b.
End Marked.
End FrameTopPresentation.
