From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Require TopCochainRestriction CellularIncidence.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module WaveRestriction.
Module N:=TopCochainRestriction.TopCochainRestriction.
Module G:=CellularIncidence.CellularIncidence.
Module C:=G.C.
Section Marking.
Context `{Univalence} {I J:Type}(S:I->FlagPresentation)(Q:forall t,flag_realization(S t)->Type)
 (c:G.F.region_charts S Q)(X:pType)(a:G.faces S X)(m:J->I).
Local Definition S' j:=S(m j).
Local Definition Q' j:=Q(m j).
Definition forget (x:G.F.total S' Q'):G.F.total S Q:=(m x.1;x.2).
Definition forget_region (x:G.F.regions S'):G.F.regions S:=(m x.1;x.2).
Local Definition raw_rule (j:J)(e:{u:flag_triangle(S' j)*Circle & Q' j (pushl (FlagCells.boundary_loop (S' j) u))}):
 G.raw S' Q' (c o forget_region) X (a o forget_region)(j;e)=G.raw S Q c X a (m j;e).
Proof. destruct e as [[i x] v]. reflexivity. Defined.
Definition restriction:G.realize S' Q' (c o forget_region) X (a o forget_region)=G.realize S Q c X a o forget.
Proof.
 apply path_forall. intros [j v]. unfold G.realize,C.total_chart,forget.
 refine (N.sum_rule _ _ _ _ _ _ _ j _ @ _ @ (N.sum_rule _ _ _ _ _ _ _ (m j) _)^).
 apply (ap (fun k=>C.cocycle _ _ X k _)),path_forall. intro e. apply raw_rule.
Defined.
End Marking.
End WaveRestriction.
