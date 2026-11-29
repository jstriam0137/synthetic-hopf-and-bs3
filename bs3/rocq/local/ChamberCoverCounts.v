Require RotationTorsors.
From HoTT Require Import Basics Types HFiber Truncations.
From HoTT.Spaces.Finite Require Import Fin.
Require Import FlagCells.
Require FlagTopCochains FrameTopCohomology OctahedralOrbits MarkedBaseConnectivity.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberCoverCounts.
Module H:=FrameTopCohomology.FrameTopCohomology.
Module M:=OctahedralOrbits.OctahedralOrbits.
Module R:=RotationTorsors.RotationTorsors.
Module B:=MarkedBaseConnectivity.MarkedBaseConnectivity.
Section Counts.
Context `{Univalence}.
Definition faces (m:R.base->Type):=H.C.regions (H.presentation m).
Definition axis (f:faces B.both):faces R.axes:=((f.1.1;fst f.1.2);f.2).
Definition diagonal (f:faces B.both):faces M.diagonals:=((f.1.1;snd f.1.2);f.2).
Definition diagonal_choices : Fin 4 <~> M.diagonal.
Proof.
 snapply equiv_adjointify.
 - intros [[[[e|[]]|[]]|[]]|[]];[destruct e|exact(true,true)|exact(true,false)|exact(false,true)|exact(false,false)].
 - intros [[|][|]];[exact(inl(inl(inl(inr tt))))|exact(inl(inl(inr tt)))|exact(inl(inr tt))|exact(inr tt)].
 - intros [[|][|]];reflexivity.
 - intros [[[[e|[]]|[]]|[]]|[]];[destruct e|reflexivity|reflexivity|reflexivity|reflexivity].
Defined.
Definition axis_chart (r:faces R.axes):M.diagonals r.1.1<~>hfiber axis r.
Proof.
 refine (_ oE hfiber_fibration r (fun s:faces R.axes=>M.diagonals s.1.1)).
 transparent assert (e:({s:faces R.axes & M.diagonals s.1.1}<~>faces B.both)).
 { snapply equiv_adjointify.
   - intros [[[t a] c] b]. exact ((t;(a,b));c).
   - intros [[t [a b]] c]. exact (((t;a);c);b).
   - intros [[t [a b]] c]. reflexivity.
   - intros [[[t a] c] b]. reflexivity. }
 refine (equiv_functor_hfiber (h:=e)(k:=equiv_idmap _) _ r). intros [[[t a] c] b]. reflexivity.
Defined.
Definition diagonal_chart (r:faces M.diagonals):R.axes r.1.1<~>hfiber diagonal r.
Proof.
 refine (_ oE hfiber_fibration r (fun s:faces M.diagonals=>R.axes s.1.1)).
 transparent assert (e:({s:faces M.diagonals & R.axes s.1.1}<~>faces B.both)).
 { snapply equiv_adjointify.
   - intros [[[t b] c] a]. exact ((t;(a,b));c).
   - intros [[t [a b]] c]. exact (((t;b);c);a).
   - intros [[t [a b]] c]. reflexivity.
   - intros [[[t b] c] a]. reflexivity. }
 refine (equiv_functor_hfiber (h:=e)(k:=equiv_idmap _) _ r). intros [[[t b] c] a]. reflexivity.
Defined.
Definition axis_four (r:faces R.axes):merely (Fin 4<~>hfiber axis r).
Proof. destruct r as [[[t h] a] c]. revert a c. strip_truncations. destruct h. intros a c.
 exact(tr(axis_chart ((R.origin;a);c) oE M.diagonals_at_origin^-1 oE diagonal_choices)).
Defined.
Definition diagonal_three (r:faces M.diagonals):merely (Fin 3<~>hfiber diagonal r).
Proof. destruct r as [[[t h] b] c]. revert b c. strip_truncations. destruct h. intros b c.
 exact(tr(diagonal_chart ((R.origin;b);c) oE R.axes_at_origin^-1)).
Defined.
End Counts.
End ChamberCoverCounts.
