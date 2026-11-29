From HoTT Require Import Basics Types HFiber Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require ChamberCoverCounts FiberMarkDegree.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SingleMarkCover.
Local Notation R:=RotationTorsors.RotationTorsors.base.
Local Notation P:=FlagOrbits.FlagOrbits.presentation.
Local Notation faces:=ChamberCoverCounts.ChamberCoverCounts.faces.
Definition blank:R->Type:=fun _=>Unit.
Definition forget (M:R->Type):faces M->faces blank:=
 FiberMarkDegree.FiberMarkDegree.faces P blank M (fun _ _=>tt).
Definition fiber (M:R->Type)(r:faces blank):M r.1.1 <~> hfiber (forget M) r.
Proof.
 refine (_ oE hfiber_fibration r (fun z:faces blank=>M z.1.1)).
 transparent assert (e:({s:faces blank & M s.1.1}<~>faces M)).
 { snapply equiv_adjointify.
   - intros [[[t u] c] a]. exact((t;a);c).
   - intros [[t a] c]. exact(((t;tt);c);a).
   - intros [[t a] c]. reflexivity.
   - intros [[[t []] c] a]. reflexivity. }
 refine (equiv_functor_hfiber (h:=e)(k:=equiv_idmap _) _ r). intros [[[t []] c] a]. reflexivity.
Defined.
Section Counts.
Context `{Univalence}.
Definition axis_three (r:faces blank):merely(Fin 3<~>hfiber (forget RotationTorsors.RotationTorsors.axes) r).
Proof. destruct r as [[[t p] []] c]. revert c. strip_truncations. destruct p. intro c.
 exact(tr(fiber RotationTorsors.RotationTorsors.axes ((RotationTorsors.RotationTorsors.origin;tt);c) oE RotationTorsors.RotationTorsors.axes_at_origin^-1)).
Defined.
Definition diagonal_four (r:faces blank):merely(Fin 4<~>hfiber(forget OctahedralOrbits.OctahedralOrbits.diagonals) r).
Proof. destruct r as [[[t p] []] c]. revert c. strip_truncations. destruct p. intro c.
 exact(tr(fiber OctahedralOrbits.OctahedralOrbits.diagonals ((RotationTorsors.RotationTorsors.origin;tt);c) oE OctahedralOrbits.OctahedralOrbits.diagonals_at_origin^-1 oE ChamberCoverCounts.ChamberCoverCounts.diagonal_choices)).
Defined.
End Counts.
End SingleMarkCover.
