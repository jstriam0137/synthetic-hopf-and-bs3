From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require HexagonTriangleSectors HexagonSharedCode CapSectorAnchor HexagonCompressionAnchor SquareNormalGauges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonNormalGauges.
Local Notation ray := IncidenceFans.IncidenceFans.ray.
Local Definition spoke_along {V:Type}(n:Bool){k:Bool+V}(q:inl n=k):
 ap ray q^=(IncidenceFans.IncidenceFans.spoke n k (transport (IncidenceFans.IncidenceFans.member n) q 1))^.
Proof. destruct q. reflexivity. Defined.
Local Definition spoke_from_tag {V:Type}(n:Bool)(k:Bool+V)(p:k=inl n):
 ap ray p=(IncidenceFans.IncidenceFans.spoke n k (transport (IncidenceFans.IncidenceFans.member n) p^ 1))^.
Proof. exact (ap (ap ray) (inv_V p)^ @ spoke_along n p^). Defined.

Local Definition at_spoke {V:Type}(n:Bool)(k:Bool+V)(p:k=inl n)
 (v:IncidenceFans.IncidenceFans.member n k):
 ap ray p=(IncidenceFans.IncidenceFans.spoke n k v)^.
Proof.
 refine (spoke_from_tag n k p @ ap (fun t=>(IncidenceFans.IncidenceFans.spoke n k t)^) _).
 exact (@path_ishprop _ (IncidenceFans.IncidenceFans.member_prop n k) _ _).
Defined.
Local Definition choose {A B:Type}(a:A)(b:B)(t:Bool):if t then A else B:=
 match t as u return (if u then A else B) with true=>a|false=>b end.
Section Flag.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base)
 (i:RotationTorsors.RotationTorsors.axes T) (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation L := (RotationTorsors.RotationTorsors.signs T).
Local Notation P := (SignedFlags.signed_axis_presentation (RotationTorsors.RotationTorsors.axes T) L).
Local Notation j := (HexagonFlagNormalization.HexagonFlagNormalization.flagged_equator T i d).
Local Notation poly := (FlagHexagonJoin.FlagHexagonJoin.polygon_model T i d).
Let negative:=HexagonCompression.HexagonCompression.at_negative T i d.
Local Ltac diagram k:=lazymatch type of negative with (?color ?nm)=_ =>
 lazymatch nm with @transport _ _ _ _ _ ?np => k color np nm end end.
Let node (t:Bool):=ltac:(diagram ltac:(fun color np nm=>exact (if t then np else nm))).
Let tag:=ltac:(diagram ltac:(fun color np nm=>exact color)).
Local Opaque RotationTorsors.RotationTorsors.axes RotationTorsors.RotationTorsors.signs
 RotationTorsors.RotationTorsors.rotation_group HexagonMonodromy.HexagonMonodromy.q
 HexagonCompression.HexagonCompression.corner HexagonCompression.HexagonCompression.face.
Definition normal_tag (t:Bool) : tag(node t)=inl t.
Proof.
 destruct t.
 - exact (HexagonCompression.HexagonCompression.at_positive T i d).
 - exact negative.
Defined.
Local Notation inv := (HexagonCompressionPaths.HexagonCompressionPaths.inverse_subdivision T i d).
Local Notation situated_at t := (inv (coeq(node t)) @ ap ray (normal_tag t)=eissect j (joinl t)).
Definition situated (t:Bool): if t then situated_at true else situated_at false.
Proof.
 destruct t.
 - exact (whiskerL _ (at_spoke true _ (normal_tag true) (HexagonCompression.HexagonCompression.north_ok T i d)) @
   HexagonCompressionAnchor.HexagonCompressionAnchor.computes T i d true).
 - exact (whiskerL _ (at_spoke false _ (normal_tag false) (HexagonCompression.HexagonCompression.south_ok T i d)) @
   HexagonCompressionAnchor.HexagonCompressionAnchor.computes T i d false).
Defined.
Context (hv:IsHSet(FlagCells.flag_vertex P)).
Local Notation full := (HexagonTriangleSectors.HexagonTriangleSectors.closed_face T i d).
Local Definition outer := ltac:(
 let c:=eval cbv beta zeta delta [HexagonTriangleSectors.HexagonTriangleSectors.closed_face] in full in
 lazymatch c with @HexagonCapSectors.HexagonCapSectors.closed_face ?U ?T ?i ?d ?hs ?ad ?ident ?inc ?read ?agree =>
 let data:=constr:(HexagonSharedCode.HexagonSharedCode.labels T i d hs ad ident inc read agree hv) in
 let expanded:=eval cbv beta zeta delta [HexagonSharedCode.HexagonSharedCode.labels] in data in
 lazymatch expanded with @CapSectorCode.CapSectorCode.labels ?univ ?I ?S ?L ?hI ?hS ?hL ?hv ?lab ?edge
 ?N ?D ?V ?l ?r ?e ?v ?p ?q ?read ?mesh =>
 exact (@CapSectorAnchor.CapSectorAnchor.computes univ I S L hI hS hL hv lab edge N D V l r e v p q read mesh)
 end end).
Local Definition remove_inversions {Z:Type}{x y z:Z}(p:x=y)(q:y=z):
 ((p^)^ @ 1) @ q=p @ q := whiskerR (concat_p1 _ @ inv_V _) _.
Local Ltac compute_at t :=
 let h:=constr:(outer (node t)) in
 lazymatch type of h with @paths _ (?front @ ap ?ray ?p) (?s @ ?k) =>
 exact (SquareNormalGauges.SquareNormalGauges.paste ray front s k p (normal_tag t) (eissect j (joinl t)) h
  (remove_inversions (inv (coeq(node t))) (ap ray (normal_tag t)) @ situated t))
 end.
Local Definition positive:=ltac:(compute_at true).
Local Definition negative_ray:=ltac:(compute_at false).
Definition computes (t:Bool):=choose positive negative_ray t.
End Flag.
End HexagonNormalGauges.
