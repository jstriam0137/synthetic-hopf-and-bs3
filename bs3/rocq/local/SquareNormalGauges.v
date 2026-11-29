From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require SquareSharedCode SquareCompressionAnchor CapSectorAnchor.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareNormalGauges.
Local Notation ray := IncidenceFans.IncidenceFans.ray.
Local Definition paste {A Y:Type}(f:A->Y){a b c:A}{u v:Y}(w:u=f a)(s:u=v)(t:v=f b)
 (p:a=b)(q:b=c)(r:v=f c)(h:w @ ap f p=s @ t)(k:t @ ap f q=r):
 w @ ap f (p@q)=s @ r.
Proof. rewrite ap_pp,concat_p_pp,h,concat_pp_p,k. reflexivity. Defined.
Section Flag.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base)
 (i:RotationTorsors.RotationTorsors.axes T) (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation L := (RotationTorsors.RotationTorsors.signs T).
Local Notation P := (SignedFlags.signed_axis_presentation (RotationTorsors.RotationTorsors.axes T) L).
Context (hv:IsHSet(FlagCells.flag_vertex P)).
Local Notation j := (FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Local Notation vs := (SquareCapSectors.SquareCapSectors.square_vertices T i).
Local Notation ns := (FlagNormalChart.FlagNormalChart.nodes T i d).
Local Notation tag := (SquareSharedCode.SquareSharedCode.labels T i d hv).
Local Notation model := (SquareSharedCode.SquareSharedCode.model T i).
Local Definition outer := ltac:(
 let c:=eval cbv beta zeta iota delta [SquareSharedCode.SquareSharedCode.labels] in tag in
 lazymatch c with @CapSectorCode.CapSectorCode.labels ?U ?I ?S ?L ?hI ?hS ?hL ?hv ?lab ?edge
 ?N ?D ?V ?l ?r ?e ?v ?p ?q ?read ?mesh =>
 exact (@CapSectorAnchor.CapSectorAnchor.computes U I S L hI hS hL hv lab edge
  N D V l r e v p q read mesh) end).
Local Definition inner := ltac:(
 let c:=eval cbv beta zeta iota delta [SquareSharedCode.SquareSharedCode.mesh] in (SquareSharedCode.SquareSharedCode.mesh T i d) in
 lazymatch c with @SharedAngularCode.SharedAngularCode.forward ?V ?E ?W ?K ?D ?l ?r ?s ?t ?es ?ns ?p ?q ?f ?g ?h ?c =>
 exact (@AngularCodeAnchor.AngularCodeAnchor.computes V E W K D l r s t es ns p q f g h c) end).
Definition computes (b:Bool) := ltac:(
 let x:=constr:(inr(inl b):((Bool * L i) + (Bool + L i))%type) in
 let h:=constr:(outer (ns x)) in let k:=constr:(inner x) in
 lazymatch type of h with @paths _ (?front @ ap ?ray ?p) (?s @ ?t) =>
 lazymatch type of k with @paths _ (_ @ ap _ ?q) (?mid @ _) =>
 exact (paste ray front s t p q (eissect j (joinl b)) h
   (k @ concat_p1 mid @ SquareCompressionAnchor.SquareCompressionAnchor.computes T i d b))
 end end).
End Flag.
End SquareNormalGauges.
