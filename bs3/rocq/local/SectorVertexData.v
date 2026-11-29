From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require AngularSector SectorMap IncidenceFans.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SectorVertexData.
Local Notation sector := AngularSector.AngularSector.sector.
Local Notation member := AngularSector.AngularSector.member.
Local Notation radius := AngularSector.AngularSector.radius.
Local Notation ray := IncidenceFans.IncidenceFans.ray.
Local Notation permits := IncidenceFans.IncidenceFans.member.
Local Notation spoke := IncidenceFans.IncidenceFans.spoke.
Section Node.
Context {V E D:Type}(l r:E->V)(read:Coeq l r->Join Bool D)(n:Bool)(half:sector l r read (joinl n)).
Definition at_vertex (v:V) := {c:Bool+D & {front:read(coeq v)=ray c &
 forall a:member half v,{s:permits n c & radius half v a @ front=spoke n c s}}}.
End Node.
Section Change.
Context {V E D:Type}(l r:E->V)(f g:Coeq l r->Join Bool D)(h:f==g)
 (n:Bool)(half:sector l r f (joinl n))(a:forall v,at_vertex l r f n half v).
Definition along (v:V):at_vertex l r g n (SectorMap.along l r h half) v.
Proof.
 destruct (a v) as [c [front valid]]. exists c,((h (coeq v))^ @ front).
 intro w. destruct (valid w) as [u p]. exists u.
 refine (_ @ p). exact (concat_p_pp _ _ _ @ whiskerR (concat_pp_V _ _) _).
Defined.
End Change.
Section Relabel.
Context {V E W K D:Type}(l r:E->V)(s t:K->W)(edges:E<~>K)(nodes:V<~>W)
 (p:forall e,nodes(l e)=s(edges e))(q:forall e,nodes(r e)=t(edges e)).
Local Notation ix := (functor_coeq edges nodes p q).
Context (f:Coeq l r->Join Bool D)(g:Coeq s t->Join Bool D)(h:g o ix==f)(n:Bool).
Section Forward.
Context (c:sector l r f (joinl n))(describe:forall v,at_vertex l r f n c v).
Local Notation pushed := (AngularSector.AngularSector.push l r s t edges nodes p q f g h (joinl n) c).
Local Definition cancel {Y:Type}{a b d x:Y}(u:a=b)(v:d=b)(e:b=x):
 ((u @ v^) @ 1) @ (v @ e)=u @ e.
Proof. destruct u,v,e. reflexivity. Defined.
Definition push (w:W):at_vertex s t g n pushed w.
Proof.
 pattern w. apply (equiv_ind nodes). intro v. destruct (describe v) as [tag [front sound]].
 exists tag,(h (coeq v) @ front).
 intro mark. pose (mw:=AngularRelabel.AngularRelabel.unpack nodes (member c) v 1 mark).
 destruct (sound mw) as [valid beta]. exists valid.
 pose (canonical:=AngularRelabel.AngularRelabel.put nodes (member c) v 1 mw).
 pose (eq:=@path_ishprop _ (AngularSector.AngularSector.member_prop pushed _) mark canonical).
 refine (whiskerR (ap (radius pushed _) eq) _ @ _).
 exact (cancel (radius c v mw) (h (coeq v)) front @ beta).
Defined.
End Forward.
Section Back.
Context (c:sector s t g (joinl n))(describe:forall v,at_vertex s t g n c v).
Local Notation back := (AngularSector.AngularSector.pull l r s t edges nodes p q f g h (joinl n) c).
Definition pull (v:V):at_vertex l r f n back v.
Proof.
 destruct (describe (nodes v)) as [tag [front good]]. exists tag,((h (coeq v))^ @ front).
 intro w. destruct (good w) as [ok beta]. exists ok.
 exact (concat_p_pp _ _ _ @ whiskerR (concat_pp_V _ _) _ @ beta).
Defined.
End Back.
End Relabel.
End SectorVertexData.
