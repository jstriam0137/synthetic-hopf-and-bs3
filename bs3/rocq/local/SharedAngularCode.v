From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require SectorVertexData.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SharedAngularCode.
Local Notation ray := IncidenceFans.IncidenceFans.ray.
Local Notation m := AngularSector.AngularSector.member.
Local Notation rho := AngularSector.AngularSector.radius.
Local Notation permits := IncidenceFans.IncidenceFans.member.
Local Notation spoke := IncidenceFans.IncidenceFans.spoke.
Definition code {V E D:Type}(l r:E->V)(read:Coeq l r->Join Bool D) :=
  forall v:V,{tag:Bool+D & read (coeq v)=ray tag}.
Definition valid {V E D:Type}(l r:E->V)(read:Coeq l r->Join Bool D)(labels:code l r read)
 (n:Bool)(half:AngularSector.AngularSector.sector l r read (joinl n)) :=
 forall (v:V)(a:m half v),{w:permits n (labels v).1 & rho half v a @ (labels v).2=spoke n (labels v).1 w}.
Definition describe {V E D:Type}(l r:E->V)(read:Coeq l r->Join Bool D)(c:code l r read)
 (n:Bool)(half:AngularSector.AngularSector.sector l r read (joinl n))(ok:valid l r read c n half) (z:V):
 SectorVertexData.SectorVertexData.at_vertex l r read n half z := ((c z).1;((c z).2;ok z)).
Section Maps.
Context {V E W K D:Type}(l r:E->V)(s t:K->W)(edges:E<~>K)(nodes:V<~>W)
 (p:forall e,nodes(l e)=s(edges e))(q:forall e,nodes(r e)=t(edges e)).
Local Notation ix := (functor_coeq edges nodes p q).
Context (f:Coeq l r->Join Bool D)(g:Coeq s t->Join Bool D)(h:g o ix==f).
Definition forward (c:code l r f):code s t g := fun z=>
 let x:=nodes^-1 z in let w:=eisretr nodes z in let old:=c x in
 (old.1;((ap (g o coeq) w)^ @ h(coeq x)) @ old.2).
Definition backward (c:code s t g):code l r f:=fun z=>
 let v:=c(nodes z) in (v.1;(h(coeq z))^ @ v.2).
Local Definition cancel {Z:Type}{a b c d j:Z}(u:a=b)(v:c=b)(w:c=d)(z:b=j):
 ((u @ v^) @ w) @ (((w^ @ v) @ z))=u @ z.
Proof. destruct u,v,w,z. reflexivity. Defined.
Definition forward_valid (c:code l r f)(n:Bool)(half:_)(ok:valid l r f c n half):
 valid s t g (forward c) n (AngularSector.AngularSector.push l r s t edges nodes p q f g h (joinl n) half).
Proof.
 intros z a. pose (x:=nodes^-1 z). pose (e:=eisretr nodes z).
 pose (b:=AngularRelabel.AngularRelabel.unpack nodes (m half) x e a).
 destruct (ok x b) as [w beta]. exists w.
 pose (pushed:=AngularSector.AngularSector.push l r s t edges nodes p q f g h (joinl n) half).
 pose (canonical:=AngularRelabel.AngularRelabel.put nodes (m half) x e b).
 pose (eq:=@path_ishprop _ (AngularSector.AngularSector.member_prop pushed _) a canonical).
 exact (whiskerR (ap (rho pushed _) eq) _ @ cancel (rho half x b) (h (coeq x)) (ap (g o coeq) e) (c x).2 @ beta).
Defined.
Definition backward_valid (c:code s t g)(n:Bool)(half:_)(ok:valid s t g c n half):
 valid l r f (backward c) n (AngularSector.AngularSector.pull l r s t edges nodes p q f g h (joinl n) half).
Proof.
 intros z a. destruct (ok (nodes z) a) as [w beta]. exists w.
 exact (concat_p_pp _ _ _ @ whiskerR (concat_pp_V _ _) _ @ beta).
Defined.
End Maps.
Section Maps.
Context {V E D:Type}(l r:E->V)(f g:Coeq l r->Join Bool D)(h:f==g).
Definition along (c:code l r f):code l r g := fun z=>((c z).1;(h (coeq z))^ @ (c z).2).
Definition along_valid (c:code l r f)(n:Bool)(half:_)(ok:valid l r f c n half):
 valid l r g (along c) n (SectorMap.along l r h half).
Proof. intros z a. destruct (ok z a) as [w beta]. exists w.
 exact (concat_p_pp _ _ _ @ whiskerR (concat_pp_V _ _) _ @ beta). Defined.
End Maps.
End SharedAngularCode.
