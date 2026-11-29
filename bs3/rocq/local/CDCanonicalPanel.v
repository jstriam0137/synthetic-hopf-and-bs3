From HoTT Require Import Basics Types Pointed Truncations Cubical.PathSquare.
From HoTT.Homotopy Require Import Join Suspension.
From Octonionic Require Import BRDiamondNaturality.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDCanonicalPanel.
Local Notation I:=(Susp@{Set} Unit).
Definition square {A:Type@{Set}}(s:Susp@{Set} A):Type:=
  PathSquare (@merid@{Set} (Susp@{Set} A) North) (@merid (Susp A) South)^ (merid s) (merid (susp_neg A s))^.
Definition north {A}:square (@North A):=sq_path 1.
Definition south {A}:square (@South A):=sq_path (concat_pV _ @ (concat_pV _)^).
Definition relative {X:Type}(P:X->Type){i j:X}(n:P i)(s:P j):=
  {f:forall x,P x & ((f i = n)*(f j = s))%type}.
Definition disk:=relative (@square Unit) north south.
Local Instance disk_contractible `{Funext}:Contr disk.
Proof.
  unfold disk,relative. 
  assert (each:forall x:I,Contr (square x)).
  { intro x. unfold square. exact (contr_equiv _ sq_path). }
  simple refine (@istrunc_sigma _ _ _ _ _).
Defined.

Section Push.
Context {A:Type@{Set}}(k:A).
Let ch:I->Susp@{Set} A:=chamber_inclusion k.
Let im:=functor_susp ch.
Let edge (x:I):ap im (merid x)=merid (ch x):=functor_susp_beta_merid ch x.
Let last (x:I):ap im (merid (susp_neg Unit x))=merid (susp_neg A (ch x)) :=
  edge _ @ ap merid (susp_neg_natural (fun _:Unit=>k) x)^.
Definition send (x:I)(d:square x):square (ch x) :=
  map_oriented_square im (edge North) (edge South) (edge x) (last x) d.
Local Definition last_north:last North=edge South:=concat_p1 _.
Local Definition last_south:last South=edge North:=concat_p1 _.
Definition send_north:send North north=north.
Proof. unfold send,north. rewrite last_north. exact (map_vertical_cap im (edge North) (edge South)). Defined.
Definition send_south:send South south=south.
Proof. unfold send,south. rewrite last_south. exact (map_horizontal_cap im (edge North) (edge South)). Defined.
Definition send_panel (v:disk):@relative I (fun x:I=>square (ch x)) North South north south :=
  (fun x=>send x (v.1 x);
   (ap (send North) (fst v.2) @ send_north,ap (send South) (snd v.2) @ send_south)).
End Push.

Section Glue.
Context {A:Type@{Set}}(P:Susp@{Set} A->Type) {n:P North}{s:P South}.
Let panels:=(relative P n s).
Let on_arc (k:A):=@relative I (fun i:I=>P (chamber_inclusion k i)) North South n s.
Definition restrict (f:panels)(k:A):on_arc k :=
  (fun i=>f.1 (chamber_inclusion k i); f.2).
Local Definition lift_edge (k:A)(v:on_arc k) : transport P (merid k) n=s.
Proof.
  pose (i:=chamber_inclusion k). pose (p:=@merid Unit tt).
  refine (transport2 P (functor_susp_beta_merid (fun _:Unit=>k) tt)^ n @ _).
  refine ((transport_compose P i p n)^ @ _).
  exact (ap (transport (fun x:I=>P (i x)) p) (fst v.2)^ @ apD v.1 p @ snd v.2).
Defined.
Definition close (w:forall k,on_arc k):panels :=
  (Susp_ind P n s (fun k=>lift_edge k (w k)); (1,1)).
End Glue.
Section Uniqueness.
Context {A:Type@{Set}}(P:Susp@{Set} A->Type) {n:P North}{s:P South}.
Local Definition pointwise {X:Type}{Q:X->Type}{i j:X}{p:Q i}{q:Q j}
  (u v:relative Q p q)(eq:u=v):
  {h:forall x,u.1 x=v.1 x & ((h i=fst u.2 @ (fst v.2)^)*
                              (h j=snd u.2 @ (snd v.2)^))%type}.
Proof. destruct eq. exists (fun _=>1). exact ((concat_pV _)^,(concat_pV _)^). Defined.
Definition paste (u v:relative P n s)(h:forall k,restrict P u k=restrict P v k):u.1==v.1.
Proof.
  snapply Susp_ind.
  - exact (fst u.2 @ (fst v.2)^).
  - exact (snd u.2 @ (snd v.2)^).
  - intro k. pose (w:=pointwise _ _ (h k)).
    exact (lift_edge (fun x=>u.1 x=v.1 x) k (w.1;w.2)).
Defined.
End Uniqueness.

Section Canonical.
Context `{Funext} (A:Type@{Set}).
Local Notation family:=(@relative (Susp@{Set} A) (@square A) North South north south).
Definition canonical:family:=close (@square A) (fun k=>send_panel k (center disk)).
Definition disk_restrictions (v:family):=
  forall k:A,{ d:disk & restrict square v k=send_panel k d }.
Definition compare (u v:family)(l:disk_restrictions u)(r:disk_restrictions v):u.1==v.1.
Proof.
  apply (paste square). intro k.
  exact ((l k).2 @ ap (send_panel k) (path_contr (l k).1 (r k).1) @ (r k).2^).
Defined.
End Canonical.
End CDCanonicalPanel.
