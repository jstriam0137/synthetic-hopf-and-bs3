From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags.
Require ThreeRaySegments FlagCarrierBoundary CapFlagCarriers.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ThreeRayFlagMap.
Import ThreeRaySegments.ThreeRaySegments.
Local Definition simple (x y:labels Unit Unit Unit):adjacent x y.
Proof. destruct x as [[]|[[]|[]]],y as [[]|[[]|[]]];first [exact tt|reflexivity]. Defined.
Local Definition inverse_square {Y:Type}{x y a b:Y}(u:x=a)(v:y=b)(p:x=y)(q:a=b)(h:p@v=u@q):
 q @ v^=u^ @ p.
Proof. destruct u,v. exact (concat_p1 _ @ (concat_1p _)^ @ h^ @ concat_p1 _ @ (concat_1p _)^). Defined.
Local Definition slide_segment {N A D:Type}{i j:space N A D}(p:i=j)
 {x0 y0 x y:labels N A D}(u:x0=x)(v:y0=y)(a:i=ray x0)(b:j=ray y0)(c:adjacent x y)
 (base:forall c0:adjacent x0 y0,p @ b=a @ segment x0 y0 c0):
 p @ (b @ ap ray v)=(a @ ap ray u) @ segment x y c.
Proof. destruct u,v. rewrite !concat_p1. apply base. Defined.
Section Colors.
Context `{Funext}{N A D:Type} `{IsHSet N,IsHSet A,IsHSet D}
 (n:N)(a:A)(d:D).
Local Notation f := (const n:Unit->N).
Local Notation g := (const a:Unit->A).
Local Notation h := (const d:Unit->D).
Local Notation out := (projection f g h).
Local Notation keep := (on_labels f g h).
Definition gauge (x:labels N A D)(b:bound n a d x):
 out (ray (shape x))=ray x := vertex f g h (shape x) @ ap ray (mark n a d x b).
Local Definition slide (v w:labels Unit Unit Unit)(x y:labels N A D)(u:keep v=x)(t:keep w=y)(c:adjacent x y):
 ap out (segment v w (simple v w)) @ (vertex f g h w @ ap ray t) =
 (vertex f g h v @ ap ray u) @ segment x y c.
Proof. apply (slide_segment _ u t _ _ c). exact (image f g h v w (simple v w)). Defined.
Definition edge (x y:labels N A D)(bx:bound n a d x)(by0:bound n a d y)(c:adjacent x y):
 segment x y c @ (gauge y by0)^=(gauge x bx)^ @ ap out (segment (shape x) (shape y) (simple _ _)) :=
 inverse_square (gauge x bx) (gauge y by0) _ _ (slide (shape x) (shape y) x y (mark n a d x bx) (mark n a d y by0) c).
End Colors.

Section Flag.
Context `{Funext}{I N A D:Type}(L:I->Type)`{IsHSet N,IsHSet A,IsHSet D}.
Local Notation P := (signed_axis_presentation I L).
Local Notation dart := (@cglue _ _ (flag_src P) (flag_tgt P)).
Local Notation rank := (CapFlagCarriers.CapFlagCarriers.rank_vertex L).
Local Notation lo := CapFlagCarriers.CapFlagCarriers.corner.
Local Notation mi := CapFlagCarriers.CapFlagCarriers.middle.
Local Notation hi := CapFlagCarriers.CapFlagCarriers.face.
Context (color:flag_vertex P->labels N A D)(adj:forall e:flag_edge P,adjacent (color(flag_src P e)) (color(flag_tgt P e)))
 (n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounded:forall t k,bound (n t) (a t) (d t) (color(rank t k))).
Definition graph:FlagCells.flag_graph P->space N A D :=
 Coeq_rec (space N A D) (ray o color) (fun e=>segment _ _ (adj e)).
Local Definition arc (e:flag_edge P):ap graph (cglue e)=segment _ _ (adj e) :=
 @Coeq_rec_beta_cglue _ _ (flag_src P) (flag_tgt P) _ (ray o color) (fun j=>segment _ _ (adj j)) e.
Local Definition word (t:flag_triangle P):FlagCells.flag_word P t=dart (flag_first P t) @ dart (flag_last P t) @ (dart (flag_long P t))^.
Proof. unfold FlagCells.flag_word. rewrite !concat_p1. reflexivity. Defined.
Section Face.
Context (t:flag_triangle P).
Local Notation out := (projection (const (n t):Unit->N) (const (a t):Unit->A) (const (d t):Unit->D)).
Local Notation c k := (color (rank t k)).
Local Notation val k := (ray(shape(c k))).
Local Notation gg k := (gauge (n t) (a t) (d t) (c k) (bounded t k)).
Local Notation small k l := (segment (shape(c k)) (shape(c l)) (simple _ _)).
Definition perimeter:Circle->space Unit Unit Unit :=
 Circle_rec _ (val lo) (small lo mi @ small mi hi @ (small lo hi)^).
Definition boundary:graph o (fun z=>FlagCells.boundary_loop P (t,z)) == out o perimeter.
Proof.
 refine (FlagCarrierBoundary.FlagCarrierBoundary.on_circle graph out (dart (flag_first P t)) (dart (flag_last P t)) (dart (flag_long P t))
 (small lo mi) (small mi hi) (small lo hi) (gg lo)^ (gg mi)^ (gg hi)^ _ _ _ _ (word t)).
 - exact (whiskerR (arc (flag_first P t)) _ @ edge _ _ _ (c lo) (c mi) _ _ _).
 - exact (whiskerR (arc (flag_last P t)) _ @ edge _ _ _ (c mi) (c hi) _ _ _).
 - exact (whiskerR (arc (flag_long P t)) _ @ edge _ _ _ (c lo) (c hi) _ _ _).
Defined.
Definition center:space N A D:=out (joinl tt).
Definition contraction (z:Circle):graph (FlagCells.boundary_loop P (t,z))=center :=
 boundary z @ ap out (@path_contr (space Unit Unit Unit) _ (perimeter z) (joinl tt)).
End Face.
Definition realization:flag_realization P->space N A D :=
 @Pushout_rec _ _ _ (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle) _
   graph center (fun tz=>contraction (fst tz) (snd tz)).
Definition at_vertex (v:flag_vertex P):realization (pushl(coeq v))=ray(color v):=1.
End Flag.
End ThreeRayFlagMap.
