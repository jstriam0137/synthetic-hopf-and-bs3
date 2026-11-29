From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.

Local Open Scope path_scope.
Module PolarMeridianCoherence.
Section DependentPaths.
Context {X Y:Type}(f:X->Y)(q:Y).
Local Notation P:=(fun x=>q=f x).
Local Notation Q:=(fun x=>f x=q).
Definition carry {x y:X}(t:x=y){p:P x}{s:Q x}{p':P y}{s':Q y}
 (u:transport P t p=p')(v:transport Q t s=s')(e:p^=s):(p')^=s'.
Proof. destruct t. cbn in u,v. destruct u,v. exact e. Defined.
Definition along (a:forall x,P x)(b:forall x,Q x){x y:X}(t:x=y)
 (l:(a x)^=b x)(r:(a y)^=b y)
 (u:transport P t (a x)=a y)(v:transport Q t (b x)=b y)
 (du:apD a t=u)(dv:apD b t=v)
 (cube:carry t u v l=r):transport (fun w=>(a w)^=b w) t l=r.
Proof. destruct du,dv. destruct t. exact cube. Defined.
End DependentPaths.
Definition reverse_triangle {Y:Type}{x y z:Y}(s:x=y)(p:y=z){h:x=z}
 (tri:s @ p=h){b:z=y}(back:p^=b):h @ b=s.
Proof. destruct back,tri. destruct p,s. reflexivity. Defined.
Local Definition from_center {A:Type}(B:A->Type)(a:A)(b:B a)(c:Contr (sig B))
 (P:forall x,B x->Type)(h:P a b):forall x y,P x y:=
 fun x y=>transport (fun z=>P z.1 z.2) (@path_contr _ c (a;b) (x;y)) h.
Section Cube.
Context {X Y:Type}(f:X->Y){x y:X}(t:x=y){q:Y}(s:f x=q)(p:q=f y)
 {h:f x=f y}(beta:ap f t=h)(tri:s @ p=h){b:f y=q}(back:p^=b).
Definition out_rule := @transport_paths_Fr X Y f x y q t s^ @
 ((1 @@ beta) @ moveR_Vp _ _ _ tri^).
Definition in_rule := @transport_paths_Fl X Y f x y q t s @
 moveR_Vp _ _ _ (whiskerR beta b @ reverse_triangle s p tri back)^.
Definition inverts:carry f q t out_rule in_rule (inv_V s)=back.
Proof.
 unfold out_rule,in_rule. destruct back. destruct t,s,beta.
 clear back beta t s. revert p tri.
 assert (C:Contr {p:f x=f x & 1 @ p=1}).
 { change (Contr (hfiber (concat (idpath (f x))) 1)). apply contr_map_isequiv. apply isequiv_concat_l. }
 apply (from_center (fun p:f x=f x=>1 @ p=1) 1 1 C). reflexivity.
Defined.
End Cube.
End PolarMeridianCoherence.
