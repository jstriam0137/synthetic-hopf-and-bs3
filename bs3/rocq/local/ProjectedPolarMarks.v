From HoTT Require Import Basics Types Pointed Truncations.
Require Import ProjectivePlane UniversalAxis AngularAnchor AngularMarkPaths EndpointMarkBeta PolarEndpointMarks.
Local Open Scope path_scope.
Module ProjectedPolarMarks.
Module M:=AngularMarkPaths.AngularMarkPaths.
Module B:=EndpointMarkBeta.EndpointMarkBeta.
Module I:=PolarEndpointMarks.PolarEndpointMarks.
Definition moving {A:Type}{E F:A->Type}(f:forall k,E k->F k){k l:A}(p:k=l)(x:E k):
 transport F p (f k x)=f l (transport E p x).
Proof. destruct p. reflexivity. Defined.
Definition mapped {A:Type}{E F:A->Type}(f:forall k,E k->F k){k l:A}{x:E k}{y:E l}
 (p:k=l)(q:transport E p x=y):
 ap (fun z:{t:A & E t}=>(z.1;f z.1 z.2):{t:A & F t}) (path_sigma' E p q)=
 path_sigma' F p (moving f p x @ ap (f l) q).
Proof. destruct p,q. reflexivity. Defined.
Definition following {A:Type}{b k l:A}(z:b=k)(p:k=l):transport (fun t=>b=t) p z=z@p.
Proof. destruct p. exact (concat_p1 z)^. Defined.
Section Marks.
Context `{Univalence}(T:two_point_sets).
Let A:=polar_coeff T.
Let b:=point A.
Let h:=polar_halfturn T.
Let E:=fun k:A=>M.endpoints (concat h:(b=k)->(b=k)).
Definition read (bit:Bool) (k:A)(z:E k):b=k:=if bit then z.1 else z.2.1.
Definition proj (bit:Bool)(z:I.marks T):{t:A & b=t}:=(z.1;read bit z.1 z.2).
Definition on_translated {k l:A}(p:k=l)(n s:b=k)(t:h@n=s)(bit:Bool):
 read bit k (n;(s;t)) @ p = read bit l (M.translated T p n s t).
Proof. destruct bit; reflexivity. Defined.
Definition slide {k l:A}(p:k=l)(n s:b=k)(t:h@n=s)(bit:Bool):
 moving (read bit) p (n;(s;t)) @ ap (read bit l) (M.slide T p n s t) =
 following (read bit k (n;(s;t))) p @ on_translated p n s t bit.
Proof.
 destruct p. cbn [moving following]. rewrite concat_1p. destruct bit.
all: cbn [on_translated]; rewrite concat_p1; unfold M.slide; cbn [internal_paths_rew]; lazymatch goal with |- ap _ (M.both ?op ?n ?s ?v ?w ?t ?r ?p ?q ?e) = _ =>
 first [exact (fst (B.both_beta op n s v w t r p q e)) |exact (snd (B.both_beta op n s v w t r p q e))] end.
Defined.
Context (k:A)(n s:b=k)(t:h@n=s)(an as_:b=b)(v:h@an=as_)
 (u:n@n^=an)(w:s@n^=as_)(square:AngularAnchor.AngularAnchor.recenter_cross h n s t @ w=ap (concat h) u @ v).
Let src:E k:=(n;(s;t)).
Let tar:E b:=(an;(as_;v)).
Let path:=M.chosen T k n s t an as_ v u w square.
Definition final_mark (bit:Bool):(read bit k src)@n^=read bit b tar.
Proof. destruct bit; [exact u|exact w]. Defined.
Definition projected (bit:Bool):ap (proj bit) path =
 path_sigma' (fun x:A=>b=x) n^ (following (read bit k src) n^ @ final_mark bit).
Proof.
 unfold path,M.chosen. refine (mapped (read bit) _ _ @ _).
 apply ap. rewrite ap_pp, concat_p_pp, slide.
destruct bit; cbn [on_translated]; rewrite concat_p1; apply (ap (concat _)).
 all: first [exact (fst (B.both_beta _ _ _ _ _ _ _ _ _ square))|exact (snd (B.both_beta _ _ _ _ _ _ _ _ _ square))].
Defined.
End Marks.
End ProjectedPolarMarks.
