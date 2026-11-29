From HoTT Require Import Basics Types Pointed Homotopy.Join Homotopy.Join.TriJoin.
Require CDTransverseExtension CDTransverseEndpoints CDTransverseSignedSweep CDJoinedCorrection CDJoinNaturalityBeta.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDTransverseSignedFrame.
Module E:=CDTransverseEndpoints.CDTransverseEndpoints.
Module X:=E.X.
Module T:=CDTransverseSignedSweep.CDTransverseSignedSweep.
Module J:=CDJoinedCorrection.CDJoinedCorrection.
Module B:=CDJoinNaturalityBeta.CDJoinNaturalityBeta.
Local Definition preindex {X Y Z:Type}(l:X->Y){f g:Y->Z}(h:f==g)
  {x y:X}(p:x=y){r:l x=l y}(a:ap l p=r):
 concat_Ap (fun v=>h (l v)) p =
 ((ap_compose l f p @ ap (ap f) a) @@ 1) @ concat_Ap h r @
 (1 @@ (ap_compose l g p @ ap (ap g) a)^).
Proof. destruct a,p. cbn. generalize (h (l x)). generalize (g (l x)). intros z []. reflexivity. Defined.
Local Definition units {X:Type}{x y:X}{p q r s:x=y}(l:p=q)(m:q=r)(n:s=r):
 (l @@ 1) @ equiv_p1_1q m @ (1 @@ n^) = equiv_p1_1q (l @ m @ n^).
Proof. destruct l,m,n^. destruct p. reflexivity. Defined.
Local Definition combine {X:Type}{x y:X}{p q r s:x=y}(l:p=q)(m:q=r)(n:s=r)
   (u:q @ 1=1 @ r)(d:u=equiv_p1_1q m):
 (l @@ 1) @ u @ (1 @@ n^) = equiv_p1_1q (l @ m @ n^).
Proof. destruct d^. apply units. Defined.
Section Roll.
Context {S T V:Type}(i:S->T)(j:T->V)(g:S->V){x y:S}(p:x=y)
 (l:j (i x)=g x)(r:j (i y)=g y).
Let bordered (k:ap j (ap i p) @ r=l @ ap g p):ap (j o i) p @ r = l @ ap g p :=
 (ap_compose i j p @@ 1) @ k.
Local Definition single_pack (k:ap j (ap i p) @ r=l @ ap g p):
 transport_paths_FFlFr p l @ moveR_Vp_p_inv _ _ _ _ k =
 B.pack (j o i) g p l r (bordered k).
Proof. destruct p. unfold bordered. cbn. rewrite (concat_1p k). reflexivity. Defined.
End Roll.
Local Definition single {A B0 T V:Type}(i:Join A B0->T)(j:T->V)(g:Join A B0->V)
 (l:forall a,j(i(joinl a))=g(joinl a))(r:forall b,j(i(joinr b))=g(joinr b))
 (h:forall a b,ap j (ap i (jglue a b)) @ r b=l a @ ap g (jglue a b))(a:A)(b:B0):
 concat_Ap (Join_ind_FFlFr i j g l r h) (jglue a b)=
 (ap_compose i j (jglue a b) @@ 1) @ h a b.
Proof. apply (equiv_inj (B.pack (j o i) g _ _ _)). refine (B.actual _ _ @ _).
 unfold Join_ind_FFlFr. refine (Join_ind_beta_jglue _ l r _ a b @ _).
 exact (single_pack i j g _ _ _ _).
Defined.
Local Definition append_mark {T Z:Type}(f:T->Z){x y:T}{p q:x=y}{r:f x=f y}(v:p=q)(e:ap f q=r):
 internal_paths_rew_r (fun u=>ap f u=r) e v = ap (ap f) v @ e.
Proof. destruct v. symmetry. apply concat_1p. Defined.
Local Definition middle {T:Type}{x y:T}{p q r:x=y}(l:p=q)(m:q=r):
 (l @@ 1) @ equiv_p1_1q m=equiv_p1_1q (l@m).
Proof. destruct l,m,p. reflexivity. Defined.
Local Definition add {V:Type}{x y:V}{p q r:x=y}{m:p=q}{n:q=r}
  (hp:p @ 1=1 @ q)(hq:q @ 1=1 @ r)(u:hp=equiv_p1_1q m)(v:hq=equiv_p1_1q n):
  concat_p_pp p 1 1 @ whiskerR hp 1 @ concat_pp_p 1 q 1 @ whiskerL 1 hq @ concat_p_pp 1 1 r
  =equiv_p1_1q (m@n).
Proof. destruct u^,v^,m,n,p. reflexivity. Defined.
Local Definition same {X Y:Type}{f g:X->Y}(h k:f==g){s t:X}(p:s=t)
 (i:h s=k s)(j:h t=k t)
 (d:whiskerL (ap f p) j @ concat_Ap k p=concat_Ap h p @ whiskerR i (ap g p)):
 transport (fun z=>h z=k z) p i=j.
Proof.
 destruct p. cbn [transport concat_Ap ap] in *. revert i j d.
 generalize (h s),(k s). generalize (g s). intros v b c i j. destruct i,b.
 cbn. intro d. pose (u:=concat_p1 (whiskerL 1 j)).
 exact ((whiskerL_1p_1 j)^ @ u^ @ d)^.
Defined.
Local Definition cancel_in {V:Type}{x0 x1 x2 x3 x4 x5:V}
 (a:x0=x1)(b:x1=x2)(c:x2=x3)(d:x4=x3)(e:x5=x4):
 ((a @ (b @ (c @ d^))) @ e^) @ ((e @ d) @ c^)=a @ b.
Proof. destruct a,b,c. revert x5 e. revert x4 d. refine (paths_ind_r _ _ _). refine (paths_ind_r _ _ _). reflexivity. Defined.
Local Definition zeros {V:Type}{x y:V}(a b:x=y)(c:a=b):1 @ b=a @ 1:=
 concat_1p b @ c^ @ (concat_p1 a)^.
Local Definition unit_leg {X Y:Type}(f:X->Y){x y:X}(p:x=y){r:f x=f y}(e:ap f p=r):
 ((ap_compose idmap f p @ ap (ap f) (ap_idmap p)) @ e) @ (ap_idmap r)^
 =ap_compose f idmap p @ ap (ap idmap) e.
Proof. destruct e,p. reflexivity. Defined.
Local Definition cancel_unit {V:Type}{x y z t:V}(p:x=y)(q:y=z)(r:z=t):
 ((p @ (q @ r)) @ r^)=p@q.
Proof. destruct p,q,r. reflexivity. Defined.
Section Plane.
Universe j. Constraint Set < j.
Context (A B0 C:Type@{Set}).
Let Q:=Join A B0.
Let Y:=TriJoin A B0 C.
Let plane:=X.plane A B0 C.
Let jbeta (a:A)(b:B0):ap plane (jglue a b)=join12 a b:=Join_rec_beta_jglue join1 join2 join12 a b.
Let leg (V:Y->Y)(a:A)(b:B0):ap (V o plane) (jglue a b)=ap V (join12 a b):=
 ap_compose plane V (jglue a b) @ ap (ap V) (jbeta a b).
Definition extension_edge (u:Q->Q)(a:A)(b:B0):
 concat_Ap (X.equator@{Set Set Set Set Set Set j} A B0 C u) (jglue a b)=equiv_p1_1q
  (leg (X.extend@{Set Set Set Set Set Set j} A B0 C u) a b @ trijoin_rec_beta_join12@{Set Set Set Set Set j Set} (X.datum A B0 C u) a b).
Proof. unfold X.equator. lazymatch goal with
 |- concat_Ap (fun z=>Join_ind_FFlFr ?i ?j ?g ?l ?r ?h z) _ = _ =>
 refine (single i j g l r h a b @ _) end.
rewrite (append_mark (X.extend@{Set Set Set Set Set Set j} A B0 C u) (jbeta a b) (trijoin_rec_beta_join12@{Set Set Set Set Set j Set} (X.datum A B0 C u) a b)),middle. apply ap. unfold leg. first [apply concat_p_pp|apply concat_pp_p].
Defined.
Local Opaque Join_rec_beta_jglue trijoin_rec_beta_join12 functor_join_beta_jglue ap_compose ap_idmap.
Local Opaque equiv_p1_1q concat_Ap.
Local Opaque E.rec_marks E.nested E.cone_beta E.mark12 join123.
Section Source.
Context (f:A->A)(g:B0->B0).
Let u:=functor_join@{Set Set Set Set Set Set j} f g.
Let F:=functor_join@{Set Set Set Set Set Set j} f (functor_join@{Set Set Set Set Set Set j} g (idmap:C->C)).
Let ext:=X.extend@{Set Set Set Set Set Set j} A B0 C u.
Let source:=E.endpoint@{Set Set Set Set Set Set Set Set Set j Set Set Set Set j Set Set j Set Set j} A B0 C f g.
Let beta (a:A)(b:B0):ap F (join12 a b)=join12 (f a) (g b):=
 functor_join_beta_jglue@{Set Set Set Set Set Set j} f (functor_join@{Set Set Set Set Set Set j} g idmap) a (joinl b).
Definition cross (z:Q):F (plane z)=plane (u z):=
 Join_ind_FlFr (F o plane) (plane o u) (fun _=>1) (fun _=>1)
  (fun a b=>equiv_p1_1q ((leg F a b @ beta a b) @ (E.mark12@{Set Set Set Set Set Set Set Set Set j} A B0 C f g a b)^)) z.
Local Definition source_index (a:A)(b:B0):=
 preindex plane source (jglue a b) (jbeta a b).
Local Definition source_edge (a:A)(b:B0):
 concat_Ap (fun z=>source (plane z)) (jglue a b)=equiv_p1_1q
   ((leg ext a b @ (trijoin_rec_beta_join12@{Set Set Set Set Set j Set} (X.datum A B0 C u) a b @
     (E.mark12@{Set Set Set Set Set Set Set Set Set j} A B0 C f g a b @ (beta a b)^))) @ (leg F a b)^).
Proof.
 rewrite (source_index a b). rewrite (E.equator_beta@{Set Set Set Set Set Set Set Set Set j Set Set Set Set j Set Set j Set Set j} A B0 C f g a b). exact (units (leg ext a b)
  (trijoin_rec_beta_join12@{Set Set Set Set Set j Set} (X.datum A B0 C u) a b @ (E.mark12@{Set Set Set Set Set Set Set Set Set j} A B0 C f g a b @ (beta a b)^))
  (leg F a b)).
Defined.
Local Definition cross_edge (a:A)(b:B0):
 concat_Ap cross (jglue a b)=equiv_p1_1q ((leg F a b @ beta a b) @ (E.mark12@{Set Set Set Set Set Set Set Set Set j} A B0 C f g a b)^):=
 J.beta_pair (F o plane) (plane o u) (fun _=>1) (fun _=>1) (fun a b=>equiv_p1_1q ((leg F a b @ beta a b) @ (E.mark12@{Set Set Set Set Set Set Set Set Set j} A B0 C f g a b)^)) a b.
Local Definition source_sum (a:A)(b:B0):
 concat_Ap (fun z=>source (plane z) @ cross z) (jglue a b)=concat_Ap (X.equator@{Set Set Set Set Set Set j} A B0 C u) (jglue a b).
Proof.
 refine (J.vertical (fun z=>source (plane z)) cross (jglue a b) @ _).
 refine (add _ _ (source_edge a b) (cross_edge a b) @ _).
 refine (ap equiv_p1_1q (cancel_in _ _ _ _ _) @ (extension_edge u a b)^).
Defined.
Definition incoming (z:Q):source (plane z) @ cross z=X.equator@{Set Set Set Set Set Set j} A B0 C u z.
Proof.
 revert z. snapply Join_ind; try reflexivity. intros a b.
 exact (same (fun z=>source (plane z) @ cross z) (X.equator@{Set Set Set Set Set Set j} A B0 C u) (jglue a b) 1 1
   (zeros _ _ (source_sum a b))).
Defined.
End Source.
Let unit (y:Y):=E.unit_endpoint@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set j Set Set j} A B0 C y.
Let ext0:=X.extend@{Set Set Set Set Set Set j} A B0 C idmap.
Local Definition unit_edge (a:A)(b:B0):
 concat_Ap (fun z=>unit (plane z)) (jglue a b)=concat_Ap (X.equator@{Set Set Set Set Set Set j} A B0 C idmap) (jglue a b).
Proof.
 pose (k:=trijoin_rec_beta_join12@{Set Set Set Set Set j Set} (X.datum A B0 C idmap) a b).
 refine (preindex plane unit (jglue a b) (jbeta a b) @ _).
 refine (combine (leg ext0 a b) (k @ (E.unit_mark@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set} A B0 C a b @ (ap_idmap (join12 a b))^))
     (leg idmap a b) (concat_Ap unit (join12 a b)) (E.unit_equator_beta@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set j Set Set j} A B0 C a b) @ _).
 refine (_ @ (extension_edge idmap a b)^). apply ap.
 rewrite (unit_leg plane (jglue a b) (jbeta a b)). apply cancel_unit.
Defined.
Definition outgoing (z:Q):unit (plane z)=X.equator@{Set Set Set Set Set Set j} A B0 C idmap z.
Proof.
 revert z. snapply Join_ind; try reflexivity. intros a b.
 exact (same (fun z=>unit (plane z)) (X.equator@{Set Set Set Set Set Set j} A B0 C idmap) (jglue a b) 1 1
   (zeros _ _ (unit_edge a b))).
Defined.
End Plane.
End CDTransverseSignedFrame.
