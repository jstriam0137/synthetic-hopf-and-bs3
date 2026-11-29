From HoTT Require Import Basics Types Pointed Cubical.PathSquare.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres.
From Octonionic Require Import BRDiamond BRDiamondNaturality.
Require CDRelativeSquareMap CDCanonicalPanel CDBRLongitudeHemisphere CDBRMarkedRestriction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerDiskPanel.
Module M:=CDRelativeSquareMap.CDRelativeSquareMap.
Module Cn:=CDCanonicalPanel.CDCanonicalPanel.
Module B:=CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.
Local Notation I:=(Susp@{Set} Unit).
Local Notation C:=(Sphere@{Set} 1).
Section Mark.
Context {A X:Type}{x y:X}(p:A->x=y).
Definition reb {a b c d a' b' c' d'}(u:a=a')(v:b=b')(w:c=c')(s:d=d')
    (t:PathSquare (p a) (p b)^ (p c) (p d)^) :=
  sq_GGGG (ap p u) (ap (fun i=>(p i)^) v) (ap p w) (ap (fun i=>(p i)^) s) t.
Local Definition cv {a b a' b'}(u:a=a')(v:b=b'):
  reb u v u v (sq_path (idpath (p a @ (p b)^)))=sq_path 1.
Proof. destruct u,v. reflexivity. Defined.
Local Definition cc {a b a' b'}(u:a=a')(v:b=b'):
  reb u v v u (sq_path (concat_pV (p a) @ (concat_pV (p b))^))=
  sq_path (concat_pV _ @ (concat_pV _)^).
Proof. destruct u,v. reflexivity. Defined.
Definition nv {a b a' b'} {z:PathSquare (p a) (p b)^ (p a) (p b)^}(cap:z=sq_path 1)
  (u:a=a')(v w:b=b')(h:v=w):reb u v u w z=sq_path 1.
Proof. destruct cap^. destruct h^. apply cv. Defined.
Definition nh {a b a' b'} {z:PathSquare (p a) (p b)^ (p b) (p a)^}
  (cap:z=sq_path (concat_pV _ @ (concat_pV _)^)) (u:a=a')(v w:b=b')(s:a=a')(h:v=w)(i:s=u):
  reb u v w s z=sq_path (concat_pV _ @ (concat_pV _)^).
Proof. destruct cap^. destruct h^,i^. apply cc. Defined.
Local Definition nv_one {a b}{z:PathSquare (p a) (p b)^ (p a) (p b)^} (cap:z=sq_path 1):
  nv cap 1 1 1 1=cap.
Proof. revert z cap. refine (paths_ind_r _ _ _). reflexivity. Defined.
Local Definition nh_one {a b}{z:PathSquare (p a) (p b)^ (p b) (p a)^}
  (cap:z=sq_path (concat_pV _ @ (concat_pV _)^)):
  nh cap 1 1 1 1 1 1=cap.
Proof. revert z cap. refine (paths_ind_r _ _ _). reflexivity. Defined.
End Mark.
Section Natural.
Context {A B X Y:Type}{x y:X}(f:X->Y)(c:A->B)(p:A->x=y)(q:B->f x=f y)
  (e:forall a,ap f (p a)=q(c a)).
Definition push {a b l d a' b' l' d':A}{out:B}
  (u:a=a')(v:b=b')(w:l=l')(s:d=d')(t:c d'=out)
  (z:PathSquare (p a) (p b)^ (p l) (p d)^):
  map_oriented_square f (e a') (e b') (e l') (e d' @ ap q t) (reb p u v w s z)=
    reb q (ap c u) (ap c v) (ap c w) (ap c s @ t)
      (map_oriented_square f (e a) (e b) (e l) (e d) z).
Proof. destruct u,v,w,s,t. rewrite concat_p1. reflexivity. Defined.
Local Definition vc (a b:A):
  map_oriented_square f (e a) (e b) (e a) (e b @ 1) (sq_path 1)=sq_path 1.
Proof. rewrite concat_p1. exact (map_vertical_cap f (e a) (e b)). Defined.
Local Definition hc (a b:A):
  map_oriented_square f (e a) (e b) (e b) (e a @ 1) (sq_path (concat_pV _ @ (concat_pV _)^))=
    sq_path (concat_pV _ @ (concat_pV _)^).
Proof. rewrite concat_p1. exact (map_horizontal_cap f (e a) (e b)). Defined.
Definition push_v `{IsTrunc 1 B} {a b a' b':A} (u:a=a')(v r:b=b')(h:v=r)
  (z:PathSquare (p a) (p b)^ (p a) (p b)^)(cap:z=sq_path 1)
  (g:ap c v=ap c r @ 1):
  push u v u r 1 z @ nv q (ap (map_oriented_square f (e a) (e b) (e a) (e b)) cap @
    map_vertical_cap f (e a) (e b)) (ap c u) (ap c v) (ap c r @ 1) g =
  ap (map_oriented_square f (e a') (e b') (e a') (e b' @ 1)) (nv p cap u v r h) @ vc a' b'.
Proof.
  revert z cap. refine (paths_ind_r _ _ _). revert v h g. refine (paths_ind_r _ _ _).
  intro g. destruct u,r. rewrite (path_ishprop g 1). rewrite nv_one.
  unfold push,vc. cbn beta iota. rewrite concat_1p.
  cbn [ap inverse concat reb sq_GGGG].
  generalize (concat_p1 (e b)). generalize (e b @ 1). refine (paths_ind_r _ _ _).
  exact (concat_1p _ @ concat_1p _).
Defined.
Definition push_h `{IsTrunc 1 B} {a b a' b':A}(u s:a=a')(v r:b=b')(h:v=r)(i:s=u)
  (z:PathSquare (p a) (p b)^ (p b) (p a)^)(cap:z=sq_path (concat_pV _ @ (concat_pV _)^))
  (g:ap c v=ap c r)(j:ap c s @ 1=ap c u):
  push u v r s 1 z @ nh q (ap (map_oriented_square f (e a) (e b) (e b) (e a)) cap @
    map_horizontal_cap f (e a) (e b)) (ap c u) (ap c v) (ap c r) (ap c s @ 1) g j =
  ap (map_oriented_square f (e a') (e b') (e b') (e a' @ 1)) (nh p cap u v r s h i) @ hc a' b'.
Proof.
  revert z cap. refine (paths_ind_r _ _ _). revert v h g. refine (paths_ind_r _ _ _). intro g.
  revert s i j. refine (paths_ind_r _ _ _). intro j. destruct u,r.
  rewrite (path_ishprop g 1),(path_ishprop j 1),nh_one.
  unfold push,hc. cbn beta iota. rewrite concat_1p. cbn [ap inverse concat reb sq_GGGG].
  generalize (concat_p1 (e a)). generalize (e a @ 1). refine (paths_ind_r _ _ _).
  exact (concat_1p _ @ concat_1p _).
Defined.
End Natural.
Section Panel.
Context `{Univalence} (k:Sphere@{Set} 0).
Let ch:I->C:=chamber_inclusion k.
Let on_disk:=Join_rec (fun _:I=>@North I) (fun _:I=>@South I) (fun (_ j:I)=>merid j).
Let f:=functor_susp ch.
Let raw (uv:I*I):=merid (snd uv).
Let e (x:I):ap f (merid x)=merid (ch x):=functor_susp_beta_merid ch x.
Let r (x y:I):ap on_disk (jglue x y)=merid y:=Join_rec_beta_jglue _ _ _ x y.
Let source:=M.at_edges on_disk raw (fun uv=>r (fst uv) (snd uv)).
Let ell (uv:I*I):=merid (ch (snd uv)).
Let L:M.edges:=((fun _:I=>@North C,fun _:I=>@South C);ell).
Let mraw i:=map_oriented_square f (e North) (e i) (e i) (e North).
Let mapped:M.panels L:= M.act mraw (map_vertical_cap f (e North) (e North))
  (map_horizontal_cap f (e North) (e South)) source.
Let composed (x y:I):ap (f o on_disk) (jglue x y)=ell (x,y):=
  ap_compose on_disk f _ @ ap (ap f) (r x y) @ e y.
Let mids:=M.at_edges (f o on_disk) ell (fun uv=>composed (fst uv) (snd uv)).
Let trans:mapped=mids.
Proof.
  refine (M.fixed_path mapped mids (fun i=>M.compose on_disk f
    (r South North) (r i i) (r South i) (r i North) (e North) (e i) (e i) (e North)
    (br_diamond Unit i)) _ _).
  - exact (M.compose_vertical on_disk f (r South North) (r North North) (e North) (e North)).
  - exact (M.compose_horizontal on_disk f (r South North) (r South South) (e North) (e South)).
Defined.
Let standard:=Join_rec (fun _:I=>@North C) (fun _:I=>@South C) (fun i j=>ell (i,j)).
Let beta (uv:I*I):ap standard (jglue (fst uv) (snd uv))=ell uv:=
  Join_rec_beta_jglue _ _ (fun i j=>ell (i,j)) (fst uv) (snd uv).
Definition raw_image:mapped=M.at_edges standard ell beta.
Proof.
  refine (trans @ (M.compute (f o on_disk) ell (fun uv=>composed (fst uv) (snd uv)))^ @ _).
  exact (M.unique L _ _ @ M.compute standard ell beta).
Defined.
Let between (i j:I):i=j:=path_contr i j.
Let rev:=susp_neg Unit.
Let filled (i:I):Cn.square i:=reb (@merid I) 1 (between i South) 1
  (between North (rev i)) (source.1 i).
Let n0:filled North=Cn.north:=nv (@merid I) (fst source.2) 1
  (between North South) (between North (rev North)) 1.
Let ss:between South South=1:=path_ishprop _ _.
Let nn:between North North=1:=path_ishprop _ _.
Let s0:filled South=Cn.south:=nh (@merid I) (snd source.2) 1 (between South South) 1
  (between North (rev South)) ss nn.
Definition disk:Cn.disk:=(filled;(n0,s0)).
Local Instance trunc_circle:IsTrunc 1 C:=B.circle_type.
Let chart:=B.hemisphere_chart k.
Definition marked_image:Cn.send_panel k disk=B.normalize k chart mapped.
Proof.
  refine (M.fixed_path (Cn.send_panel k disk) (B.normalize k chart mapped)
    (fun i=>push f ch (@merid I) (@merid C) e 1 (between i South) 1 (between North (rev i))
      (susp_neg_natural (fun _:Unit=>k) i)^ (source.1 i)) _ _).
  - exact (push_v f ch (@merid I) (@merid C) e 1 (between North South) (between North (rev North))
      1 (source.1 North) (fst source.2) (fst (snd chart.2))).
  - exact (push_h f ch (@merid I) (@merid C) e 1 (between North (rev South))
      (between South South) 1 ss nn (source.1 South) (snd source.2)
      (snd (snd chart.2)) (fst chart.2)).
Defined.
Definition hemisphere_disk : {d:Cn.disk & B.panel k chart=Cn.send_panel k d} :=
  (disk;(marked_image @ ap (B.normalize k chart) raw_image)^).
Definition marked_disk : {d:Cn.disk &
    (fun i:I=>B.marked (chamber_inclusion k i);(B.marked_north,B.marked_south))=Cn.send_panel k d} :=
  (hemisphere_disk.1;CDBRMarkedRestriction.CDBRMarkedRestriction.marked_disk_restriction k @ hemisphere_disk.2).
End Panel.
End CDNormalizerDiskPanel.
