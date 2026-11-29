From HoTT Require Import Basics Types Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Homotopy Require Import HSpace.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane FiniteOrbitDelooping BundleConnectivity CoverSpan.
Require QuaternionicMaximalTorus SuspendedComplexHopf CDProjectiveCover CDProjectedProduct HopfStage.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDProjectiveCriterion.
Module G:=QuaternionicMaximalTorus.QuaternionicMaximalTorus.
Module S:=SuspendedComplexHopf.SuspendedComplexHopf.
Local Notation A := (psphere@{Set} 3).
Local Notation m := (@hspace_op A HopfStage.sphere3_hspace).

Local Definition invert_boundary@{ub up +} {B:pType@{ub}} (P:pFam@{ub up} B) (c:Contr (sig P))
  (basis:[P (point B),dpoint P] <~>* A) (x:A) :
  (G.transport_equivalence P c (point B))^-1 (basis^-1* x) =
    (basis o*E loops_of_contractible_bundle P c)^-1* x.
Proof.
  apply (equiv_inj (pointed_equiv_equiv (basis o*E loops_of_contractible_bundle P c))).
  refine (ap basis (eisretr (G.transport_equivalence P c (point B)) _) @ _).
  exact (eisretr (pointed_equiv_equiv basis) x @
    (eisretr (pointed_equiv_equiv (basis o*E loops_of_contractible_bundle P c)) x)^).
Defined.
Local Definition repack@{u v +} {X:Type@{u}}{Y:X->Type@{v}}(z:sig Y):(z.1;z.2)=z.
Proof. destruct z. reflexivity. Defined.
Section Orbit.
Universe u v. Constraint Set < u. Constraint u < v.
Local Notation RP := real_projective_plane@{u Set Set Set Set Set Set Set Set Set Set}.
Context `{Univalence} {X Y Z W:Type@{u}} (f:X->Y) (g:X->Z)
  (tf:IsTruncMap 1 f) (tg:IsTruncMap 1 g)
  (l:Pushout@{u u u u} f g->RP) (r:Pushout f g->W)
  (ly:IsTruncMap 1 (l o pushl)) (lz:IsTruncMap 1 (l o pushr))
  (ry:IsTruncMap 1 (r o pushl)) (rz:IsTruncMap 1 (r o pushr))
  (ct:Contr (Pushout l r)).
Let d:=@orbit_diagram_delooping@{u v v Set u v Set Set Set Set Set Set u Set Set Set Set Set Set Set u Set u Set}
  H X Y Z W f g tf tg l r ly lz ry rz ct.
Let B:=d.1.
Let e:A <~>* loops B := (snd d.2)^-1*.
Let t:Tr 2 RP->B:=pushl.
Let k0:=@tr 2 RP (point RP).
Let P:=ltac:(let op:=eval cbv beta iota zeta delta [d orbit_diagram_delooping snd proj2] in (snd d.2) in
  lazymatch op with _ o*E (@loops_of_contractible_bundle _ ?P ?c) =>exact P end).
Let ctP:Contr (sig P):=ltac:(let op:=eval cbv beta iota zeta delta [d orbit_diagram_delooping snd proj2] in (snd d.2) in
  lazymatch op with _ o*E (@loops_of_contractible_bundle _ ?P ?c) =>exact c end).
Let orig:=ltac:(let op:=eval cbv beta iota zeta delta [d orbit_diagram_delooping snd proj2] in (snd d.2) in
  lazymatch op with ?basis o*E _ =>exact basis end).
Let coordinate (x:A):cover2_family RP k0:=orig^-1* x.
Let proj (x:A):RP:=(coordinate x).1.
Let projection_beta (x:A):proj x=G.double_cover (S.eta x).
Proof. reflexivity. Defined.
Local Opaque projective_plane_connected_cover.
Let read_at (k:Tr 2 RP)(y:cover2_family RP k):point B=t k:=
  (G.transport_equivalence P ctP (t k))^-1 y.
Let cursor (y:RP):point B=t (tr y):=read_at (tr y) (y;1).
Local Definition read_paths (y:RP) (k:Tr 2 RP) (s:tr y=k) :
  cursor y @ ap t s=read_at k (y;s).
Proof. destruct s. apply concat_p1. Defined.
Local Definition calibration (x:A) :
  (cursor (proj x) @ ap t (coordinate x).2) @ 1=e x.
Proof.
  refine (concat_p1 _ @ read_paths _ _ _ @ _).
  exact (ap (read_at k0) (repack (coordinate x)) @ invert_boundary P ctP orig x).
Defined.

(** A family of ordinary maps of the projective plane suffices. *)
Definition from_projected_product (L:A->RP->RP)
  (h:forall a x,L a (G.double_cover (S.eta x))=G.double_cover (S.eta (m a x))) :
  forall a x,e(m a x)=e a @ e x.
Proof.
  refine (CDProjectedProduct.CDProjectedProduct.agreement t proj k0
    (fun x => (coordinate x).2) 1 cursor e calibration L _ _).
  - intros a x. exact (ap (L a) (projection_beta x) @ h a x @ (projection_beta _)^).
  - intros F x.
    refine (ap F (projection_beta x) @ _ @ (ap F (projection_beta (point A)))^).
    exact (CDProjectiveCover.CDProjectiveCover.projective_hopf_null F x
      @ (CDProjectiveCover.CDProjectiveCover.projective_hopf_null F (point A))^).
Defined.

Let model : RP <~> {k:Tr 2 RP & point B=t k} :=
  equiv_functor_sigma_id (fun k=>(G.transport_equivalence P ctP (t k))^-1%equiv)
  oE equiv_fibration_replacement (@tr 2 RP).
Local Definition coordinate_path (x:A) : model (proj x)=(k0;e x).
Proof.
  refine (path_sigma (fun w=>point B=t w) (model (proj x)) (k0;e x) (coordinate x).2 _).
  change (transport (fun w=>point B=t w) (coordinate x).2 (cursor (proj x))=e x).
  rewrite transport_paths_Fr. exact ((concat_p1 _)^ @ calibration x).
Defined.
Let translate (a:A) (z:{k:Tr 2 RP & point B=t k}) :
  {k:Tr 2 RP & point B=t k} := (z.1;e a @ z.2).
Definition projective_translation (a:A)(y:RP) : RP := model^-1 (translate a (model y)).
Definition translation_north (a:A) :
  projective_translation a (G.double_cover (point (psphere 2)))=G.double_cover (S.eta a).
Proof.
  refine (ap (projective_translation a o G.double_cover) (point_eq S.eta)^ @ _).
  refine (ap (projective_translation a) (projection_beta (point A))^ @ _ @ projection_beta a).
  apply (equiv_inj model).
  refine (eisretr model _ @ ap (translate a) (coordinate_path (point A)) @ _ @ (coordinate_path a)^).
  exact (ap (fun p:point B=t k0=>(k0;p)) (whiskerL (e a) (point_eq e) @ concat_p1 (e a))).
Defined.
Definition translation_projects (h:forall a x,e(m a x)=e a @ e x) (a x:A) :
  projective_translation a (G.double_cover (S.eta x))=G.double_cover (S.eta (m a x)).
Proof.
  refine (ap (projective_translation a) (projection_beta x)^ @ _ @ projection_beta _).
  apply (equiv_inj model).
  refine (eisretr model _ @ ap (translate a) (coordinate_path x) @ _ @ (coordinate_path _)^).
  exact (ap (fun p:point B=t k0=>(k0;p)) (h a x)^).
Defined.
Definition criterion :
  ({L:A->RP->RP & forall a x,L a (G.double_cover (S.eta x))=G.double_cover (S.eta (m a x))}
    <-> (forall a x,e(m a x)=e a @ e x)).
Proof.
  split.
  - intros [L h]. exact (from_projected_product L h).
  - intro h. exact (projective_translation;translation_projects h).
Defined.
End Orbit.
End CDProjectiveCriterion.
