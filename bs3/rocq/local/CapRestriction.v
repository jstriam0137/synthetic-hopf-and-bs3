From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require CapGluing CapCellChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapRestriction.
Local Notation glued := CapGluing.CapGluing.glued.
Local Notation equator := CapGluing.CapGluing.equator.
Local Notation region := CapGluing.CapGluing.region.
Local Notation seam := CapGluing.CapGluing.from_region.
Local Notation cone := CapCellChart.CapCellChart.cone.
Local Notation cone_glue := CapCellChart.CapCellChart.cone_glue.
Section Relabel.
Context {S T Q R:Type} (A:S->Type)(a:forall s,Q->A s)(B:T->Type)(b:forall t,R->B t)
  (j:S->T)(k:Q->R)(phi:forall s,A s->B (j s))
  (w:forall s q,phi s (a s q)=b (j s) (k q)).
Local Definition read_right (u:sig A):glued B b := region B b (j u.1) (phi u.1 u.2).
Local Definition join_seam (sq:S*Q) :
 equator B b (k (snd sq))=read_right (fst sq;a (fst sq) (snd sq)) :=
  seam B b (j (fst sq)) (k (snd sq)) @ ap (region B b (j (fst sq))) (w (fst sq) (snd sq))^.
Definition diagram_map : glued A a->glued B b :=
  @Pushout_rec _ _ _ (@snd S Q) (CapGluing.CapGluing.edge1 A a) _ (equator B b o k) read_right join_seam.
Definition cone_natural :
  cone B b o diagram_map == functor_join j k o cone A a.
Proof.
  snapply Pushout_ind; [reflexivity|reflexivity|].
  intros [s q]. refine (@transport_paths_FlFr _ _ (cone B b o diagram_map) (functor_join j k o cone A a) _ _ _ _ @ _).
  apply moveR_Vp_p_inv, equiv_p1_1q.
  refine (ap_compose diagram_map (cone B b) (seam A a s q) @ ap (ap (cone B b))
     (@Pushout_rec_beta_pglue _ _ _ (@snd S Q) (CapGluing.CapGluing.edge1 A a) _ (equator B b o k) read_right join_seam (s,q)) @ _).
  pose (r:=w s q). pose (m:=region B b (j s)). unfold join_seam. cbn beta iota.
  refine (ap_pp (cone B b) (seam B b (j s) (k q)) (ap m r^) @ _).
  pose (h:=(ap_compose m (cone B b) r^)^ @ ap_const r^ (@joinl T R (j s))).
  refine ((cone_glue B b (j s) (k q) @@ h) @ concat_p1 _ @ _).
  refine (_ @ (ap_compose (cone A a) (functor_join j k) (seam A a s q))^).
  refine (_ @ (ap (ap (functor_join j k)) (cone_glue A a s q))^).
  exact ((ap (fun p=>p^) (functor_join_beta_jglue j k s q))^ @ (ap_V (functor_join j k) (jglue s q))^).
Defined.
End Relabel.

(** A face restriction is specified on its boundary graph. Equality
    of the two candidate restrictions is a proposition in a groupoid,
    so the compatibility of the radial paths is checked at one vertex. *)
Section Face.
Context `{Funext} {U V W:Type} (i:U->V) (out:V->W) `{IsTrunc 1 V}
  (small:Circle->U)(large:Circle->V)(inside:Circle->U)(outside:Circle->V)
  (boundary:forall z,i (small z)=large z)(at_center:forall z,i (inside z)=outside z)
  (radial:forall z,small z=inside z)(other:forall z,large z=outside z)
  (base_square:boundary base @ other base=ap i (radial base) @ at_center base).
Definition all_radials z : boundary z@other z=ap i (radial z)@at_center z.
Proof.
 revert z. snapply Circle_ind. 1:exact base_square. apply path_ishprop.
Defined.
Definition projected_radials z :
 ap out (boundary z) @ ap out (other z) =
    ap (out o i) (radial z) @ ap out (at_center z).
Proof.
  exact ((ap_pp out _ _)^ @ ap (ap out) (all_radials z) @ ap_pp out _ _
    @ whiskerR (ap_compose i out (radial z))^ _).
Defined.
End Face.
End CapRestriction.
