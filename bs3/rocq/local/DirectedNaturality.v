From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
Require Import PolygonSemicircles.
Local Open Scope path_scope.

(** The relabeling square for the directed polygon commutes on its whole
    realization, with the specified constant homotopy at every node. *)
Section Directed.
Context `{Univalence} {V E D:Type} `{IsHSet V,IsHSet E} (v:D->V)(e:D->E)
  (outgoing:V + E <~> D) (corner:forall x,v (outgoing (inl x))=x)
  (mid:forall y,e (outgoing (inr y))=y).
Local Notation n := (polygon_next v e outgoing).
Local Notation chart := (directed_incidence_chart v e outgoing corner mid).
Local Notation src := (fun d:D=>@inl V E (v d)).
Local Notation dst := (fun d:D=>@inr V E (e d)).
Definition relabel_directed {V' E' D':Type} (rv:V<~>V') (re:E<~>E') (rd:D<~>D') :
  forall (v':D'->V') (e':D'->E') (out':V' + E' <~> D')
    (c':forall x,v'(out'(inl x))=x) (m':forall y,e'(out'(inr y))=y)
    (h:V + E->V' + E') (hv:forall x,h(inl x)=inl(rv x)) (he:forall y,h(inr y)=inr(re y))
    (vv:rv o v == v' o rd) (ee:re o e == e' o rd) (oo:rd o outgoing == out' o h)
    (ns:h o n == polygon_next v' e' out' o h)
    (gs:h o src == (fun d=>inl(v' d)) o rd)
    (gt:h o dst == (fun d=>inr(e' d)) o rd),
  let cd := functor_coeq (f:=idmap) (g:=n) (f':=idmap) h h (fun _=>1) ns in
  let cg := functor_coeq (f:=src) (g:=dst) rd h gs gt in
  let chart' := directed_incidence_chart v' e' out' c' m' in
  {k : chart' o cd == cg o chart & forall x,k (coeq x)=1}.
Proof.
  induction V',rv using equiv_induction. induction E',re using equiv_induction.
  induction D',rd using equiv_induction.
  intros v' e' out' c' m' h hv he vv ee oo ns gs gt.
  assert (ph:idmap=h).
  { apply path_forall. intros [x|y]; [exact (hv x)^|exact (he y)^]. } destruct ph.
  pose proof (path_forall v v' vv) as pv. destruct pv.
  pose proof (path_forall e e' ee) as pe. destruct pe.
  assert (po:outgoing=out') by (apply path_equiv,path_forall; exact oo). destruct po.
  destruct (path_ishprop corner c'), (path_ishprop mid m').
  assert (ps:ns=(fun x=>idpath (n x))) by apply path_ishprop. destruct ps^.
  assert (pl:gs=(fun x=>idpath (src x))) by apply path_ishprop. destruct pl^.
  assert (pr:gt=(fun x=>idpath (dst x))) by apply path_ishprop. destruct pr^.
  exists (fun z=>ap chart (functor_coeq_idmap z) @ (functor_coeq_idmap (chart z))^).
  intros x. reflexivity.
Defined.
End Directed.
