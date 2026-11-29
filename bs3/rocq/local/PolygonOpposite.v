From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
Require Import PolygonSemicircles PolygonAdvance DirectedNaturality.
Local Open Scope path_scope.

Section Opposite.
Context `{Univalence} {V E D:Type} `{IsHSet V,IsHSet E} (v:D->V) (e:D->E)
  (unique : forall a b, v a=v b -> e a=e b -> a=b)
  (outgoing:V + E <~> D) (corner:forall x,v (outgoing (inl x))=x)
  (mid:forall y,e (outgoing (inr y))=y).
Local Notation n := (polygon_next v e outgoing).
Local Notation chart := (directed_incidence_chart v e outgoing corner mid).
Context (rv:V<~>V) (re:E<~>E) (rd:D<~>D) (h:V + E -> V + E)
  (hv:forall x,h(inl x)=inl(rv x)) (he:forall y,h(inr y)=inr(re y))
  (vv:rv o v == v o rd) (ee:re o e == e o rd)
  (k:nat) (period:iterate n k == h).
Local Definition nc (x:V + E) : h (n x) = n (h x) :=
  (period (n x))^ @ commute n k x @ ap n (period x).
Local Definition outgoing_relabels : rd o outgoing == outgoing o h.
Proof.
  intros [x|y].
  - refine (_ @ ap outgoing (hv x)^). apply unique.
    + exact ((vv _)^ @ ap rv (corner x) @ (corner (rv x))^).
    + exact ((ee _)^ @ path_sum_inr V ((he _)^ @ nc (inl x) @ ap n (hv x))).
  - refine (_ @ ap outgoing (he y)^). apply unique.
    + exact ((vv _)^ @ path_sum_inl E ((hv _)^ @ nc (inr y) @ ap n (he y))).
    + exact ((ee _)^ @ ap re (mid y) @ (mid (re y))^).
Defined.
Local Notation src := (fun d:D=>@inl V E (v d)).
Local Notation dst := (fun d:D=>@inr V E (e d)).
Context (gs:h o src == src o rd) (gt:h o dst == dst o rd).
Local Notation rec := (functor_coeq rd h gs gt).
Local Definition live := realized_relabel n k h nc period.
Local Definition rel := relabel_directed v e outgoing corner mid rv re rd v e outgoing corner mid
    h hv he vv ee outgoing_relabels nc gs gt.

Definition directed_opposite (z:Coeq idmap n) : chart (polygon_advance n k z)=rec (chart z) :=
  ap chart (live.1 z) @ rel.1 z.
Definition directed_opposite_vertex (x:V + E) :
  directed_opposite (coeq x)=ap chart (vertex_path n k x) @ ap coeq (period x).
Proof.
  unfold directed_opposite. rewrite (rel.2 x), concat_p1, (live.2 x), ap_pp.
  apply whiskerL. exact (ap_compose coeq chart (period x))^.
Defined.
End Opposite.
