From HoTT Require Import Basics Types Truncations Colimits.Coeq.
From HoTT.Spaces Require Import Circle.
Require Import PolygonSemicircles PolygonTour.
Local Open Scope path_scope.

Definition polygon_collapse {D X:Type} {l r:D->X} (w:D->base=base) :
  Coeq l r -> Circle := Coeq_rec Circle (fun _=>base) w.
Local Definition weight_reindex {D X D' X':Type} {l r:D->X} {l' r':D'->X'}
  (h:D->D') (k:X->X') (p:k o l == l' o h) (q:k o r == r' o h) (w:D'->base=base) :
  polygon_collapse w o functor_coeq h k p q == polygon_collapse (w o h).
Proof.
  snapply Coeq_ind. 1: intro z; reflexivity. intro z.
  rewrite (transport_paths_FlFr (f:=polygon_collapse w o functor_coeq h k p q)
    (g:=polygon_collapse (w o h)) (cglue z)), concat_p1. apply moveR_Vp. rewrite concat_p1. symmetry.
  rewrite (ap_compose (functor_coeq h k p q) (polygon_collapse w)), functor_coeq_beta_cglue, !ap_pp, ap_V.
  rewrite <- (ap_compose coeq (polygon_collapse w) (p z)).
  rewrite (ap_V (polygon_collapse w) (ap coeq (q z))).
  rewrite <- (ap_compose coeq (polygon_collapse w) (q z)).
  change (ap (const base) (p z) @ ap (@polygon_collapse _ _ l' r' w) (cglue (h z)) @ (ap (const base) (q z))^
    = ap (@polygon_collapse _ _ l r (w o h)) (cglue z)).
  unfold const. rewrite (ap_const (p z) base), (ap_const (q z) base). unfold polygon_collapse. rewrite !Coeq_rec_beta_cglue. hott_simpl.
Defined.

Section Reverse.
Context {V E X:Type} (l r:V->X) (l' r':E->X).
Local Notation L := (PolygonSemicircles.L l l').
Local Notation R := (PolygonSemicircles.R r r').
Local Notation LL := (PolygonSemicircles.L' l r').
Local Notation RR := (PolygonSemicircles.R' r l').
Definition reverse_weight (w:V + E->base=base) (z:V + E) :=
  match z with inl x => w (inl x) | inr y => (w (inr y))^ end.
Local Definition weight_reverse (w:V + E->base=base) :
  @polygon_collapse _ _ L R w o (polygon_reverse_edges l r l' r')^-1 ==
  @polygon_collapse _ _ LL RR (reverse_weight w).
Proof.
  snapply Coeq_ind. 1: intro z; reflexivity. intro z.
  rewrite (transport_paths_FlFr (f:=polygon_collapse w o (polygon_reverse_edges l r l' r')^-1)
    (g:=polygon_collapse (reverse_weight w)) (cglue z)), concat_p1.
  apply moveR_Vp. rewrite concat_p1. symmetry.
  rewrite (ap_compose (polygon_reverse_edges l r l' r')^-1 (polygon_collapse w)).
  change (ap (@polygon_collapse _ _ L R w) (ap (Coeq_rec (Coeq L R) coeq (PolygonSemicircles.bw l r l' r')) (cglue z)) =
    ap (@polygon_collapse _ _ LL RR (reverse_weight w)) (cglue z)).
  rewrite Coeq_rec_beta_cglue. destruct z as [x|y].
  - change (ap (@polygon_collapse _ _ L R w) (cglue (inl x)) =
      ap (@polygon_collapse _ _ LL RR (reverse_weight w)) (cglue (inl x))).
    unfold polygon_collapse. rewrite !Coeq_rec_beta_cglue. reflexivity.
  - change (ap (@polygon_collapse _ _ L R w) (cglue (inr y))^ =
      ap (@polygon_collapse _ _ LL RR (reverse_weight w)) (cglue (inr y))).
    rewrite ap_V. unfold polygon_collapse. rewrite !Coeq_rec_beta_cglue. reflexivity.
Defined.
End Reverse.

Section Directed.
Context {V E D:Type} (v:D->V) (e:D->E) (out:V + E <~> D)
  (c:forall x,v (out (inl x))=x) (m:forall y,e (out (inr y))=y).
Local Notation chart := (directed_incidence_chart v e out c m).
Local Notation next := (polygon_next v e out).
Local Definition il (x:V) : V + E := inl (v (out (inl x))).
Local Definition ir (x:V) : V + E := inr (e (out (inl x))).
Local Definition jl (x:E) : V + E := inl (v (out (inr x))).
Local Definition jr (x:E) : V + E := inr (e (out (inr x))).
Local Definition on_out (w:D->base=base) :
  @polygon_collapse _ _ (fun d=>inl (v d)) (fun d=>inr (e d)) w o chart ==
  @polygon_collapse _ _ idmap next (reverse_weight (w o out)).
Proof.
  intro z. unfold directed_incidence_chart.
  refine (weight_reindex out idmap _ _ w _ @ _).
  refine (weight_reverse il ir jl jr (w o out) _ @ _).
  exact (weight_reindex idmap idmap _ _ (reverse_weight (w o out)) z).
Defined.
Definition directed_dart_weight (w:D->base=base) (z:V + E) :
  ap (polygon_collapse w o chart) (cglue z) = reverse_weight (w o out) z.
Proof.
  refine (ap_homotopic (on_out w) (cglue z) @ _).
  cbn [on_out weight_reindex weight_reverse].
  change (1 @ ap (@polygon_collapse _ _ idmap next (reverse_weight (w o out))) (cglue z) @ 1 = reverse_weight (w o out) z).
  exact (concat_p1 _ @ concat_1p _ @ Coeq_rec_beta_cglue (f:=idmap) (g:=next) Circle
    (fun _=>base) (reverse_weight (w o out)) z).
Defined.
End Directed.

Fixpoint polygon_weight_sum {X:Type} (next:X->X) (w:X->base=base) (n:nat) (x:X) : base=base :=
  match n with O => 1 | S k => w x @ polygon_weight_sum next w k (next x) end.
Fixpoint polygon_node_after {X:Type} (next:X->X) (n:nat) (x:X) : X :=
  match n with O=>x | S k=>polygon_node_after next k (next x) end.
Fixpoint polygon_vertex_walk {X:Type} (next:X->X) (n:nat) (x:X) :
  @coeq _ _ idmap next x = coeq (polygon_node_after next n x) :=
  match n with O=>1 | S k=>cglue x @ polygon_vertex_walk next k (next x) end.
Fixpoint polygon_vertex_end {X:Type} (next:X->X) (n:nat) (x:X) :
  polygon_advance next n (coeq x)=coeq (polygon_node_after next n x) :=
  match n with O=>1 | S k=>polygon_vertex_end next k (next x) end.
Definition polygon_vertex_walk_computes {X:Type} (next:X->X) (n:nat) (x:X) :
  polygon_walk next n (coeq x) @ polygon_vertex_end next n x = polygon_vertex_walk next n x.
Proof.
  revert x. induction n as [|n IH]. 1: reflexivity. intro x.
  exact (concat_pp_p _ _ _ @ ap (concat (cglue x)) (IH (next x))).
Defined.
Definition directed_walk_weight {V E D:Type} (v:D->V) (e:D->E) (out:V + E <~> D)
  (c:forall x,v (out (inl x))=x) (m:forall y,e (out (inr y))=y) (w:D->base=base)
  (n:nat) (z:V + E) :
  let next := polygon_next v e out in
  let chart := directed_incidence_chart v e out c m in
  ap (polygon_collapse w o chart) (polygon_vertex_walk next n z)
  = polygon_weight_sum next (reverse_weight (w o out)) n z.
Proof.
  revert z. induction n as [|n IH]. 1: reflexivity. intro z.
  cbn [polygon_vertex_walk polygon_weight_sum]. rewrite ap_pp, (IH (polygon_next v e out z)).
  exact (ap (fun p => p @ _) (directed_dart_weight v e out c m w z)).
Defined.

Fixpoint polygon_doubles (n:nat) : nat :=
  match n with O=>O | S k=>S (S (polygon_doubles k)) end.
Fixpoint corners_avoid {V:Type} (next:V->V) (start:V) (k:nat) (x:V) : Type :=
  match k with O=>Unit | S n=>((x<>start)*corners_avoid next start n (next x))%type end.
Section Weights.
Context {V E D:Type} (v:D->V) (e:D->E) (bit:D->Bool)
  (out:V + E <~> D) (start:V) (decV:DecidablePaths V).
Local Notation next := (polygon_next v e out).
Definition after_side (x:V) := v (out (inr (e (out (inl x))))).
Definition vertex_weight (x:V) : base=base :=
  if @dec _ (@dec_paths _ decV x start) then loop else 1.
Definition dart_weight (d:D) : base=base := if bit d then vertex_weight (v d) else 1.
Local Notation weight := (reverse_weight (dart_weight o out)).
Local Definition hit : vertex_weight start=loop.
Proof. unfold vertex_weight. destruct (@dec _ (@dec_paths _ decV start start)); [reflexivity|contradiction (n 1)]. Defined.
Local Definition miss (x:V) (h:x<>start) : vertex_weight x=1.
Proof. unfold vertex_weight. destruct (@dec _ (@dec_paths _ decV x start)); [contradiction|reflexivity]. Defined.
Context (corner:forall x,v (out (inl x))=x).
Section Positive.
Context (at_corner:forall x,bit (out (inl x))=true) (at_side:forall y,bit (out (inr y))=false).
Local Definition positive_pair (k:nat) (x:V) :
  polygon_weight_sum next weight (S (S k)) (inl x) =
  vertex_weight x @ polygon_weight_sum next weight k (inl (after_side x)).
Proof.
  change ((if bit (out (inl x)) then vertex_weight (v (out (inl x))) else 1) @
    ((if bit (out (inr (e (out (inl x))))) then vertex_weight (after_side x) else 1)^ @
       polygon_weight_sum next weight k (inl (after_side x))) =
    vertex_weight x @ polygon_weight_sum next weight k (inl (after_side x))).
  rewrite at_corner, at_side, corner. hott_simpl.
Defined.
Local Definition positive_misses (k:nat) (x:V) (a:corners_avoid after_side start k x) :
  polygon_weight_sum next weight (polygon_doubles k) (inl x)=1.
Proof.
  revert x a. induction k as [|k IH]. 1: reflexivity. intros x [d h].
  exact (positive_pair _ x @ ap011 concat (miss x d) (IH (after_side x) h)).
Defined.
Definition positive_walk_count (k:nat) (a:corners_avoid after_side start k (after_side start)) :
  polygon_weight_sum next weight (polygon_doubles (S k)) (inl start)=loop.
Proof. rewrite (positive_pair _ start), hit, (positive_misses k _ a). apply concat_p1. Defined.
End Positive.
Section Negative.
Context (at_corner:forall x,bit (out (inl x))=false) (at_side:forall y,bit (out (inr y))=true).
Definition negative_walk_count (k:nat) (x:V) (a:corners_avoid after_side start k (after_side x)) :
  polygon_weight_sum next weight (polygon_doubles k) (inl x)=1.
Proof.
  revert x a. induction k as [|k IH]. 1: reflexivity. intros x [d h].
  change ((if bit (out (inl x)) then vertex_weight (v (out (inl x))) else 1) @
    ((if bit (out (inr (e (out (inl x))))) then vertex_weight (after_side x) else 1)^ @
       polygon_weight_sum next weight (polygon_doubles k) (inl (after_side x))) = 1).
  rewrite at_corner, at_side, (miss _ d), (IH (after_side x) h). reflexivity.
Defined.
End Negative.
End Weights.

Definition polygon_corrected_half {V E D:Type} (v:D->V) (e:D->E) (out:V + E <~> D)
    (c:forall x,v (out (inl x))=x) (m:forall y,e (out (inr y))=y)
    (n:nat) (x j:V + E) (p:polygon_node_after (polygon_next v e out) n x=j) :
    @coeq _ _ (fun d=>inl (v d)) (fun d=>inr (e d)) x=coeq j :=
  ap (directed_incidence_chart v e out c m) (polygon_vertex_walk (polygon_next v e out) n x) @ ap coeq p.
Definition corrected_half_weight {V E D:Type} (v:D->V) (e:D->E) (out:V + E <~> D)
    (c:forall x,v (out (inl x))=x) (m:forall y,e (out (inr y))=y) (w:D->base=base)
    (n:nat) (x j:V + E) (p:polygon_node_after (polygon_next v e out) n x=j) :
  ap (polygon_collapse w) (polygon_corrected_half v e out c m n x j p) =
  polygon_weight_sum (polygon_next v e out) (reverse_weight (w o out)) n x.
Proof.
  unfold polygon_corrected_half. rewrite ap_pp,
    <- (ap_compose (directed_incidence_chart v e out c m) (polygon_collapse w)),
    (directed_walk_weight v e out c m w n x), <- (ap_compose coeq (polygon_collapse w) p).
  rewrite (ap_const p base). apply concat_p1.
Defined.

Definition polygon_tour_counts `{Univalence} {D X:Type} {l r:D->X} (w:D->base=base)
  (circle:merely (Circle=Coeq l r :> Type)) (x j:X) (z:Coeq l r)
  (positive negative:coeq x=coeq j) (terminal:coeq j=z)
  (first:ap (polygon_collapse w) positive=loop) (second:ap (polygon_collapse w) negative=1) :
  IsEquiv (Circle_rec (Coeq l r) (coeq x) ((positive @ terminal) @ (negative @ terminal)^)).
Proof.
  refine (circle_tour_by_collapse circle (coeq x) _ (polygon_collapse w) 1 _).
  destruct terminal. rewrite !(concat_p1 positive), !(concat_p1 negative), ap_pp, ap_V, first, second. hott_simpl.
Defined.
