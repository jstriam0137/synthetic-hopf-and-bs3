From HoTT Require Import Basics Types Truncations.
Require Import FlagCells SignedFlags Hemisphere.
Require ColoredCaps.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapIncidenceLabels.
Section Incidence.
Context `{Funext} {I:Type} (L:I->Type).
Local Notation P := (signed_axis_presentation I L).
Definition edge_endpoints (x y:flag_edge P) :
  flag_src P x=flag_src P y -> flag_tgt P x=flag_tgt P y -> x=y.
Proof.
  destruct x as [[u j]|[[f m]|[f m]]], y as [[v k]|[[g n]|[g n]]].
  all: intros s t; cbn in s,t; try discriminate s; try discriminate t.
  - pose (p:=path_sum_inl _ (path_sum_inr _ t)). destruct p.
    apply (ap inl), (ap (exist _ u)), path_sigma_hprop. exact (ap pr1 (path_sum_inl _ s)).
  - apply (ap inr), (ap inl), path_prod'.
    + exact (path_sum_inr _ (path_sum_inr _ t)).
    + exact (ap pr1 (path_sum_inl _ (path_sum_inr _ s))).
  - apply (ap inr), (ap inr), path_prod'.
    + exact (path_sum_inr _ (path_sum_inr _ t)).
    + exact (ap pr1 (path_sum_inl _ s)).
Defined.
Definition triangle_edges (x y:flag_triangle P) :
  flag_last P x=flag_last P y -> flag_long P x=flag_long P y -> x=y.
Proof.
  destruct x as [u j], y as [v k]. intros l q.
  pose proof (path_sum_inl _ (path_sum_inr _ l)) as p. change (u=v) in p. destruct p.
  apply (ap (exist _ u)), path_sigma_hprop.
  exact (ap snd (path_sum_inr _ (path_sum_inr _ q))).
Defined.
End Incidence.

Local Definition commute {X:Type} (A B:X->Type) (f:forall i,A i->B i) {i j:X}
  (p:i=j) (u:A i) : f j (transport A p u)=transport B p (f i u).
Proof. destruct p. reflexivity. Defined.
Section Sorting.
Context `{Univalence} {I S:Type} `{IsHSet S} (L:I->Type).
Local Notation P := (signed_axis_presentation I L).
Context (hv:IsHSet (flag_vertex P)) (lab:flag_vertex P -> cap_label S)
  (edge:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e)))
  (face:forall t,meets_cap (lab (flag_src P (flag_first P t))) (lab (flag_tgt P (flag_first P t)))
                             (lab (flag_tgt P (flag_last P t)))).
Local Notation K := (ColoredCaps.ColoredCaps.sorted P lab edge face).
Local Notation p := (ColoredCaps.ColoredCaps.sorted_eq P hv lab edge face).
Local Notation vertices := (ColoredCaps.ColoredCaps.sorted_vertices P hv lab edge face). 
Local Notation elab := (ColoredCaps.ColoredCaps.elab P lab).
Local Notation read := (ColoredCaps.ColoredCaps.all_labels elab).
Definition sorted_edge (e:flag_edge K) : transport flag_edge p e = read e.
Proof.
  apply edge_endpoints.
  - refine (commute _ _ flag_src p e @ vertices.2 _ @ _).
    destruct e as [e|[s e]]; [reflexivity|].
    exact (ColoredCaps.ColoredCaps.erased_all lab s _ @ ColoredCaps.ColoredCaps.cl P lab s (inr e)).
  - refine (commute _ _ flag_tgt p e @ vertices.2 _ @ _).
    destruct e as [e|[s e]]; [reflexivity|].
    exact (ColoredCaps.ColoredCaps.erased_all lab s _ @ ColoredCaps.ColoredCaps.cr P lab edge s (inr e)).
Defined.
Definition sorted_triangle (z:flag_triangle K) : transport flag_triangle p z = z.2.1.
Proof.
  destruct z as [s t]. apply triangle_edges.
  - refine (commute _ _ flag_last p (s;t) @ sorted_edge _ @ _).
    exact (ColoredCaps.ColoredCaps.erased_all elab s _ @ ColoredCaps.ColoredCaps.eb P lab edge face s t).
  - refine (commute _ _ flag_long p (s;t) @ sorted_edge _ @ _).
    exact (ColoredCaps.ColoredCaps.erased_all elab s _ @ ColoredCaps.ColoredCaps.ec P lab edge face s t).
Defined.
End Sorting.
End CapIncidenceLabels.
