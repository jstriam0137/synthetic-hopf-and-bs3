From HoTT Require Import Basics Types HSet Truncations HFiber Colimits.GraphQuotient Colimits.Coeq.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags FanCollapse Hemisphere AxisCharts DiagonalCharts.

Local Open Scope path_scope.

(** Restricting a colored flag graph to the equator amounts to keeping
    precisely those rank edges whose two endpoints lie in the equator. *)
Section Restriction.
  Context `{Funext} {I S : Type} {L : I -> Type} `{IsHSet I, IsHSet S} `{forall i, IsHSet (L i)}.
  Local Notation P := (signed_axis_presentation I L).
  Context (c : flag_vertex P -> cap_label S).
  Local Notation V := (equator_nodes c).
  Local Instance vertices_set : IsHSet (flag_vertex P).
  Proof. unfold flag_vertex, signed_axis_presentation, SignedFlags.rv, SignedFlags.Vertex,
      SignedFlags.Edge, SignedFlags.Face. exact _. Defined.
  Local Definition colored_node (u : V) : colored c u.1 = inr u.
  Proof.
    destruct u as [u h]. unfold colored.
    assert (f : forall k (q:c u=k) (r:k=inr tt), Hemisphere.color_at c u k q = inr (u;q@r)).
    { intros [s|[]] q r.
      - contradiction (inl_ne_inr _ _ r).
      - exact (ap inr (path_sigma_hprop (u;q) (u;q@r) 1)). }
    refine (f _ 1 h @ _). apply (ap inr), path_sigma_hprop. reflexivity.
  Defined.
  Local Definition node_reflect (w : flag_vertex P) (u : V) : colored c w = inr u -> w=u.1.
  Proof.
    unfold colored. assert (f : forall k (q:c w=k), Hemisphere.color_at c w k q = inr u -> w=u.1).
    2: exact (f _ 1).
    intros [s|[]] q h.
    - contradiction (inl_ne_inr _ _ h).
    - exact (ap pr1 (path_sum_inr S h)).
  Defined.
  Definition filtered_edge := {e : flag_edge P & (c (flag_src P e)=inr tt) * (c (flag_tgt P e)=inr tt)}%type.
  Definition filtered_source (e : filtered_edge) : V := (flag_src P e.1; fst e.2).
  Definition filtered_target (e : filtered_edge) : V := (flag_tgt P e.1; snd e.2).
  Local Definition raw (u v : V) := {e : flag_edge P & (flag_src P e=u.1)*(flag_tgt P e=v.1)}%type.
  Local Definition raw_incidence u v : incidence c u v <~> raw u v.
  Proof.
    refine (equiv_functor_sigma_id (fun e => equiv_functor_prod' _ _)).
    all: apply equiv_iff_hprop; [apply node_reflect | ].
    - intro p. exact (ap (colored c) p @ colored_node u).
    - intro p. exact (ap (colored c) p @ colored_node v).
  Defined.
  Local Definition filtered_relation (u v : V) :=
    {e : filtered_edge & (filtered_source e=u)*(filtered_target e=v)}%type.
  Local Definition raw_to_filtered u v (e : raw u v) : filtered_relation u v.
  Proof.
    destruct e as [e [src dst]]. exists (e;(ap c src @ u.2, ap c dst @ v.2)).
    split; apply path_sigma_hprop; assumption.
  Defined.
  Local Definition filtered_to_raw u v (e : filtered_relation u v) : raw u v :=
    (e.1.1; (ap pr1 (fst e.2), ap pr1 (snd e.2))).
  Definition filtered_polygon : equator_graph c <~> Coeq filtered_source filtered_target.
  Proof.
    refine (equiv_functor_gq (equiv_idmap V) (incidence c) filtered_relation _).
    intros u v. refine (_ oE raw_incidence u v).
    refine (equiv_adjointify (raw_to_filtered u v) (filtered_to_raw u v) _ _).
    - intros [[e [p q]] [r s]]. apply path_sigma_hprop, path_sigma_hprop. reflexivity.
    - intros [e [r s]]. apply path_sigma_hprop. reflexivity.
  Defined.
End Restriction.

(** For a marked coordinate axis the uncolored nodes are precisely its
    four perpendicular signed vertices and the four choices of their
    incident planar edges. Each incidence joins one vertex to one edge. *)
Section CoordinateAxis.
  Context `{Funext} {I : Type} `{IsHSet I, DecidablePaths I}
    (L : I -> Type) `{forall j, IsHSet (L j)} (i : I).
  Local Notation P := (signed_axis_presentation I L).
  Local Notation c := (axis_color L i).
  Definition square_corners := {j : other_axis I i & L j.1}.
  Definition square_sides := forall j : other_axis I i, L j.1.
  Definition square_flags := (square_sides * other_axis I i)%type.
  Definition square_source (z : square_flags) : square_corners + square_sides := inl (snd z; fst z (snd z)).
  Definition square_target (z : square_flags) : square_corners + square_sides := inr (fst z).

  Local Definition on_corner (j : other_axis I i) (s : L j.1) : c (inl (j.1;s)) = inr tt.
  Proof. cbn [axis_color]. unfold AxisCharts.vertex_label. cbn. destruct (dec (j.1=i)) as [p|d].
    - contradiction (j.2 p).
    - reflexivity.
  Defined.
  Local Definition on_side (u : square_sides) : c (inr (inl (i;u))) = inr tt.
  Proof. cbn [axis_color]. unfold AxisCharts.edge_label. cbn. destruct (dec (i=i)) as [p|d].
    - reflexivity.
    - contradiction (d 1).
  Defined.
  Local Definition encode_node (x : square_corners+square_sides) : equator_nodes c :=
    match x with inl (j;s) => (inl (j.1;s);on_corner j s) | inr u => (inr (inl (i;u));on_side u) end.
  Local Definition decode_node (x : equator_nodes c) : square_corners+square_sides.
  Proof.
    destruct x as [[[j s]|[[m u]|f]] h].
    - cbn [axis_color] in h. unfold AxisCharts.vertex_label in h. cbn in h. destruct (dec (j=i)) as [p|d].
      + contradiction (inl_ne_inr _ _ h).
      + exact (inl ((j;d);s)).
    - cbn [axis_color] in h. unfold AxisCharts.edge_label in h. cbn in h. destruct (dec (i=m)) as [p|d].
      + destruct p. exact (inr u).
      + contradiction (inl_ne_inr _ _ h).
    - contradiction (inl_ne_inr _ _ h).
  Defined.
  Local Definition square_nodes : (square_corners+square_sides) <~> equator_nodes c.
  Proof.
    refine (equiv_adjointify encode_node decode_node _ _).
    - intros [[[j s]|[[m u]|f]] h]; apply path_sigma_hprop.
      + cbn [decode_node axis_color] in *. unfold AxisCharts.vertex_label in *. cbn in *.
        destruct (dec (j=i)) as [p|d]; [contradiction (inl_ne_inr _ _ h)|reflexivity].
      + cbn [decode_node axis_color] in *. unfold AxisCharts.edge_label in *. cbn in *.
        destruct (dec (i=m)) as [p|d]; [destruct p; reflexivity|contradiction (inl_ne_inr _ _ h)].
      + contradiction (inl_ne_inr _ _ h).
    - intros [[[j d] s]|u].
      + cbn [encode_node decode_node]. unfold AxisCharts.vertex_label.
        generalize (on_corner (j;d) s). unfold axis_color, AxisCharts.vertex_label. cbn.
        destruct (dec (j=i)) as [p|d']; [contradiction (d p)|]. intro h.
        by rewrite (path_ishprop d' d).
      + cbn [encode_node decode_node]. generalize (on_side u). unfold axis_color, AxisCharts.edge_label; cbn.
        destruct (dec (i=i)) as [p|d]; [|contradiction (d 1)].
        rewrite (path_ishprop p 1). reflexivity.
  Defined.
  Local Definition encode_flag (d : square_flags) : filtered_edge c :=
    (inl ((i;fst d);snd d); (on_corner (snd d) (fst d (snd d)), on_side (fst d))).
  Local Definition decode_flag (e : filtered_edge c) : square_flags.
  Proof.
    destruct e as [[[[m u] j]|[[f m]|[f j]]] [a b]].
    - change (AxisCharts.edge_label L i m u=inr tt) in b. unfold AxisCharts.edge_label in b.
      destruct (dec (i=m)) as [p|d].
      + destruct p. exact (u,j).
      + contradiction (inl_ne_inr _ _ b).
    - contradiction (inl_ne_inr _ _ b).
    - contradiction (inl_ne_inr _ _ b).
  Defined.
  Local Definition square_incidences : square_flags <~> filtered_edge c.
  Proof.
    refine (equiv_adjointify encode_flag decode_flag _ _).
    - intros [[[[m u] j]|[[f m]|[f j]]] [a b]]; apply path_sigma_hprop.
      + cbn [decode_flag]; cbn in *. unfold AxisCharts.edge_label in b.
        destruct (dec (i=m)) as [p|d]; [destruct p; reflexivity|contradiction (inl_ne_inr _ _ b)].
      + contradiction (inl_ne_inr _ _ b).
      + contradiction (inl_ne_inr _ _ b).
    - intros [u j]. cbn. generalize (on_side u).
      unfold axis_color, AxisCharts.edge_label. cbn.
      destruct (dec (i=i)) as [p|d]; [|contradiction (d 1)]. rewrite (path_ishprop p 1). reflexivity.
  Defined.
  Definition axis_equator_subdivision : Coeq square_source square_target <~> axis_equator L i.
  Proof.
    refine ((filtered_polygon c)^-1 oE equiv_functor_coeq' (f:=square_source) (g:=square_target)
      (f':=filtered_source c) (g':=filtered_target c) square_incidences square_nodes _ _).
    all: intros [u j]; apply path_sigma_hprop; reflexivity.
  Defined.
End CoordinateAxis.

(** For a body diagonal, rank-zero vertices are all in caps. The remaining
    nodes are the mixed edges and mixed faces. Only their incidences survive
    in the graph, giving the subdivided hexagon in the standard octahedron. *)
Section BodyDiagonal.
  Context `{Funext} {I S : Type} `{Finite I, Finite S}
    (inh : merely I) (other : forall m, merely (other_axis I m))
    (L : I -> Type) `{forall j, IsHSet (L j)} (side_of : forall j, L j -> S).
  Local Notation P := (signed_axis_presentation I L).
  Local Notation c := (diagonal_color inh other L side_of).
  Local Notation edge_color := (DiagonalCharts.edge_color other L side_of).
  Local Notation face_color := (DiagonalCharts.face_color inh L side_of).
  Definition hex_corners := {u : SignedFlags.Edge I L & edge_color u.1 u.2 = inr tt}.
  Definition hex_sides := {f : forall j, L j & face_color f = inr tt}.
  Definition hex_flags := {z : (forall j, L j) * I &
    (edge_color (snd z) (fun j => fst z j.1)=inr tt) * (face_color (fst z)=inr tt)}%type.
  Definition hex_source (d : hex_flags) : hex_corners+hex_sides :=
    inl ((snd d.1; fun j => fst d.1 j.1);fst d.2).
  Definition hex_target (d : hex_flags) : hex_corners+hex_sides := inr (fst d.1;snd d.2).
  Local Definition hex_nodes : (hex_corners+hex_sides) <~> equator_nodes c.
  Proof.
    snapply equiv_adjointify.
    - exact (fun x => match x with inl (u;p) => (inr (inl u);p)
      | inr (f;p) => (inr (inr f);p) end).
    - intros [[v|[u|f]] p].
      + contradiction (inl_ne_inr _ _ p).
      + exact (inl (u;p)).
      + exact (inr (f;p)).
    - intros [[v|[u|f]] p]; try reflexivity. contradiction (inl_ne_inr _ _ p).
    - intros [[u p]|[f p]]; reflexivity.
  Defined.
  Local Definition hex_incidences : hex_flags <~> filtered_edge c.
  Proof.
    snapply equiv_adjointify.
    - exact (fun d : hex_flags => (inr (inl d.1);d.2)).
    - intros [[e|[d|e]] [a b]].
      + contradiction (inl_ne_inr _ _ a).
      + exact (d;(a,b)).
      + contradiction (inl_ne_inr _ _ a).
    - intros [[e|[d|e]] [a b]]; try reflexivity; contradiction (inl_ne_inr _ _ a).
    - intros [d [a b]]. reflexivity.
  Defined.
  Definition diagonal_equator_subdivision : Coeq hex_source hex_target <~> DiagonalCharts.equator inh other L side_of.
  Proof.
    refine ((filtered_polygon c)^-1 oE equiv_functor_coeq' (f:=hex_source) (g:=hex_target)
      (f':=filtered_source c) (g':=filtered_target c) hex_incidences hex_nodes _ _).
    all: intros [[f i] [a b]]; reflexivity.
  Defined.
End BodyDiagonal.

(** If the incidences at either rank split into the two orientations, one
    outgoing incidence at each node gives the directed polygon model. *)
Section DirectedIncidences.
  Context {V E D : Type} (v : D -> V) (e : D -> E) (bit : D -> Bool).
  Local Definition marked_corner (x : V) := {d : D & (v d=x)*(bit d=true)}%type.
  Local Definition marked_side (x : E) := {d : D & (e d=x)*(bit d=false)}%type.
  Context (cv : forall x, Contr (marked_corner x)) (ce : forall x, Contr (marked_side x)).
  Local Definition outgoing_map (x : V + E) : D := match x with
    | inl v => (@center _ (cv v)).1 | inr e => (@center _ (ce e)).1 end.
  Definition outgoing_from_marks : V + E <~> D.
  Proof.
    refine (equiv_adjointify outgoing_map (fun d => if bit d then inl (v d) else inr (e d)) _ _).
    - intro d. generalize (idpath (bit d)). generalize (bit d) at 1 3. intros [] p.
      + exact (ap pr1 (@contr _ (cv (v d)) (d;(1,p^)))).
      + exact (ap pr1 (@contr _ (ce (e d)) (d;(1,p^)))).
    - intros [x|y]; cbn [outgoing_map].
      + pose (z := @center _ (cv x)). change ((if bit z.1 then inl (v z.1) else inr (e z.1))=inl x).
        rewrite (snd z.2). exact (ap inl (fst z.2)).
      + pose (z := @center _ (ce y)). change ((if bit z.1 then inl (v z.1) else inr (e z.1))=inr y).
        rewrite (snd z.2). exact (ap inr (fst z.2)).
  Defined.
  Definition outgoing_corner (x : V) : v (outgoing_from_marks (inl x))=x := fst (@center _ (cv x)).2.
  Definition outgoing_side (y : E) : e (outgoing_from_marks (inr y))=y := fst (@center _ (ce y)).2.
End DirectedIncidences.
