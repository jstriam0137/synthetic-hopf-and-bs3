From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Homotopy Require Import Join.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags FlagCells AxisCharts DiagonalCharts.
Require CapFlagCarriers FlagIncidenceSupports.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module OctahedralCarriers.
Import CapFlagCarriers.CapFlagCarriers.
Local Notation contains := FlagIncidenceSupports.FlagIncidenceSupports.has_bounds.
Local Notation carrier := FlagIncidenceSupports.FlagIncidenceSupports.support.
Local Notation render := FlagIncidenceSupports.FlagIncidenceSupports.render.
Local Notation include := FlagIncidenceSupports.FlagIncidenceSupports.include.
Local Notation contract := FlagIncidenceSupports.FlagIncidenceSupports.contracted.
Inductive side := first | last | long.
Section Octahedron.
Context `{Funext} {I D:Type} `{Finite I,Finite D} (i:I)
  (inh:merely I)(other:forall k,merely (other_axis I k))
  (L:I->Type) (sign:forall k,merely (L k)) (set_axis:IsHSet (L i))
  (orientation:forall j,L j->D) (bit:flag_vertex (signed_axis_presentation I L)->Bool).
Local Existing Instance set_axis.
Local Notation P := (signed_axis_presentation I L).
Local Notation a := (axial_first i inh other L orientation bit).
Local Notation d := (diagonal_first i inh other L orientation bit).
Definition vertex (v:flag_vertex P)(priority:Bool) := if priority then a v else d v.
Definition endpt (e:flag_edge P)(b:Bool) := if b then flag_src P e else flag_tgt P e.
Definition edge (e:flag_edge P)(k:Bool*Bool) := vertex (endpt e (fst k)) (snd k).
Definition triangle (t:flag_triangle P)(k:rank*Bool) := vertex (rank_vertex L t (fst k)) (snd k).
Definition subedge (t:flag_triangle P)(k:side) :=
  match k with first=>flag_first P t | last=>flag_last P t | long=>flag_long P t end.
Definition endrank (k:side)(b:Bool) : rank :=
  match k,b with first,true=>corner | first,false=>middle | last,true=>middle | last,false=>face
               | long,true=>corner | long,false=>face end.
Definition restriction (t:flag_triangle P)(k:side)(x:Bool*Bool) :
 triangle t (endrank k (fst x),snd x)=edge (subedge t k) x.
Proof. destruct x as [b p],k,b; reflexivity. Defined.
Local Definition fill_face (m:I)(x:L m)(w:forall j:other_axis I m,L j.1)(k:I) : L k :=
 match dec_paths k m with inl e=>transport L e^ x | inr n=>w (k;n) end.
Local Definition refill (m:I)(x:L m)(w:forall j:other_axis I m,L j.1) :
 (fun j:other_axis I m=>fill_face m x w j.1)=w.
Proof.
  apply path_forall. intros [v n]. unfold fill_face.
  change ((match dec_paths v m with inl e=>transport L e^ x | inr no=>w (v;no) end)=w (v;n)).
  destruct (dec_paths v m) as [p|no]; [destruct (n p)|].
  exact (@ap (v<>m) (L v) (fun r=>w (v;r)) no n (path_ishprop no n)).
Defined.
Definition in_triangle (e:flag_edge P) : merely {t:flag_triangle P & {k:side & subedge t k=e}}.
Proof.
  destruct e as [[[m w] j]|[[u m]|[u j]]].
  - pose proof (sign m) as x. strip_truncations.
    pose (t:=(((fill_face m x w,m);j):flag_triangle P)).
    refine (tr (t;(first;_))).
    exact (ap (fun z:forall k:other_axis I m,L k.1 => @inl _ _ ((m;z);j)) (refill m x w)).
  - pose proof (other m) as j. strip_truncations. exact (tr (((u,m);j);(last;1))).
  - pose proof (other j) as m. strip_truncations.
    exact (tr (((u,m.1);(j;fun p=>m.2 p^));(long;1))).
Defined.
Definition triangle_bounds (t:flag_triangle P) : contains (triangle t).
Proof.
  exists (CapFlagCarriers.CapFlagCarriers.which_n L bit t),
    (CapFlagCarriers.CapFlagCarriers.which_i i L t), (CapFlagCarriers.CapFlagCarriers.which_d L orientation t).
  intros [k []]; [exact (fst (triangle_labels i inh other L orientation bit t k))|exact (snd (triangle_labels i inh other L orientation bit t k))].
Defined.
Definition edge_bounds (e:flag_edge P) : merely (contains (edge e)).
Proof.
  pose proof (in_triangle e) as inc. strip_truncations. destruct inc as [t [k p]]. destruct p.
  destruct (triangle_bounds t) as [n [x [y c]]]. apply tr. exists n,x,y. intro v.
  exact (transport (FlagIncidenceSupports.FlagIncidenceSupports.bound n x y) (restriction t k v) (c _)).
Defined.
Definition vertex_bounds (v:flag_vertex P) : merely (contains (vertex v)).
Proof.
  pose proof (sign i) as x0. strip_truncations. unfold vertex,axial_first,diagonal_first.
  destruct (axis_color L i v) as [x|[]], (diagonal_color inh other L orientation v) as [y|[]]; apply tr.
  - exists (bit v),x,y. intros [];reflexivity.
  - exists (bit v),x,(orientation i x0). intros [];reflexivity.
  - exists (bit v),x0,y. intros [];reflexivity.
  - exists (bit v),x0,(orientation i x0). intros [];reflexivity.
Defined.
Definition vertex_contract v : Contr (carrier (vertex v)) := contract (vertex v) true (vertex_bounds v).
Definition edge_contract e : Contr (carrier (edge e)) := contract (edge e) (true,true) (edge_bounds e).
Definition triangle_contract t : Contr (carrier (triangle t)) := contract (triangle t) (corner,true) (tr (triangle_bounds t)).
Definition into_edge (e:flag_edge P)(b:Bool) : carrier (vertex (endpt e b))->carrier (edge e) :=
  include _ _ (fun p=>(b,p)) (fun _=>1).
Definition into_triangle (t:flag_triangle P)(k:side) : carrier (edge (subedge t k))->carrier (triangle t) :=
  include _ _ (fun x=>(endrank k (fst x),snd x)) (restriction t k).
Local Definition drawn (v:forall z,carrier (vertex z)) : FlagCells.flag_graph P->Join Bool (Join (L i) D).
Proof.
  snapply Coeq_rec.
  - exact (fun z=>render (vertex z) (v z)).
  - intro e.
    pose (src:=FlagIncidenceSupports.FlagIncidenceSupports.render_include (vertex (endpt e true)) (edge e) (fun p=>(true,p)) (fun _=>1) (v (flag_src P e))).
    pose (tgt:=FlagIncidenceSupports.FlagIncidenceSupports.render_include (vertex (endpt e false)) (edge e) (fun p=>(false,p)) (fun _=>1) (v (flag_tgt P e))).
    refine (_ @ ap (render (edge e)) (@path_contr _ (edge_contract e) (into_edge e true _) (into_edge e false _)) @ _).
    + exact src^.
    + exact tgt.
Defined.
Definition read_graph (priority:Bool) :=
  drawn (fun v=>FlagIncidenceSupports.FlagIncidenceSupports.point (vertex v) priority).
Definition graph_isotopy : read_graph true == read_graph false.
Proof.
  refine (ap10 (ap drawn (path_forall _ _ _))). intro v. exact (@path_contr _ (vertex_contract v) _ _).
Defined.
Definition at_vertex (v:flag_vertex P)(priority:Bool) :
  read_graph priority (coeq v) = FlagIncidenceSupports.FlagIncidenceSupports.as_ray (vertex v priority) :=
  FlagIncidenceSupports.FlagIncidenceSupports.render_point (vertex v) priority.
End Octahedron.
End OctahedralCarriers.
