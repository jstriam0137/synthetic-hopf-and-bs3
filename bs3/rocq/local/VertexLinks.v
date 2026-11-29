From HoTT Require Import Basics Types Truncations HFiber.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Spaces.Finite Require Import Finite.
From HoTT.Homotopy Require Import Join Suspension.
Require Import FlagCells FlagSubcomplex Hemisphere SpinAxis.
Require ColoredCaps.
Local Open Scope path_scope.
Module VertexLinks.
Module C:=ColoredCaps.ColoredCaps.

Definition endpoint (P:FlagPresentation)(e:flag_edge P)(b:Bool):flag_vertex P :=
 if b then flag_src P e else flag_tgt P e.
Definition ends (P:FlagPresentation)(e:flag_edge P*Bool) :=
 (endpoint P (fst e) (snd e),endpoint P (fst e) (negb (snd e))).
Definition incident (P:FlagPresentation)(v w:flag_vertex P):=hfiber (ends P) (v,w).
Definition simple (P:FlagPresentation):=forall v w,IsHProp (incident P v w).
Definition loopless (P:FlagPresentation):=forall v,incident P v v->Empty.
Definition coding (P:FlagPresentation)(v:flag_vertex P)(lab:flag_vertex P->cap_label Bool) :=
 (forall w, (lab w=inl true)<->(w=v)) * (forall w, (lab w=inr tt)<->incident P v w)%type.
Local Definition south {P:FlagPresentation}{v}{lab} (c:coding P v lab)(w:flag_vertex P)
 (n:w<>v)(apart:incident P v w->Empty):lab w=inl false.
Proof. generalize (idpath (lab w)). generalize (lab w) at 1 3. intros [[|]|[]] q.
 - destruct (n (fst (fst c w) q^)).
 - reflexivity.
 - destruct (apart (fst (snd c w) q^)).
Defined.
Definition label_unique `{Funext} (P:FlagPresentation)(v:flag_vertex P)
 (f g:flag_vertex P->cap_label Bool)(c:coding P v f)(d:coding P v g):f=g.
Proof.
 apply path_forall. intro w. generalize (idpath (f w)). generalize (f w) at 1 3. intros [[|]|[]] q.
 - symmetry. exact (snd (fst d w) (fst (fst c w) q^)).
 - symmetry. apply (south d).
   + intro p. pose (bad:=q @ snd (fst c w) p). discriminate bad.
   + intro p. pose (bad:=q @ snd (snd c w) p). discriminate bad.
 - symmetry. exact (snd (snd d w) (fst (snd c w) q^)).
Defined.
Definition edge_fit P (lab:flag_vertex P->cap_label Bool) := forall e,
 compatible (lab (flag_src P e)) (lab (flag_tgt P e)).
Definition face_fit P (lab:flag_vertex P->cap_label Bool) := forall t,
 meets_cap (lab (flag_src P (flag_first P t))) (lab (flag_tgt P (flag_first P t))) (lab (flag_tgt P (flag_last P t))).
(** The link colouring already forces compatibility along any edge. *)
Definition coded_edges (P : FlagPresentation) (c : flag_vertex P)
  (lab : flag_vertex P -> cap_label Bool) (h : coding P c lab) : edge_fit P lab.
Proof.
  intro e.
  pose (x := flag_src P e). pose (y := flag_tgt P e).
  assert (xy : incident P x y) by exact ((e,true); idpath).
  assert (yx : incident P y x) by exact ((e,false); idpath).
  assert (step : forall a b, lab x = a -> lab y = b -> compatible a b).
  { intros [[|]|[]] [[|]|[]] p q; simpl; try exact tt; try reflexivity.
    - pose (m := transport (fun v => incident P v y) (fst (fst h x) p) xy : incident P c y).
      pose (bad := q^ @ snd (snd h y) m). discriminate bad.
    - pose (m := transport (fun v => incident P v x) (fst (fst h y) q) yx : incident P c x).
      pose (bad := p^ @ snd (snd h x) m). discriminate bad. }
  exact (step _ _ idpath idpath).
Defined.

Definition no_common_neighbour (P : FlagPresentation) :=
  forall (c : flag_vertex P) (t : flag_triangle P),
    incident P c (flag_src P (flag_first P t)) ->
    incident P c (flag_tgt P (flag_first P t)) ->
    incident P c (flag_tgt P (flag_last P t)) -> Empty.

Definition coded_faces (P : FlagPresentation) (c : flag_vertex P)
  (lab : flag_vertex P -> cap_label Bool) (h : coding P c lab)
  (omits : no_common_neighbour P) : face_fit P lab.
Proof.
  intro t.
  pose (x := flag_src P (flag_first P t)).
  pose (y := flag_tgt P (flag_first P t)).
  pose (z := flag_tgt P (flag_last P t)).
  assert (step : forall a b d, lab x = a -> lab y = b -> lab z = d -> meets_cap a b d).
  { intros [a|[]] [b|[]] [d|[]] p q s; try exact tt.
    exact (omits c t (fst (snd h x) p) (fst (snd h y) q) (fst (snd h z) s)). }
  exact (step _ _ _ idpath idpath idpath).
Defined.

Definition star_data P (label:flag_vertex P->cap_label Bool) :=
 (edge_fit P label * (face_fit P label *
 ((forall s, Contr (flag_realization (flag_subcomplex P (C.keep P label s)))) *
 (forall e:edge_fit P label, merely (Circle <~> C.equator P label e)))))%type.
Definition star_at P (v:flag_vertex P):=
 forall lab:flag_vertex P->cap_label Bool,coding P v lab -> star_data P lab.
Definition star_witness `{Funext} (P:FlagPresentation)(v:flag_vertex P)
 (lab:flag_vertex P->cap_label Bool)(c:coding P v lab)(d:star_data P lab):star_at P v.
Proof. intros f h. exact (transport (star_data P) (label_unique P v lab f c h) d). Defined.

Section Classification.
Context `{Funext}(P:FlagPresentation)(v:flag_vertex P)
 (dv:DecidablePaths (flag_vertex P))(di:forall w,Decidable (incident P v w))(nl:loopless P).
Definition classify (w:flag_vertex P):cap_label Bool :=
 match dv w v with inl _=>inl true | inr _=>match di w with inl _=>inr tt|inr _=>inl false end end.
Definition classify_spec: coding P v classify.
Proof.
 split; intro w; unfold classify; destruct (dv w v) as [q|q].
 - split; [exact (fun _=>q)|reflexivity].
 - destruct (di w) as [h|h];split; intro r; try discriminate r; destruct (q r).
 - split.
   + discriminate.
   + intro h. destruct q. destruct (nl w h).
 - destruct (di w) as [h|h];split; intro r; try discriminate r; try reflexivity; try exact h; destruct (h r).
Defined.
End Classification.

Section Directions.
Context `{Univalence} (P:FlagPresentation)(hv:IsHSet (flag_vertex P))(v:flag_vertex P)
 (lab:flag_vertex P->cap_label Bool)(c:coding P v lab)(a:star_at P v).
Local Definition certificate:=a lab c.
Definition link := C.equator P lab (fst certificate).
Definition suspension_chart:flag_realization P<~>Susp link :=
 equiv_join_susp link oE C.full_cap_chart P hv lab (fst certificate) (fst (snd certificate))
 (fst (snd (snd certificate))).
Definition suspension_chart_north:suspension_chart (C.flag_point P v)=North :=
 ap (equiv_join_susp link) (C.full_cap_chart_pole P hv lab (fst certificate) (fst (snd certificate)) _
   true v (snd (fst c v) idpath)).
Definition suspension_chart_south (w:flag_vertex P)(n:w<>v)(apart:incident P v w->Empty):
 suspension_chart (C.flag_point P w)=South :=
 ap (equiv_join_susp link) (C.full_cap_chart_pole P hv lab (fst certificate) (fst (snd certificate)) _
   false w (south c w n apart)).
Definition direction (w:flag_vertex P)(n:w<>v)(apart:incident P v w->Empty):
 link <~> (@tr 2 (flag_realization P) (C.flag_point P v) = tr (C.flag_point P w)).
Proof.
 pose proof (snd (snd (snd certificate)) (fst certificate)) as e.
 refine ((equiv_ap (equiv_O_functor (Tr 2) suspension_chart) _ _)^-1 oE _).
 refine (equiv_concat_lr (ap tr suspension_chart_north) (ap tr (suspension_chart_south w n apart))^ oE _).
 apply axis_equator_at_pole.
 refine (Trunc_functor (-1) (fun f=>path_universe_uncurried (f oE equiv_S1_Circle)) e).
Defined.
End Directions.
End VertexLinks.
