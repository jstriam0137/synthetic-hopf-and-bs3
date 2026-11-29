From HoTT Require Import Basics Types Truncations HFiber.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags FlagSubcomplex Hemisphere.
Require CapGluing.
Local Open Scope path_scope.
Module ColoredCaps.
Module G:=CapGluing.CapGluing.

(** A label lies in the closed cap s when it is equatorial or equals s.
    Edges carry the unique open-cap label found at an endpoint, with a
    separate equatorial class when both endpoints lie in the equator. *)
Section Labels.
Context {S:Type} `{Funext, IsHSet S}.
Local Definition fits (p x:cap_label S):Type :=
 match x with inr _=>Unit | inl s=>p=inl s end.
Local Definition union (x y:cap_label S) := match x with inl _=>x | inr _=>y end.
Local Definition covers_left (x y:cap_label S) : fits (union x y) x.
Proof. destruct x as [s|[]]; [reflexivity|exact tt]. Defined.
Local Definition covers_right (x y:cap_label S)(q:compatible x y):fits (union x y) y.
Proof. destruct x as [s|[]], y as [t|[]];try exact tt; [exact (ap inl q)|reflexivity]. Defined.
Local Definition fits_trans (x y z:cap_label S): fits x y -> fits y z -> fits x z.
Proof. destruct z as [s|[]]. 2: exact (fun _ _=>tt). intros h k. destruct k. exact h. Defined.
Local Definition covers (p x y:cap_label S): fits p x -> fits p y -> fits p (union x y).
Proof. destruct x;intros h k; [exact h|exact k]. Defined.
Local Definition eq_root (x:cap_label S): fits (inr tt) x -> x=inr tt.
Proof. destruct x as [s|[]]; [intro p;discriminate p|reflexivity]. Defined.

Section Part.
Context {A:Type} (lab:A->cap_label S).
Local Definition zero := hfiber lab (inr tt).
Local Definition disk (s:S) := hfiber lab (inl s).
Local Definition erase (s:S)(z:zero+disk s):A := match z with inl v=>v.1|inr w=>w.1 end.
Local Definition erase_all (z:zero+sig disk):A := match z with inl v=>v.1|inr p=>p.2.1 end.
Local Definition enter_partial (s:S)(v:A)(x:cap_label S)(p:lab v=x)(h:fits (inl s) x)
 : zero+disk s.
Proof. destruct x as [r|[]]. 
 - exact (inr (v;p @ h^)).
 - exact (inl (v;p)).
Defined.
Local Definition enter (s:S)(v:A)(h:fits (inl s) (lab v)) := enter_partial s v (lab v) idpath h.
Local Definition erase_enter (s:S)(v:A)(h:fits (inl s) (lab v)):erase s (enter s v h)=v.
Proof. assert (q:forall x p h, erase s (enter_partial s v x p h)=v) by (intros [r|[]] p h'; reflexivity). apply q. Defined.
Local Definition erase_inj (s:S)(v w:zero+disk s):erase s v=erase s w->v=w.
Proof.
 destruct v as [[v p]|[v p]], w as [[w q]|[w q]]; intro u; cbn in u; destruct u.
 - apply (ap inl), path_sigma_hprop;reflexivity.
 - pose (bad:=p^@q). discriminate bad.
 - pose (bad:=p^@q). discriminate bad.
 - apply (ap inr), path_sigma_hprop;reflexivity.
Defined.
Local Definition all_labels : zero + sig disk <~> A.
Proof.
 refine ((equiv_fibration_replacement lab)^-1 oE _).
 snapply equiv_adjointify.
 - intros [v|[s w]]; [exact (inr tt;v)|exact (inl s;w)].
 - intros [[s|[]] p]; [exact (inr (s;p))|exact (inl p)].
 - intros [[s|[]] p];reflexivity.
 - intros [v|[s w]];reflexivity.
Defined.
Local Definition erased_all (s:S)(v:zero+disk s):
 all_labels (G.number_seed disk s v) = erase s v.
Proof. destruct v;reflexivity. Defined.

Local Definition fit_erase (s:S)(v:zero+disk s): fits (inl s) (lab (erase s v)).
Proof. destruct v as [[v p]|[v p]];change (fits (inl s) (lab v));rewrite p;[exact tt|reflexivity]. Defined.
Local Definition closed_labels (s:S)(B:A->Type)(hp:forall v,IsHProp (B v))
 (spec:forall v, fits (inl s) (lab v) <-> B v):zero+disk s <~> sig B.
Proof.
 snapply equiv_adjointify.
 - intro x. exact (erase s x; fst (spec _) (fit_erase s x)).
 - intros [v h]. exact (enter s v (snd (spec v) h)).
 - intros [v h]. apply path_sigma_hprop. apply erase_enter.
 - intro x. apply erase_inj. apply erase_enter.
Defined.
End Part.
End Labels.

Local Definition presentation_path_vertices `{Univalence} (P Q : FlagPresentation)
  (v : flag_vertex P <~> flag_vertex Q)
  (e : flag_edge P <~> flag_edge Q)
  (f : flag_triangle P <~> flag_triangle Q)
  (s : v o flag_src P == flag_src Q o e)
  (t : v o flag_tgt P == flag_tgt Q o e)
  (a : e o flag_first P == flag_first Q o f)
  (b : e o flag_last P == flag_last Q o f)
  (c : e o flag_long P == flag_long Q o f)
  (hv : IsHSet (flag_vertex P)) : {p : P = Q & transport flag_vertex p == v}.
Proof.
  destruct P as [V E S T F A B C h1 h2 h3], Q as [V' E' S' T' F' A' B' C' k1 k2 k3].
  cbn in *. move v before V'. move e before E'. move f before F'.
  revert dependent V'. snapply equiv_induction. intros S' T' k1 k2 k3 s t.
  revert dependent E'. snapply equiv_induction. intros.
  revert dependent F'. snapply equiv_induction. cbn beta.
  intros A' B' C' a b c S' T' k1 k2 k3 s t.
  pose proof (path_forall A A' a) as pa. destruct pa.
  pose proof (path_forall B B' b) as pb. destruct pb.
  pose proof (path_forall C C' c) as pc. destruct pc.
  pose proof (path_forall S S' s) as ps. destruct ps.
  pose proof (path_forall T T' t) as pt. destruct pt.
  pose proof (path_ishprop h1 k1) as p1. destruct p1.
  pose proof (path_ishprop h2 k2) as p2. destruct p2.
  pose proof (path_ishprop h3 k3) as p3. destruct p3. exists 1. reflexivity.
Defined.
Definition flag_point (P:FlagPresentation)(v:flag_vertex P):flag_realization P :=
 @pushl _ _ _ (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle.Circle) (coeq v).
Local Definition point_back {P Q:FlagPresentation}(p:P=Q)(v:flag_vertex P):
 equiv_path _ _ (ap flag_realization p^) (flag_point Q (transport flag_vertex p v)) = flag_point P v.
Proof. destruct p; reflexivity. Defined.
Section Sorted.
Context `{Univalence}{S:Type} `{IsHSet S} (P:FlagPresentation)
 (hv:IsHSet (flag_vertex P))(lab:flag_vertex P -> cap_label S)
 (edge_ok:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e)))
 (face_ok:forall t,meets_cap (lab (flag_src P (flag_first P t))) (lab (flag_tgt P (flag_first P t)))
                             (lab (flag_tgt P (flag_last P t)))).
Local Definition elab (e:flag_edge P):=union (lab (flag_src P e)) (lab (flag_tgt P e)).
Local Definition bound_l (e:flag_edge P):fits (elab e) (lab (flag_src P e)) := covers_left _ _.
Local Definition bound_r (e:flag_edge P):fits (elab e) (lab (flag_tgt P e)) := covers_right _ _ (edge_ok e).
Local Definition choose (x y z:cap_label S) (h:compatible x y)(k:compatible x z)
 (w:compatible y z)(n:meets_cap x y z):
 {s:S & fits (inl s) x * (fits (inl s) y * fits (inl s) z)}%type.
Proof.
 destruct x as [s|[]], y as [t|[]], z as [r|[]].
 - exact (s;(1,(ap inl h,ap inl k))).
 - exact (s;(1,(ap inl h,tt))).
 - exact (s;(1,(tt,ap inl k))).
 - exact (s;(1,(tt,tt))).
 - exact (t;(tt,(1,ap inl w))).
 - exact (t;(tt,(1,tt))).
 - exact (r;(tt,(tt,1))).
 - destruct n.
Defined.
Local Definition choice (t:flag_triangle P) :
 {s:S & fits (inl s) (lab (flag_src P (flag_first P t))) *
 (fits (inl s) (lab (flag_tgt P (flag_first P t))) * fits (inl s) (lab (flag_tgt P (flag_last P t))))}%type.
Proof.
 apply choose; [apply edge_ok| | |apply face_ok].
 - rewrite (flag_01 P t), (flag_23 P t). apply edge_ok.
 - rewrite (flag_12 P t). apply edge_ok.
Defined.
Local Definition flab (t:flag_triangle P):= (choice t).1.
Local Definition bound0 (t:flag_triangle P):fits (inl (flab t)) (elab (flag_first P t)) :=
 covers _ _ _ (fst (choice t).2) (fst (snd (choice t).2)).
Local Definition bound1 (t:flag_triangle P):fits (inl (flab t)) (elab (flag_last P t)).
Proof. apply covers; [rewrite <- (flag_12 P t); exact (fst (snd (choice t).2))| exact (snd (snd (choice t).2))]. Defined.
Local Definition bound2 (t:flag_triangle P):fits (inl (flab t)) (elab (flag_long P t)).
Proof. apply covers; [rewrite <- (flag_01 P t); exact (fst (choice t).2)|rewrite <- (flag_23 P t); exact (snd (snd (choice t).2))]. Defined.
Local Definition pole_faces (s:S):=hfiber flab s.
Local Definition vl : zero elab->zero lab :=fun p=>(flag_src P p.1;
 eq_root _ (transport (fun z=>fits z _) p.2 (bound_l p.1))).
Local Definition vr : zero elab->zero lab :=fun p=>(flag_tgt P p.1;
 eq_root _ (transport (fun z=>fits z _) p.2 (bound_r p.1))).
Local Definition al (s:S)(e:disk elab s) : zero lab+disk lab s:=
 enter lab s (flag_src P e.1) (transport (fun z=>fits z _) e.2 (bound_l e.1)).
Local Definition ar (s:S)(e:disk elab s) : zero lab+disk lab s:=
 enter lab s (flag_tgt P e.1) (transport (fun z=>fits z _) e.2 (bound_r e.1)).
Local Definition cl (s:S)(e:zero elab + disk elab s):erase lab s (G.start vl (al s) e)=flag_src P (erase elab s e).
Proof. destruct e as [e|e]; [reflexivity|apply erase_enter]. Defined.
Local Definition cr (s:S)(e:zero elab + disk elab s):erase lab s (G.finish vr (ar s) e)=flag_tgt P (erase elab s e).
Proof. destruct e as [e|e]; [reflexivity|apply erase_enter]. Defined.
Local Definition te (s:S) (t:pole_faces s) (f:flag_triangle P->flag_edge P)
 (b:forall t,fits (inl (flab t)) (elab (f t))) :=
 enter elab s (f t.1) (transport (fun u=>fits (inl u) _) t.2 (b t.1)).
Local Definition ta s t:=te s t (flag_first P) bound0.
Local Definition tb s t:=te s t (flag_last P) bound1.
Local Definition tc s t:=te s t (flag_long P) bound2.
Local Definition ea (s:S)(t:pole_faces s) : erase elab s (ta s t)=flag_first P t.1 := erase_enter _ _ _ _.
Local Definition eb (s:S)(t:pole_faces s) : erase elab s (tb s t)=flag_last P t.1 := erase_enter _ _ _ _.
Local Definition ec (s:S)(t:pole_faces s) : erase elab s (tc s t)=flag_long P t.1 := erase_enter _ _ _ _.
Local Definition p01 (s:S)(t:pole_faces s):
 G.start vl (al s) (ta s t)=G.start vl (al s) (tc s t) :=
 erase_inj lab s _ _ (cl s _ @ ap (flag_src P) (ea s t) @ flag_01 P t.1 @ (ap (flag_src P) (ec s t))^ @ (cl s _)^).
Local Definition p12 (s:S)(t:pole_faces s):
 G.finish vr (ar s) (ta s t)=G.start vl (al s) (tb s t) :=
 erase_inj lab s _ _ (cr s _ @ ap (flag_tgt P) (ea s t) @ flag_12 P t.1 @ (ap (flag_src P) (eb s t))^ @ (cl s _)^).
Local Definition p23 (s:S)(t:pole_faces s):
 G.finish vr (ar s) (tb s t)=G.finish vr (ar s) (tc s t) :=
 erase_inj lab s _ _ (cr s _ @ ap (flag_tgt P) (eb s t) @ flag_23 P t.1 @ (ap (flag_tgt P) (ec s t))^ @ (cr s _)^).
Local Definition sorted := G.total_presentation vl vr (disk lab) (disk elab) al ar pole_faces ta tb tc p01 p12 p23.
Local Definition sorted_cap := G.cap_presentation vl vr (disk lab) (disk elab) al ar pole_faces ta tb tc p01 p12 p23.
Local Definition sorted_vertices : {p:sorted=P & transport flag_vertex p == all_labels lab}.
Proof.
 refine (presentation_path_vertices sorted P (all_labels lab) (all_labels elab)
  (equiv_fibration_replacement flab)^-1 _ _ _ _ _ _).
 - intros [e|[s e]]; [reflexivity|]. exact (erased_all lab s _ @ cl s (inr e)).
 - intros [e|[s e]]; [reflexivity|]. exact (erased_all lab s _ @ cr s (inr e)).
 - intros [s t]. exact (erased_all elab s _ @ ea s t).
 - intros [s t]. exact (erased_all elab s _ @ eb s t).
 - intros [s t]. exact (erased_all elab s _ @ ec s t).
Defined.
Local Definition sorted_eq := sorted_vertices.1.
Definition equator := Coeq vl vr.
Definition colored_chart (disks:forall s,Contr (flag_realization (sorted_cap s))):
 flag_realization P <~> Join S equator :=
 G.split_flag_chart vl vr (disk lab) (disk elab) al ar pole_faces ta tb tc p01 p12 p23 disks
 oE equiv_path _ _ (ap flag_realization sorted_eq^).


Definition colored_chart_pole (disks:forall s,Contr (flag_realization (sorted_cap s))) (s:S)
 (v:flag_vertex P)(h:lab v=inl s): colored_chart disks (flag_point P v)=joinl s.
Proof.
 pose (w:=(inr (s;(v;h))):flag_vertex sorted).
 assert (p:transport flag_vertex sorted_eq w=v) by exact (sorted_vertices.2 w).
 pose (q:=ap (equiv_path _ _ (ap flag_realization sorted_eq^)) (ap (flag_point P) p)^ @ point_back sorted_eq w).
 exact (ap (G.split_flag_chart vl vr (disk lab) (disk elab) al ar pole_faces ta tb tc p01 p12 p23 disks) q
   @ G.split_chart_pole vl vr (disk lab) (disk elab) al ar pole_faces ta tb tc p01 p12 p23 disks s (v;h)).
Defined.
Section ClosedSubcomplex.
Context `{DecidablePaths S}.
Local Definition keep (s:S)(v:flag_vertex P) := match lab v with
 inr _=>true | inl t=>if dec (s=t) then true else false end.
Local Definition same_side (s t:S)(p:@inl S Unit s=inl t):s=t :=
 ap (fun x:S+Unit=>match x with inl z=>z | inr _=>s end) p.
Local Definition keep_spec (s:S)(v:flag_vertex P):fits (inl s) (lab v)<->keep s v=true.
Proof. unfold keep. destruct (lab v) as [t|[]].
 - destruct (dec (s=t)) as [p|q];split;intro w.
   + reflexivity.
   + exact (ap inl p).
   + destruct (q (same_side s t w)).
   + discriminate w.
 - split; [reflexivity|exact (fun _=>tt)].
Defined.
Local Definition raw_disk (s:S) := flag_subcomplex P (keep s).
Local Definition Vclose (s:S):flag_vertex (sorted_cap s)<~>flag_vertex (raw_disk s):=
 closed_labels lab s _ (fun _=>_) (keep_spec s).
Local Definition Eclose (s:S):flag_edge (sorted_cap s)<~>flag_edge (raw_disk s).
Proof.
 refine (closed_labels elab s _ (fun _=>_) _). intro e. split.
 - intro h. split; apply (fst (keep_spec _ _));
   [exact (fits_trans _ _ _ h (bound_l e))|exact (fits_trans _ _ _ h (bound_r e))].
 - intros [u v]. exact (covers _ _ _ (snd (keep_spec _ _) u) (snd (keep_spec _ _) v)).
Defined.
Local Definition unique_side (s t:S)(x y z:cap_label S)(n:meets_cap x y z)
 (sx:fits (inl s) x)(sy:fits (inl s) y)(sz:fits (inl s) z)
 (tx:fits (inl t) x)(ty:fits (inl t) y)(tz:fits (inl t) z) : s=t.
Proof.
 destruct x as [k|[]]; [exact (same_side _ _ (sx@tx^))|].
 destruct y as [k|[]]; [exact (same_side _ _ (sy@ty^))|].
 destruct z as [k|[]]; [exact (same_side _ _ (sz@tz^))|destruct n].
Defined.
Local Definition Tclose (s:S):flag_triangle (sorted_cap s)<~>flag_triangle (raw_disk s).
Proof.
 snapply equiv_adjointify.
 - intros [t p]. exists t. destruct p. split;[|split];apply (fst (keep_spec _ _)).
   + exact (fst (choice t).2).
   + exact (fst (snd (choice t).2)).
   + exact (snd (snd (choice t).2)).
 - intros [t [x [y z]]]. exists t.
   exact (unique_side (flab t) s _ _ _ (face_ok t) (fst (choice t).2)
    (fst (snd (choice t).2)) (snd (snd (choice t).2)) (snd (keep_spec _ _) x)
    (snd (keep_spec _ _) y) (snd (keep_spec _ _) z)).
 - intros [t h]. apply path_sigma_hprop. reflexivity.
 - intros [t h]. apply path_sigma_hprop. reflexivity.
Defined.
Definition cap_is_full_subcomplex (s:S): sorted_cap s = raw_disk s.
Proof.
 refine (SignedFlags.presentation_path _ _ (Vclose s) (Eclose s) (Tclose s) _ _ _ _ _ _).1.
 - intro e. apply path_sigma_hprop. exact (cl s e).
 - intro e. apply path_sigma_hprop. exact (cr s e).
 - intro t. apply path_sigma_hprop. exact (ea s t).
 - intro t. apply path_sigma_hprop. exact (eb s t).
 - intro t. apply path_sigma_hprop. exact (ec s t).
Defined.
Definition full_cap_chart (disks:forall s,Contr (flag_realization (flag_subcomplex P (keep s)))):
 flag_realization P <~> Join S equator :=
 colored_chart (fun s=>transport (fun T=>Contr (flag_realization T)) (cap_is_full_subcomplex s)^ (disks s)).

Definition full_cap_chart_pole (disks:forall s,Contr (flag_realization (flag_subcomplex P (keep s))))
 (s:S)(v:flag_vertex P)(h:lab v=inl s):full_cap_chart disks (flag_point P v)=joinl s :=
 colored_chart_pole _ s v h.
End ClosedSubcomplex.
End Sorted.
End ColoredCaps.
