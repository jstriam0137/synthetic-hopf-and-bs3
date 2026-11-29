From HoTT Require Import Basics Types HSet Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
Require Import PolygonSemicircles PolygonWalkWeight DirectedDartPaths.
Local Open Scope path_scope.
Module IncidenceFans.
Section Rays.
Context {Labels:Type}.
Definition ray (u:Bool + Labels) : Join Bool Labels :=
  match u with inl b=>joinl b | inr s=>joinr s end.
Definition member (b:Bool) (u:Bool + Labels) : Type :=
  match u with inl k=>b=k | inr _=>Unit end.
Local Definition member_prop (b:Bool)(u:Bool + Labels) : IsHProp (member b u).
Proof. destruct u; exact _. Defined.
Definition spoke (b:Bool)(u:Bool + Labels) : member b u -> joinl b=ray u :=
  match u as z return member b z->joinl b=ray z with
  | inl k=>fun p=>ap joinl p | inr s=>fun _=>jglue b s end.
Definition incident (u:Bool + Labels) (s:Labels) : Type :=
  match u with inl _=>Unit | inr t=>t=s end.
Definition draw (u:Bool + Labels) (s:Labels) : incident u s -> ray u=joinr s :=
  match u as z return incident z s->ray z=joinr s with
  | inl b=>fun _=>jglue b s | inr t=>fun p=>ap joinr p end.
Local Definition triangle b u s (q:incident u s) (p:member b u) :
  spoke b u p @ draw u s q = jglue b s.
Proof. destruct u as [k|t]. 1:destruct p; apply concat_1p.
  destruct q. apply concat_p1.
Defined.
End Rays.
Section Graph.
Context {V E D Labels:Type} (v:D->V) (e:D->E) (cr:V->Bool + Labels) (ed:E->Labels)
  (inc:forall d,incident (cr(v d)) (ed(e d))).
Local Notation src := (fun d:D=>@inl V E (v d)).
Local Notation dst := (fun d:D=>@inr V E (e d)).
Definition color (x:V + E) := match x with inl t=>cr t | inr u=>inr (ed u) end.
Definition compress : Coeq src dst->Join Bool Labels :=
  Coeq_rec (f:=src) (g:=dst) _ (fun x=>ray (color x)) (fun d=>draw _ _ (inc d)).
Definition safe (b:Bool) (x:V + E) := member b (color x).
Local Notation radial b x h := (spoke b (color x) h).
Definition slide b {x y:V + E} (p:x=y)(h:safe b x)(k:safe b y) :
  radial b x h @ ap (compress o coeq) p = radial b y k.
Proof. destruct p. refine (concat_p1 _ @ ap (spoke b (color x)) _).
  exact (@path_ishprop _ (member_prop b (color x)) h k).
Defined.
Local Definition incidence b d (h:safe b (src d)) :
  radial b (src d) h @ ap compress (cglue d)=jglue b (ed(e d)).
Proof. unfold compress. rewrite (Coeq_rec_beta_cglue (f:=src) (g:=dst) _
    (fun x=>ray (color x)) (fun d=>draw _ _ (inc d)) d). apply triangle. Defined.
Context (out:V + E <~> D) (c:forall x,v(out(inl x))=x) (m:forall y,e(out(inr y))=y).
Local Notation next := (polygon_next v e out).
Local Notation relabel := (directed_incidence_chart v e out c m).
Definition dart (b:Bool) (x:V + E) (h:safe b x)(k:safe b (next x)) :
  radial b x h @ ap (compress o relabel) (cglue x) = radial b (next x) k.
Proof.
  destruct x as [t|u]; rewrite (ap_compose relabel compress).
  - rewrite (DirectedDartPaths.at_corner v e out c m t), ap_pp,
      <- (ap_compose coeq compress), concat_p_pp.
    pose (z:=out(inl t)). pose (q:=((ap inl (c t))^ : inl t=src z)).
    pose (w:=transport (safe b) q h).
    refine (whiskerR (slide b q h w) _ @ incidence b z w).
  - rewrite (DirectedDartPaths.at_side v e out c m u), ap_pp,
      <- (ap_compose coeq compress), (ap_V compress (cglue (out(inr u)))), concat_p_pp.
    pose (z:=out(inr u)). pose (q:=((ap inr (m u))^ : inr u=dst z)).
    refine (whiskerR (slide b q h tt) _ @ _).
    exact (ap (fun a=>a @ (ap compress (cglue z))^) (incidence b z k)^ @ concat_pp_V _ _).
Defined.
Fixpoint valid (b:Bool) (n:nat) (x:V + E) : Type :=
  match n with O=>safe b x | S j=>(safe b x * valid b j (next x))%type end.
Definition walk (b:Bool) (n:nat) (x:V + E) (hv:valid b n x)
  (first:safe b x) (last:safe b (polygon_node_after next n x)) :
  radial b x first @ ap (compress o relabel) (polygon_vertex_walk next n x) =
    radial b (polygon_node_after next n x) last.
Proof.
  revert x hv first last. induction n as [|n IH]; intros x h f z.
  - exact (slide b 1 f z).
  - cbn [polygon_vertex_walk]. rewrite ap_pp, concat_p_pp.
    assert (k:safe b (next x)).
    { destruct n; [exact (snd h)|exact (fst (snd h))]. }
    exact (whiskerR (dart b x f k) _ @ IH (next x) (snd h) k z).
Defined.
End Graph.
End IncidenceFans.
