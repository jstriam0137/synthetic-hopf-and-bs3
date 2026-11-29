From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require CapGluing CapGraphEdges CapCellChart CapExplicitFlags.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapChartComparison.
Local Definition extend_left {A B C B':Type} (g:A->C) (f:A->B) (f':A->B')
  (e:B<~>B')(p:e o f == f') : Pushout f g <~> Pushout f' g :=
  @equiv_pushout _ _ _ f g _ _ _ f' g equiv_idmap e equiv_idmap p (fun _=>1).
Local Definition left_beta {A B C B':Type} (g:A->C) (f:A->B) (f':A->B')
  (e:B<~>B')(p:e o f == f')(a:A):
  ap (extend_left g f f' e p) (pglue a) = ap pushl (p a) @ pglue' f' g a :=
  @equiv_pushout_pglue _ _ _ f g _ _ _ f' g equiv_idmap e equiv_idmap p (fun _=>1) a @ concat_p1 _.
Local Definition id_left {A B C:Type} (g:A->C)(f:A->B) :
  extend_left g f f equiv_idmap (fun _=>1) == idmap.
Proof.
  snapply Pushout_ind; [reflexivity|reflexivity|].
  intro t. refine (@transport_paths_FlFr _ _ (extend_left g f f equiv_idmap (fun _=>1)) idmap _ _ _ _ @ _).
  apply moveR_Vp_p_inv,equiv_p1_1q.
  exact (left_beta g f f equiv_idmap (fun _=>1) t @ concat_1p _ @ (ap_idmap _)^).
Defined.
Section Compare.
Context {A C B1 B2 B3:Type} (g:A->C)(f1:A->B1)(f2:A->B2)(f3:A->B3)
 (u:B1<~>B2)(v:B2<~>B3)(w:B1<~>B3)
 (p:u o f1==f2)(q:v o f2==f3)(r:w o f1==f3)
 (H:v o u==w)(k:forall a,ap v (p a)@q a=H(f1 a)@r a).
Local Notation lmap := (extend_left g f1 f2 u p).
Local Notation rmap := (extend_left g f2 f3 v q).
Local Notation direct := (extend_left g f1 f3 w r).
Local Notation j := (pushl' f3 g).
Local Definition deform {T:Type} {x y z u0:T}(j0:x=y)(j1:y=z)(j2:z=u0):
 j0@(j1@j2)=(j0@j1)@j2 := (concat_pp_p _ _ _)^.
Definition compare_left : rmap o lmap == direct.
Proof.
  snapply Pushout_ind; [exact (fun z=>ap j (H z))|reflexivity|].
  intro t. refine (@transport_paths_FlFr _ _ (rmap o lmap) direct _ _ _ _ @ _).
  apply moveR_Vp_p_inv. refine (concat_p1 _ @ _).
  refine (ap_compose lmap rmap (pglue t) @ ap (ap rmap) (left_beta g f1 f2 u p t) @ _).
  refine (ap_pp rmap _ _ @ _).
  pose (m:=(ap_compose (pushl' f2 g) rmap (p t))^ @ ap_compose v j (p t)).
  refine ((m @@ left_beta g f2 f3 v q t) @ _).
  refine (deform _ _ _ @ whiskerR ((ap_pp j _ _)^ @ ap (ap j) (k t) @ ap_pp j _ _) _ @ _).
  refine (concat_pp_p _ _ _ @ whiskerL _ (left_beta g f1 f3 w r t)^).
Defined.
End Compare.

Section Caps.
Context {S V E:Type} (l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s).
Local Notation fc := (CapGluing.CapGluing.filtered_caps l r X D a b).
Local Notation rd := (CapGraphEdges.CapGraphEdges.read_graph l r X D a b).
Local Notation ci := (CapGluing.CapGluing.include_cap_graph l r X D a b).
Local Notation sg := (CapGluing.CapGluing.sorted_cap_graph l r X D a b).
Local Notation rc := (CapGraphEdges.CapGraphEdges.read_cap l r X D a b).
Local Notation rh := (CapGraphEdges.CapGraphEdges.read_graph_beta l r X D a b).
Context (one:IsTrunc 1 (CapGluing.CapGluing.Fwhole l r X D a b)).
Local Existing Instance one.
Definition cap_square s x : ap fc (rc s x) @ sg s x = rh (ci s x).
Proof.
  revert x. snapply Coeq_ind_hprop. 1:exact _. intro z.
  refine (whiskerL _ (concat_1p _) @ CapGraphEdges.CapGraphEdges.inward_beta l r X D a b s z).
Defined.
Context (F:S->Type)(bd:forall s,F s*Circle -> CapGluing.CapGluing.unsorted_cap l r X D a b s).
Local Notation filt := (CapGluing.CapGluing.filter_graph l r (CapGluing.CapGluing.global_a X D a) (CapGluing.CapGluing.global_b X D b)).
Local Notation body := (CapGluing.CapGluing.Fcap l r X D a b).
Local Notation eqa := (CapGluing.CapGluing.cap_equator l r X D a b).
Local Notation fb := (fun s z=>CapGluing.CapGluing.filter_graph l r (a s) (b s) (bd s z)).
Local Notation fstcircle := (fun s=>@fst (F s) Circle).
Local Notation g := (functor_sigma idmap fstcircle).
Local Notation raw := (fun z:{s:S & F s*Circle}%type=>ci z.1 (bd z.1 z.2)).
Local Notation joint := (CapGluing.CapGluing.attach body eqa (fun s=>(F s*Circle)%type) fb).
Local Notation world := (fun x=>fc (joint x)).
Local Notation rde := (@Build_Equiv _ _ rd (CapCellChart.CapCellChart.read_equiv l r X D a b)).
Local Notation capcmp := (CapCellChart.CapCellChart.cmp l r X D a b F bd).
Local Definition forward := extend_left g joint world fc (fun _=>1).
Local Definition back := extend_left g world joint fc^-1 (fun t=>eissect fc (joint t)).
Local Definition raw_old := extend_left g raw world filt (fun w=>(sg w.1 (bd w.1 w.2))^).
Local Definition cap_align : forward o capcmp == raw_old.
Proof.
  refine (compare_left g raw joint world rde fc filt (fun z=>rc z.1 (bd z.1 z.2))
    (fun _=>1) (fun w=>(sg w.1 (bd w.1 w.2))^) rh _).
  intros [s t]. refine (concat_p1 _ @ _). apply moveL_pV.
  exact (cap_square s (bd s t)).
Defined.
Local Definition cancel_relabel : back o forward == idmap.
Proof.
  intro x. refine (compare_left g joint world joint fc fc^-1 equiv_idmap (fun _=>1)
     (fun w=>eissect fc (joint w)) (fun _=>1) (eissect fc) _ x @ id_left g joint x).
  intro t. exact (concat_1p _ @ (concat_p1 _)^).
Defined.
Local Notation ex := (CapGluing.CapGluing.expanded body (fun s=>(F s*Circle)%type) F fb fstcircle).
Local Notation pol := (CapGluing.CapGluing.inside body eqa (fun s=>(F s*Circle)%type) F fb fstcircle).
Local Notation ext := (CapGluing.CapGluing.extend_caps body eqa (fun s=>(F s*Circle)%type) F fb fstcircle).
Local Definition collapse_is_cone (c:forall s,Contr (ex s)) :
  CapGluing.CapGluing.contract_caps ex pol c == CapCellChart.CapCellChart.cone ex pol.
Proof.
  snapply Pushout_ind; [reflexivity|reflexivity|].
  intros [s t]. refine (@transport_paths_FlFr _ _ (CapGluing.CapGluing.contract_caps ex pol c)
    (CapCellChart.CapCellChart.cone ex pol) _ _ _ _ @ _).
  apply moveR_Vp_p_inv, equiv_p1_1q.
  exact (CapCellChart.CapCellChart.contract_glue ex pol c s t @ (CapCellChart.CapCellChart.cone_glue ex pol s t)^).
Defined.
Definition chart_equals_explicit (disk:forall s,Contr (CapGluing.CapGluing.raw_cap l r X D a b F bd s)) :
 CapGluing.CapGluing.raw_polar_chart l r X D a b F bd disk == CapCellChart.CapCellChart.attach_chart l r X D a b F bd.
Proof.
  intro t. refine (collapse_is_cone _ (ext (back (raw_old t))) @ _).
  pose (m:=ap back (cap_align t)^ @ cancel_relabel (capcmp t)).
  refine (ap (CapCellChart.CapCellChart.cone ex pol o ext) m @ _).
  exact (CapCellChart.CapCellChart.outer_faces body eqa _ F fb fstcircle _ @
    CapCellChart.CapCellChart.chart_beta l r X D a b F bd t).
Defined.
End Caps.
End CapChartComparison.
