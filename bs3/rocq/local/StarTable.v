From HoTT Require Import Basics Types Truncations HFiber.
Require Import FlagCells FlagDisk Hemisphere VertexLinks.
Local Open Scope path_scope.
Module StarTable.
Module L:=VertexLinks.VertexLinks.
Local Notation F:=full_presentation.
Local Definition find_incident (a b : UnitVertex) : L.incident F a b + Unit :=
 match a as x, b as y return (L.incident F x y + Unit)%type with
 | V_v10,V_e000=>inl ((E_a0001,true); idpath)
 | V_e000,V_v10=>inl ((E_a0001,false); idpath)
 | V_v20,V_e000=>inl ((E_a0002,true); idpath)
 | V_e000,V_v20=>inl ((E_a0002,false); idpath)
 | V_v10,V_e001=>inl ((E_a0011,true); idpath)
 | V_e001,V_v10=>inl ((E_a0011,false); idpath)
 | V_v21,V_e001=>inl ((E_a0012,true); idpath)
 | V_e001,V_v21=>inl ((E_a0012,false); idpath)
 | V_v11,V_e010=>inl ((E_a0101,true); idpath)
 | V_e010,V_v11=>inl ((E_a0101,false); idpath)
 | V_v20,V_e010=>inl ((E_a0102,true); idpath)
 | V_e010,V_v20=>inl ((E_a0102,false); idpath)
 | V_v11,V_e011=>inl ((E_a0111,true); idpath)
 | V_e011,V_v11=>inl ((E_a0111,false); idpath)
 | V_v21,V_e011=>inl ((E_a0112,true); idpath)
 | V_e011,V_v21=>inl ((E_a0112,false); idpath)
 | V_v00,V_e100=>inl ((E_a1000,true); idpath)
 | V_e100,V_v00=>inl ((E_a1000,false); idpath)
 | V_v20,V_e100=>inl ((E_a1002,true); idpath)
 | V_e100,V_v20=>inl ((E_a1002,false); idpath)
 | V_v00,V_e101=>inl ((E_a1010,true); idpath)
 | V_e101,V_v00=>inl ((E_a1010,false); idpath)
 | V_v21,V_e101=>inl ((E_a1012,true); idpath)
 | V_e101,V_v21=>inl ((E_a1012,false); idpath)
 | V_v01,V_e110=>inl ((E_a1100,true); idpath)
 | V_e110,V_v01=>inl ((E_a1100,false); idpath)
 | V_v20,V_e110=>inl ((E_a1102,true); idpath)
 | V_e110,V_v20=>inl ((E_a1102,false); idpath)
 | V_v01,V_e111=>inl ((E_a1110,true); idpath)
 | V_e111,V_v01=>inl ((E_a1110,false); idpath)
 | V_v21,V_e111=>inl ((E_a1112,true); idpath)
 | V_e111,V_v21=>inl ((E_a1112,false); idpath)
 | V_v00,V_e200=>inl ((E_a2000,true); idpath)
 | V_e200,V_v00=>inl ((E_a2000,false); idpath)
 | V_v10,V_e200=>inl ((E_a2001,true); idpath)
 | V_e200,V_v10=>inl ((E_a2001,false); idpath)
 | V_v00,V_e201=>inl ((E_a2010,true); idpath)
 | V_e201,V_v00=>inl ((E_a2010,false); idpath)
 | V_v11,V_e201=>inl ((E_a2011,true); idpath)
 | V_e201,V_v11=>inl ((E_a2011,false); idpath)
 | V_v01,V_e210=>inl ((E_a2100,true); idpath)
 | V_e210,V_v01=>inl ((E_a2100,false); idpath)
 | V_v10,V_e210=>inl ((E_a2101,true); idpath)
 | V_e210,V_v10=>inl ((E_a2101,false); idpath)
 | V_v01,V_e211=>inl ((E_a2110,true); idpath)
 | V_e211,V_v01=>inl ((E_a2110,false); idpath)
 | V_v11,V_e211=>inl ((E_a2111,true); idpath)
 | V_e211,V_v11=>inl ((E_a2111,false); idpath)
 | V_e000,V_f000=>inl ((E_b0000,true); idpath)
 | V_f000,V_e000=>inl ((E_b0000,false); idpath)
 | V_v00,V_f000=>inl ((E_c0000,true); idpath)
 | V_f000,V_v00=>inl ((E_c0000,false); idpath)
 | V_e100,V_f000=>inl ((E_b0001,true); idpath)
 | V_f000,V_e100=>inl ((E_b0001,false); idpath)
 | V_v10,V_f000=>inl ((E_c0001,true); idpath)
 | V_f000,V_v10=>inl ((E_c0001,false); idpath)
 | V_e200,V_f000=>inl ((E_b0002,true); idpath)
 | V_f000,V_e200=>inl ((E_b0002,false); idpath)
 | V_v20,V_f000=>inl ((E_c0002,true); idpath)
 | V_f000,V_v20=>inl ((E_c0002,false); idpath)
 | V_e000,V_f100=>inl ((E_b1000,true); idpath)
 | V_f100,V_e000=>inl ((E_b1000,false); idpath)
 | V_v01,V_f100=>inl ((E_c1000,true); idpath)
 | V_f100,V_v01=>inl ((E_c1000,false); idpath)
 | V_e110,V_f100=>inl ((E_b1001,true); idpath)
 | V_f100,V_e110=>inl ((E_b1001,false); idpath)
 | V_v10,V_f100=>inl ((E_c1001,true); idpath)
 | V_f100,V_v10=>inl ((E_c1001,false); idpath)
 | V_e210,V_f100=>inl ((E_b1002,true); idpath)
 | V_f100,V_e210=>inl ((E_b1002,false); idpath)
 | V_v20,V_f100=>inl ((E_c1002,true); idpath)
 | V_f100,V_v20=>inl ((E_c1002,false); idpath)
 | V_e010,V_f010=>inl ((E_b0100,true); idpath)
 | V_f010,V_e010=>inl ((E_b0100,false); idpath)
 | V_v00,V_f010=>inl ((E_c0100,true); idpath)
 | V_f010,V_v00=>inl ((E_c0100,false); idpath)
 | V_e100,V_f010=>inl ((E_b0101,true); idpath)
 | V_f010,V_e100=>inl ((E_b0101,false); idpath)
 | V_v11,V_f010=>inl ((E_c0101,true); idpath)
 | V_f010,V_v11=>inl ((E_c0101,false); idpath)
 | V_e201,V_f010=>inl ((E_b0102,true); idpath)
 | V_f010,V_e201=>inl ((E_b0102,false); idpath)
 | V_v20,V_f010=>inl ((E_c0102,true); idpath)
 | V_f010,V_v20=>inl ((E_c0102,false); idpath)
 | V_e010,V_f110=>inl ((E_b1100,true); idpath)
 | V_f110,V_e010=>inl ((E_b1100,false); idpath)
 | V_v01,V_f110=>inl ((E_c1100,true); idpath)
 | V_f110,V_v01=>inl ((E_c1100,false); idpath)
 | V_e110,V_f110=>inl ((E_b1101,true); idpath)
 | V_f110,V_e110=>inl ((E_b1101,false); idpath)
 | V_v11,V_f110=>inl ((E_c1101,true); idpath)
 | V_f110,V_v11=>inl ((E_c1101,false); idpath)
 | V_e211,V_f110=>inl ((E_b1102,true); idpath)
 | V_f110,V_e211=>inl ((E_b1102,false); idpath)
 | V_v20,V_f110=>inl ((E_c1102,true); idpath)
 | V_f110,V_v20=>inl ((E_c1102,false); idpath)
 | V_e001,V_f001=>inl ((E_b0010,true); idpath)
 | V_f001,V_e001=>inl ((E_b0010,false); idpath)
 | V_v00,V_f001=>inl ((E_c0010,true); idpath)
 | V_f001,V_v00=>inl ((E_c0010,false); idpath)
 | V_e101,V_f001=>inl ((E_b0011,true); idpath)
 | V_f001,V_e101=>inl ((E_b0011,false); idpath)
 | V_v10,V_f001=>inl ((E_c0011,true); idpath)
 | V_f001,V_v10=>inl ((E_c0011,false); idpath)
 | V_e200,V_f001=>inl ((E_b0012,true); idpath)
 | V_f001,V_e200=>inl ((E_b0012,false); idpath)
 | V_v21,V_f001=>inl ((E_c0012,true); idpath)
 | V_f001,V_v21=>inl ((E_c0012,false); idpath)
 | V_e001,V_f101=>inl ((E_b1010,true); idpath)
 | V_f101,V_e001=>inl ((E_b1010,false); idpath)
 | V_v01,V_f101=>inl ((E_c1010,true); idpath)
 | V_f101,V_v01=>inl ((E_c1010,false); idpath)
 | V_e111,V_f101=>inl ((E_b1011,true); idpath)
 | V_f101,V_e111=>inl ((E_b1011,false); idpath)
 | V_v10,V_f101=>inl ((E_c1011,true); idpath)
 | V_f101,V_v10=>inl ((E_c1011,false); idpath)
 | V_e210,V_f101=>inl ((E_b1012,true); idpath)
 | V_f101,V_e210=>inl ((E_b1012,false); idpath)
 | V_v21,V_f101=>inl ((E_c1012,true); idpath)
 | V_f101,V_v21=>inl ((E_c1012,false); idpath)
 | V_e011,V_f011=>inl ((E_b0110,true); idpath)
 | V_f011,V_e011=>inl ((E_b0110,false); idpath)
 | V_v00,V_f011=>inl ((E_c0110,true); idpath)
 | V_f011,V_v00=>inl ((E_c0110,false); idpath)
 | V_e101,V_f011=>inl ((E_b0111,true); idpath)
 | V_f011,V_e101=>inl ((E_b0111,false); idpath)
 | V_v11,V_f011=>inl ((E_c0111,true); idpath)
 | V_f011,V_v11=>inl ((E_c0111,false); idpath)
 | V_e201,V_f011=>inl ((E_b0112,true); idpath)
 | V_f011,V_e201=>inl ((E_b0112,false); idpath)
 | V_v21,V_f011=>inl ((E_c0112,true); idpath)
 | V_f011,V_v21=>inl ((E_c0112,false); idpath)
 | V_e011,V_f111=>inl ((E_b1110,true); idpath)
 | V_f111,V_e011=>inl ((E_b1110,false); idpath)
 | V_v01,V_f111=>inl ((E_c1110,true); idpath)
 | V_f111,V_v01=>inl ((E_c1110,false); idpath)
 | V_e111,V_f111=>inl ((E_b1111,true); idpath)
 | V_f111,V_e111=>inl ((E_b1111,false); idpath)
 | V_v11,V_f111=>inl ((E_c1111,true); idpath)
 | V_f111,V_v11=>inl ((E_c1111,false); idpath)
 | V_e211,V_f111=>inl ((E_b1112,true); idpath)
 | V_f111,V_e211=>inl ((E_b1112,false); idpath)
 | V_v21,V_f111=>inl ((E_c1112,true); idpath)
 | V_f111,V_v21=>inl ((E_c1112,false); idpath)
 | _,_=>inr tt end.

Definition seek (a b : UnitVertex) : (UnitEdge * Bool) + Unit :=
  match find_incident a b with inl hit => inl hit.1 | inr _ => inr tt end.
Local Definition seek_actual (z:UnitEdge*Bool):seek (fst (L.ends F z)) (snd (L.ends F z))=inl z.
Proof. destruct z as [[] []];reflexivity. Defined.
Local Definition in_option (A:Type)(x y:A)(p:@inl A Unit x=inl y):x=y:=
 ap (fun z:A+Unit=>match z with inl v=>v|inr _=>x end) p.
Local Definition seek_inj (a b:UnitEdge*Bool)(p:L.ends F a=L.ends F b):a=b.
Proof. apply in_option. exact ((seek_actual a)^ @ ap (fun z=>seek (fst z) (snd z)) p @ seek_actual b). Defined.
Local Definition vertex_decision (x y : UnitVertex) : (x = y) + (x <> y).
Proof. destruct x, y; first [left; reflexivity | right; discriminate]. Defined.

Local Instance hset_v : IsHSet UnitVertex.
Proof. apply hset_decpaths. exact vertex_decision. Defined.
Definition graph_simple:L.simple F.
Proof. intros v w. apply hprop_allpath. intros [a p] [b q]. apply path_sigma_hprop. exact (seek_inj a b (p@q^)). Defined.
Definition graph_loopless:L.loopless F.
Proof. intros v [[e b] p]. pose (q:=ap fst p @ (ap snd p)^). destruct e,b;discriminate q. Qed.
Local Definition seeks (v w:UnitVertex)(h:L.incident F v w): seek v w=inl h.1 :=
 (ap (fun z=>seek (fst z) (snd z)) h.2)^ @ seek_actual h.1.
Local Definition same (v w : UnitVertex) :=
  if vertex_decision w v then true else false.

Local Definition same_self (v : UnitVertex) : same v v = true.
Proof.
  unfold same. destruct (vertex_decision v v) as [p|n].
  - reflexivity.
  - destruct (n idpath).
Defined.

Local Definition same_eq (v w : UnitVertex) : same v w = true -> w = v.
Proof.
  unfold same. destruct (vertex_decision w v) as [p|n].
  - exact (fun _ => p).
  - intro h. discriminate h.
Defined.
Definition label (v w:UnitVertex):cap_label Bool:=
 if same v w then inl true else match seek v w with inl _=>inr tt|inr _=>inl false end.
Local Definition seek_witness (v w:UnitVertex) (z:UnitEdge*Bool)(p:seek v w=inl z): L.incident F v w.
Proof.
  unfold seek in p. destruct (find_incident v w) as [hit|[]].
  - exact hit.
  - discriminate p.
Qed.
Definition code (v:UnitVertex):L.coding F v (label v).
Proof.
 split; intro w; unfold label; generalize (idpath (same v w)); generalize (same v w) at 1 3;intros [] h.
 - split; intro; [exact (same_eq _ _ h^)|reflexivity].
 - destruct (seek v w) as [u|[]];split; intro p; try discriminate p; destruct p;
   pose (bad:=h @ same_self w); discriminate bad.
 - pose (p:=same_eq _ _ h^). destruct p. split;[discriminate|intro m;destruct (graph_loopless w m)].
 - generalize (idpath (seek v w)); generalize (seek v w) at 1 3. intros [z|[]] q.
   + split; [exact (fun _=> seek_witness _ _ z q^)|reflexivity].
   + split; [discriminate|intro m; pose (bad:=q @ seeks v w m);discriminate bad].
Defined.
Local Definition rank (v : UnitVertex) : Bool + Unit :=
 match v with
 | V_v00 | V_v01 | V_v10 | V_v11 | V_v20 | V_v21 => inl true
 | V_e000 | V_e001 | V_e010 | V_e011 | V_e100 | V_e101 | V_e110 | V_e111 | V_e200 | V_e201 | V_e210 | V_e211 => inl false
 | V_f000 | V_f100 | V_f010 | V_f110 | V_f001 | V_f101 | V_f011 | V_f111 => inr tt
 end.

Local Definition rank_changes (e : UnitEdge) (b : Bool)
  : rank (L.endpoint F e b) <> rank (L.endpoint F e (negb b)).
Proof. destruct b, e; discriminate. Defined.

Local Definition unequal_ranks (v w : UnitVertex) (inc : L.incident F v w)
  : rank v <> rank w.
Proof.
  destruct inc as [[e b] p].
  pose (l := ap (fun pair => rank (fst pair)) p).
  pose (r := ap (fun pair => rank (snd pair)) p).
  exact (fun q => rank_changes e b (l @ q @ r^)).
Defined.

Local Definition ranks_of_triangle (t : flag_triangle F)
  : ((rank (flag_src F (flag_first F t)) = inl true) *
     (rank (flag_tgt F (flag_first F t)) = inl false) *
     (rank (flag_tgt F (flag_last F t)) = inr tt))%type.
Proof. destruct t as [[]|[]]; repeat split; reflexivity. Defined.

Local Definition omits : L.no_common_neighbour F.
Proof.
  intros v t a b c.
  pose (ranks := ranks_of_triangle t).
  pose (first_diff := unequal_ranks _ _ a).
  pose (mid_diff := unequal_ranks _ _ b).
  pose (last_diff := unequal_ranks _ _ c).
  clearbody first_diff mid_diff last_diff.
  destruct (rank v) as [[|]|[]].
  - exact (first_diff (fst (fst ranks))^).
  - exact (mid_diff (snd (fst ranks))^).
  - exact (last_diff (snd ranks)^).
Defined.

Definition edge_ok (v : UnitVertex) : L.edge_fit F (label v)
  := L.coded_edges F v (label v) (code v).
Definition face_ok (v : UnitVertex) : L.face_fit F (label v)
  := L.coded_faces F v (label v) (code v) omits.
End StarTable.
