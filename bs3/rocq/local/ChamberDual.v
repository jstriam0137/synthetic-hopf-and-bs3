From HoTT Require Import Basics Types Truncations.
Require Import FlagCells FlagDisk FlagParity SignedFlags.
Require ChamberSigns RotationDegree.
Local Open Scope path_scope.
Module ChamberDual.
Definition slot:=(Bool+Unit)%type.
Definition side_at (P:FlagPresentation)(d:flag_triangle P)(j:slot):flag_edge P:=
 match j with inl true=>flag_first P d|inl false=>flag_last P d|inr _=>flag_long P d end.
Record pair {F E:Type}(side:F->slot->E)(positive:F->Bool)(u v:F):Type := {
 shared:E; position:slot;
 positive_opposite:positive u=negb(positive v);
 left_hit:side u position=shared;
 right_hit:side v position=shared;
 all_hits:forall f k,side f k=shared -> ((u=f)+(v=f))* (k=position)
}.
Arguments pair {F E} side positive u v.
Arguments shared {F E side positive u v} _.
Arguments position {F E side positive u v} _.
Arguments left_hit {F E side positive u v} _.
Arguments right_hit {F E side positive u v} _.
Arguments all_hits {F E side positive u v} _ _ _ _.
Arguments positive_opposite {F E side positive u v} _.
Definition negneg (b:Bool):negb(negb b)=b. Proof. destruct b;reflexivity. Defined.
Definition swap {F E side positive u v} (p:@pair F E side positive u v):pair side positive v u.
Proof. destruct p as [e j h l r k]. snapply Build_pair; [exact e|exact j| |exact r|exact l|].
 - exact ((negneg _)^ @ ap negb h^).
 - intros f i m. destruct (k f i m) as [[p|q] h']. 
   + exact (inr p,h').
   + exact (inl q,h').
Defined.
Inductive walk {F E:Type} {side:F->slot->E}{pos:F->Bool} (r:F):F->Type:=
 | stay:walk r r | next:forall {u v},pair side pos u v->walk r v->walk r u.
Arguments stay {F E side pos r}.
Arguments next {F E side pos r u v} _ _.
Definition chain {F E s p u v w}(a:@walk F E s p v u)(b:@walk F E s p w v):@walk F E s p w u.
Proof. induction a as [|a c k t ih];[exact b|exact (next k ih)]. Defined.
Definition reverse {F E s p u v}(a:@walk F E s p v u):@walk F E s p u v.
Proof. induction a as [|a c k t ih]; [exact stay|exact (chain ih (next (swap k) stay))]. Defined.
Definition connected (P:FlagPresentation)(pos:flag_triangle P->Bool):=
 forall f g,merely (@walk _ _ (side_at P) pos f g).
Section Numeric.
Local Notation P:=full_presentation.
Local Notation nsign:=ChamberSigns.ChamberSigns.nsign.
Local Definition bit (j:slot)(t:Bool*(Bool*Bool)):=match j with inl true=>fst t|inl false=>fst(snd t)|inr _=>snd(snd t) end.
Local Definition mask_true (j k:slot)(v:Bool):bit k (FlagParity.incidence_mask j v)=true -> (v=true)*(k=j).
Proof. destruct j as [[|]|[]],k as [[|]|[]],v; intro e;first [split;reflexivity|discriminate e]. Defined.
Local Definition lookup (d:DiskFace)(f:flag_triangle P)(k:slot):
 bit k (FlagParity.incidence_mask (FlagParity.position d) (FlagParity.touches d f))=same_edge (FlagParity.common_edge d) (side_at P f k).
Proof. refine (ap (bit k) (FlagParity.incidence_check d f)^ @ _). destruct k as [[|]|[]];reflexivity. Defined.
Local Definition edge_self (e:UnitEdge):same_edge e e=true.
Proof. destruct e;reflexivity. Qed.
Local Definition orb_true (x y:Bool):orb x y=true->(x=true)+(y=true).
Proof. destruct x,y;intro p;first [left;reflexivity|right;reflexivity|discriminate p]. Defined.
Local Definition tree_side (d:DiskFace):pair (side_at P) nsign (inl d) (FlagParity.parent d).
Proof. snapply Build_pair.
 - exact (FlagParity.common_edge d).
 - exact (FlagParity.position d).
 - destruct d;reflexivity.
 - destruct d;reflexivity.
 - destruct d;reflexivity.
 - intros f k m.
   pose (h:=mask_true _ _ _ (lookup d f k @ ap (same_edge (FlagParity.common_edge d)) m @ edge_self _)).
   destruct (orb_true _ _ (fst h)) as [p|p];split;[left| |right|];try exact (snd h);apply RotationDegree.RotationDegree.sat_eq;exact p.
Defined.
Local Definition tree (d:flag_triangle P):@walk _ _ (side_at P) nsign (inr tt) d.
Proof. destruct d as [[]|[]].
 - exact (next (tree_side F_t00002) stay).
 - exact (next (tree_side F_t00010) (next (tree_side F_t00012) (next (tree_side F_t00002) stay))).
 - exact (next (tree_side F_t00012) (next (tree_side F_t00002) stay)).
 - exact (next (tree_side F_t00020) (next (tree_side F_t00021) stay)).
 - exact (next (tree_side F_t00021) stay).
 - exact (next (tree_side F_t10001) stay).
 - exact (next (tree_side F_t10002) (next (tree_side F_t10001) stay)).
 - exact (next (tree_side F_t10010) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay)))).
 - exact (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay))).
 - exact (next (tree_side F_t10020) (next (tree_side F_t10021) (next (tree_side F_t10001) stay))).
 - exact (next (tree_side F_t10021) (next (tree_side F_t10001) stay)).
 - exact (next (tree_side F_t01001) (next (tree_side F_t01002) (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay))))).
 - exact (next (tree_side F_t01002) (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay)))).
 - exact (next (tree_side F_t01010) (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay)))).
 - exact (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay))).
 - exact (next (tree_side F_t01020) (next (tree_side F_t01010) (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay))))).
 - exact (next (tree_side F_t01021) (next (tree_side F_t01020) (next (tree_side F_t01010) (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay)))))).
 - exact (next (tree_side F_t11001) (next (tree_side F_t11002) (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay)))))).
 - exact (next (tree_side F_t11002) (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay))))).
 - exact (next (tree_side F_t11010) (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay))))).
 - exact (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay)))).
 - exact (next (tree_side F_t11020) (next (tree_side F_t11010) (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay)))))).
 - exact (next (tree_side F_t11021) (next (tree_side F_t11020) (next (tree_side F_t11010) (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay))))))).
 - exact (next (tree_side F_t00101) (next (tree_side F_t00121) (next (tree_side F_t00021) stay))).
 - exact (next (tree_side F_t00102) (next (tree_side F_t00101) (next (tree_side F_t00121) (next (tree_side F_t00021) stay)))).
 - exact (next (tree_side F_t00110) (next (tree_side F_t00120) (next (tree_side F_t00121) (next (tree_side F_t00021) stay)))).
 - exact (next (tree_side F_t00112) (next (tree_side F_t00110) (next (tree_side F_t00120) (next (tree_side F_t00121) (next (tree_side F_t00021) stay))))).
 - exact (next (tree_side F_t00120) (next (tree_side F_t00121) (next (tree_side F_t00021) stay))).
 - exact (next (tree_side F_t00121) (next (tree_side F_t00021) stay)).
 - exact (next (tree_side F_t10101) (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay)))).
 - exact (next (tree_side F_t10102) (next (tree_side F_t10101) (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay))))).
 - exact (next (tree_side F_t10110) (next (tree_side F_t10120) (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay))))).
 - exact (next (tree_side F_t10112) (next (tree_side F_t10110) (next (tree_side F_t10120) (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay)))))).
 - exact (next (tree_side F_t10120) (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay)))).
 - exact (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay))).
 - exact (next (tree_side F_t01101) (next (tree_side F_t01121) (next (tree_side F_t01120) (next (tree_side F_t01020) (next (tree_side F_t01010) (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay)))))))).
 - exact (next (tree_side F_t01102) (next (tree_side F_t01112) (next (tree_side F_t01110) (next (tree_side F_t00110) (next (tree_side F_t00120) (next (tree_side F_t00121) (next (tree_side F_t00021) stay))))))).
 - exact (next (tree_side F_t01110) (next (tree_side F_t00110) (next (tree_side F_t00120) (next (tree_side F_t00121) (next (tree_side F_t00021) stay))))).
 - exact (next (tree_side F_t01112) (next (tree_side F_t01110) (next (tree_side F_t00110) (next (tree_side F_t00120) (next (tree_side F_t00121) (next (tree_side F_t00021) stay)))))).
 - exact (next (tree_side F_t01120) (next (tree_side F_t01020) (next (tree_side F_t01010) (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay)))))).
 - exact (next (tree_side F_t01121) (next (tree_side F_t01120) (next (tree_side F_t01020) (next (tree_side F_t01010) (next (tree_side F_t01012) (next (tree_side F_t00012) (next (tree_side F_t00002) stay))))))).
 - exact (next (tree_side F_t11101) (next (tree_side F_t11121) (next (tree_side F_t11120) (next (tree_side F_t11020) (next (tree_side F_t11010) (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay))))))))).
 - exact (next (tree_side F_t11102) (next (tree_side F_t11112) (next (tree_side F_t11110) (next (tree_side F_t10110) (next (tree_side F_t10120) (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay)))))))).
 - exact (next (tree_side F_t11110) (next (tree_side F_t10110) (next (tree_side F_t10120) (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay)))))).
 - exact (next (tree_side F_t11112) (next (tree_side F_t11110) (next (tree_side F_t10110) (next (tree_side F_t10120) (next (tree_side F_t10121) (next (tree_side F_t10021) (next (tree_side F_t10001) stay))))))).
 - exact (next (tree_side F_t11120) (next (tree_side F_t11020) (next (tree_side F_t11010) (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay))))))).
 - exact (next (tree_side F_t11121) (next (tree_side F_t11120) (next (tree_side F_t11020) (next (tree_side F_t11010) (next (tree_side F_t11012) (next (tree_side F_t10012) (next (tree_side F_t10002) (next (tree_side F_t10001) stay)))))))).
 - exact stay.
Defined.
Definition number_connected:connected full_presentation nsign :=
 fun f g=>tr (chain (tree g) (reverse (tree f))).
End Numeric.
Definition move_connected {P Q:FlagPresentation}(r:P=Q)(s:flag_triangle P->Bool): connected P s -> connected Q (transport (fun P=>flag_triangle P->Bool) r s).
Proof. destruct r;exact idmap. Defined.
Definition move_value {P Q:FlagPresentation}(r:P=Q)(s:flag_triangle P->Bool)(f:flag_triangle P):transport (fun P=>flag_triangle P->Bool) r s (equiv_path _ _ (ap flag_triangle r) f)=s f.
Proof. destruct r;reflexivity. Defined.
Definition local_connected `{Univalence}(T:ChamberSigns.ChamberSigns.R.base):
 connected (ChamberSigns.ChamberSigns.F.presentation T) (ChamberSigns.ChamberSigns.positive T).
Proof.
 destruct T as [T p]. strip_truncations. destruct p.
 pose (q:=RotationDegree.RotationDegree.number_path).
 assert (u:transport (fun P=>flag_triangle P->Bool) q ChamberSigns.ChamberSigns.nsign=ChamberSigns.ChamberSigns.positive RotationDegree.RotationDegree.R.origin).
 { apply path_forall. equiv_intro RotationDegree.RotationDegree.frame_equiv f.
   refine (_ @ (ChamberSigns.ChamberSigns.number_sign f)^).
   exact (move_value q _ f). }
 rewrite <-u. exact (move_connected q _ number_connected).
Defined.
End ChamberDual.
