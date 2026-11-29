From HoTT Require Import Basics Types Truncations.
Require Import FlagCells FlagDisk FlagParity SignedFlags.
Require ChamberDual ChamberSigns MarkedDual.
Local Open Scope path_scope.
Module ChamberIncidences.
Module D:=ChamberDual.ChamberDual.
Module M:=MarkedDual.MarkedDual.
Module C:=ChamberSigns.ChamberSigns.
Definition closed {F E:Type}(side:F->D.slot->E)(pos:F->Bool):=forall e:E,
 merely {u:F & {v:F & {p:D.pair side pos u v & D.shared p=e}}}.
Local Notation NP:=full_presentation.
Local Definition incidence (e:UnitEdge):flag_triangle NP*(flag_triangle NP*D.slot):=match e with
 | E_a0001=>(inr tt,(inl F_t10001,inl true))
 | E_a0002=>(inl F_t00002,(inl F_t10002,inl true))
 | E_a0011=>(inl F_t00101,(inl F_t10101,inl true))
 | E_a0012=>(inl F_t00102,(inl F_t10102,inl true))
 | E_a0101=>(inl F_t01001,(inl F_t11001,inl true))
 | E_a0102=>(inl F_t01002,(inl F_t11002,inl true))
 | E_a0111=>(inl F_t01101,(inl F_t11101,inl true))
 | E_a0112=>(inl F_t01102,(inl F_t11102,inl true))
 | E_a1000=>(inl F_t00010,(inl F_t01010,inl true))
 | E_a1002=>(inl F_t00012,(inl F_t01012,inl true))
 | E_a1010=>(inl F_t00110,(inl F_t01110,inl true))
 | E_a1012=>(inl F_t00112,(inl F_t01112,inl true))
 | E_a1100=>(inl F_t10010,(inl F_t11010,inl true))
 | E_a1102=>(inl F_t10012,(inl F_t11012,inl true))
 | E_a1110=>(inl F_t10110,(inl F_t11110,inl true))
 | E_a1112=>(inl F_t10112,(inl F_t11112,inl true))
 | E_a2000=>(inl F_t00020,(inl F_t00120,inl true))
 | E_a2001=>(inl F_t00021,(inl F_t00121,inl true))
 | E_a2010=>(inl F_t01020,(inl F_t01120,inl true))
 | E_a2011=>(inl F_t01021,(inl F_t01121,inl true))
 | E_a2100=>(inl F_t10020,(inl F_t10120,inl true))
 | E_a2101=>(inl F_t10021,(inl F_t10121,inl true))
 | E_a2110=>(inl F_t11020,(inl F_t11120,inl true))
 | E_a2111=>(inl F_t11021,(inl F_t11121,inl true))
 | E_b0000=>(inr tt,(inl F_t00002,inl false))
 | E_c0000=>(inl F_t00010,(inl F_t00020,inr tt))
 | E_b0001=>(inl F_t00010,(inl F_t00012,inl false))
 | E_c0001=>(inr tt,(inl F_t00021,inr tt))
 | E_b0002=>(inl F_t00020,(inl F_t00021,inl false))
 | E_c0002=>(inl F_t00002,(inl F_t00012,inr tt))
 | E_b1000=>(inl F_t10001,(inl F_t10002,inl false))
 | E_c1000=>(inl F_t10010,(inl F_t10020,inr tt))
 | E_b1001=>(inl F_t10010,(inl F_t10012,inl false))
 | E_c1001=>(inl F_t10001,(inl F_t10021,inr tt))
 | E_b1002=>(inl F_t10020,(inl F_t10021,inl false))
 | E_c1002=>(inl F_t10002,(inl F_t10012,inr tt))
 | E_b0100=>(inl F_t01001,(inl F_t01002,inl false))
 | E_c0100=>(inl F_t01010,(inl F_t01020,inr tt))
 | E_b0101=>(inl F_t01010,(inl F_t01012,inl false))
 | E_c0101=>(inl F_t01001,(inl F_t01021,inr tt))
 | E_b0102=>(inl F_t01020,(inl F_t01021,inl false))
 | E_c0102=>(inl F_t01002,(inl F_t01012,inr tt))
 | E_b1100=>(inl F_t11001,(inl F_t11002,inl false))
 | E_c1100=>(inl F_t11010,(inl F_t11020,inr tt))
 | E_b1101=>(inl F_t11010,(inl F_t11012,inl false))
 | E_c1101=>(inl F_t11001,(inl F_t11021,inr tt))
 | E_b1102=>(inl F_t11020,(inl F_t11021,inl false))
 | E_c1102=>(inl F_t11002,(inl F_t11012,inr tt))
 | E_b0010=>(inl F_t00101,(inl F_t00102,inl false))
 | E_c0010=>(inl F_t00110,(inl F_t00120,inr tt))
 | E_b0011=>(inl F_t00110,(inl F_t00112,inl false))
 | E_c0011=>(inl F_t00101,(inl F_t00121,inr tt))
 | E_b0012=>(inl F_t00120,(inl F_t00121,inl false))
 | E_c0012=>(inl F_t00102,(inl F_t00112,inr tt))
 | E_b1010=>(inl F_t10101,(inl F_t10102,inl false))
 | E_c1010=>(inl F_t10110,(inl F_t10120,inr tt))
 | E_b1011=>(inl F_t10110,(inl F_t10112,inl false))
 | E_c1011=>(inl F_t10101,(inl F_t10121,inr tt))
 | E_b1012=>(inl F_t10120,(inl F_t10121,inl false))
 | E_c1012=>(inl F_t10102,(inl F_t10112,inr tt))
 | E_b0110=>(inl F_t01101,(inl F_t01102,inl false))
 | E_c0110=>(inl F_t01110,(inl F_t01120,inr tt))
 | E_b0111=>(inl F_t01110,(inl F_t01112,inl false))
 | E_c0111=>(inl F_t01101,(inl F_t01121,inr tt))
 | E_b0112=>(inl F_t01120,(inl F_t01121,inl false))
 | E_c0112=>(inl F_t01102,(inl F_t01112,inr tt))
 | E_b1110=>(inl F_t11101,(inl F_t11102,inl false))
 | E_c1110=>(inl F_t11110,(inl F_t11120,inr tt))
 | E_b1111=>(inl F_t11110,(inl F_t11112,inl false))
 | E_c1111=>(inl F_t11101,(inl F_t11121,inr tt))
 | E_b1112=>(inl F_t11120,(inl F_t11121,inl false))
 | E_c1112=>(inl F_t11102,(inl F_t11112,inr tt))
 end.
Local Definition u e:=fst(incidence e).
Local Definition v e:=fst(snd(incidence e)).
Local Definition port e:=snd(snd(incidence e)).
Local Definition touch e (f:flag_triangle NP):=orb (same_face (u e) f) (same_face (v e) f).
Local Definition check (e:UnitEdge)(f:flag_triangle NP):
 (same_edge e (flag_first NP f),(same_edge e (flag_last NP f),same_edge e (flag_long NP f)))=
 FlagParity.incidence_mask (port e) (touch e f).
Proof. destruct e;destruct f as [[]|[]];reflexivity. Qed.
Local Definition bitcheck e f k: D.bit k(FlagParity.incidence_mask (port e)(touch e f))=
 same_edge e (D.side_at NP f k).
Proof. refine(ap (D.bit k) (check e f)^ @ _). destruct k as [[|]|[]];reflexivity. Defined.
Local Definition numeric_pair (e:UnitEdge):D.pair (D.side_at NP) C.nsign (u e)(v e).
Proof.
 snapply D.Build_pair;[exact e|exact(port e)|destruct e;reflexivity|destruct e;reflexivity|destruct e;reflexivity|].
 intros f k m. pose(h:=D.mask_true _ _ _ (bitcheck e f k @ ap (same_edge e) m @ D.edge_self _)).
 destruct(D.orb_true _ _ (fst h)) as [j|j];split;[left| |right|];try exact(snd h);apply C.D.sat_eq;exact j.
Defined.
Definition numeric:closed (D.side_at NP) C.nsign:=fun e=>tr (u e;(v e;(numeric_pair e;1))).
Local Definition transport_closed {P Q:FlagPresentation}(r:P=Q)(s:flag_triangle P->Bool):
 closed (D.side_at P) s -> closed (D.side_at Q) (transport (fun P=>flag_triangle P->Bool) r s).
Proof. destruct r;exact idmap. Defined.
Definition all_edges `{Univalence}(t:C.R.base):closed (D.side_at (C.F.presentation t))(C.positive t).
Proof.
 destruct t as [t p]. strip_truncations. destruct p. pose(q:=C.D.number_path).
 assert (e:transport (fun P=>flag_triangle P->Bool) q C.nsign=C.positive C.R.origin).
 { apply path_forall;equiv_intro C.D.frame_equiv f. exact(D.move_value q _ f @ (C.number_sign f)^). }
 rewrite <-e. exact(transport_closed q _ numeric).
Defined.
Definition global {I:Type} (P:I->FlagPresentation)(pos:forall i,flag_triangle(P i)->Bool)
 (c:forall i,closed(D.side_at(P i))(pos i)):closed (M.side P) (M.positive P pos).
Proof.
 intros [i e]. pose proof (c i e) as h. strip_truncations. destruct h as [u [v [p r]]].
 apply tr. exists(i;u),(i;v),(M.lift_pair P pos i u v p). destruct p;cbn in r;destruct r;reflexivity.
Defined.
End ChamberIncidences.
