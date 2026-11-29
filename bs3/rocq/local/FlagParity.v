From HoTT Require Import Basics Types Truncations.
Require Import FlagCells FlagDisk FlagOrientation.
Local Open Scope path_scope.

Definition same_face (a b:flag_triangle full_presentation):Bool := match a,b with
 | inr tt, inr tt => true
 | inl F_t00002, inl F_t00002 => true
 | inl F_t00010, inl F_t00010 => true
 | inl F_t00012, inl F_t00012 => true
 | inl F_t00020, inl F_t00020 => true
 | inl F_t00021, inl F_t00021 => true
 | inl F_t10001, inl F_t10001 => true
 | inl F_t10002, inl F_t10002 => true
 | inl F_t10010, inl F_t10010 => true
 | inl F_t10012, inl F_t10012 => true
 | inl F_t10020, inl F_t10020 => true
 | inl F_t10021, inl F_t10021 => true
 | inl F_t01001, inl F_t01001 => true
 | inl F_t01002, inl F_t01002 => true
 | inl F_t01010, inl F_t01010 => true
 | inl F_t01012, inl F_t01012 => true
 | inl F_t01020, inl F_t01020 => true
 | inl F_t01021, inl F_t01021 => true
 | inl F_t11001, inl F_t11001 => true
 | inl F_t11002, inl F_t11002 => true
 | inl F_t11010, inl F_t11010 => true
 | inl F_t11012, inl F_t11012 => true
 | inl F_t11020, inl F_t11020 => true
 | inl F_t11021, inl F_t11021 => true
 | inl F_t00101, inl F_t00101 => true
 | inl F_t00102, inl F_t00102 => true
 | inl F_t00110, inl F_t00110 => true
 | inl F_t00112, inl F_t00112 => true
 | inl F_t00120, inl F_t00120 => true
 | inl F_t00121, inl F_t00121 => true
 | inl F_t10101, inl F_t10101 => true
 | inl F_t10102, inl F_t10102 => true
 | inl F_t10110, inl F_t10110 => true
 | inl F_t10112, inl F_t10112 => true
 | inl F_t10120, inl F_t10120 => true
 | inl F_t10121, inl F_t10121 => true
 | inl F_t01101, inl F_t01101 => true
 | inl F_t01102, inl F_t01102 => true
 | inl F_t01110, inl F_t01110 => true
 | inl F_t01112, inl F_t01112 => true
 | inl F_t01120, inl F_t01120 => true
 | inl F_t01121, inl F_t01121 => true
 | inl F_t11101, inl F_t11101 => true
 | inl F_t11102, inl F_t11102 => true
 | inl F_t11110, inl F_t11110 => true
 | inl F_t11112, inl F_t11112 => true
 | inl F_t11120, inl F_t11120 => true
 | inl F_t11121, inl F_t11121 => true
 | _,_=>false end.
 
Definition same_edge (a b:UnitEdge):Bool := match a,b with
 | E_a0001, E_a0001 => true
 | E_a0002, E_a0002 => true
 | E_a0011, E_a0011 => true
 | E_a0012, E_a0012 => true
 | E_a0101, E_a0101 => true
 | E_a0102, E_a0102 => true
 | E_a0111, E_a0111 => true
 | E_a0112, E_a0112 => true
 | E_a1000, E_a1000 => true
 | E_a1002, E_a1002 => true
 | E_a1010, E_a1010 => true
 | E_a1012, E_a1012 => true
 | E_a1100, E_a1100 => true
 | E_a1102, E_a1102 => true
 | E_a1110, E_a1110 => true
 | E_a1112, E_a1112 => true
 | E_a2000, E_a2000 => true
 | E_a2001, E_a2001 => true
 | E_a2010, E_a2010 => true
 | E_a2011, E_a2011 => true
 | E_a2100, E_a2100 => true
 | E_a2101, E_a2101 => true
 | E_a2110, E_a2110 => true
 | E_a2111, E_a2111 => true
 | E_b0000, E_b0000 => true
 | E_c0000, E_c0000 => true
 | E_b0001, E_b0001 => true
 | E_c0001, E_c0001 => true
 | E_b0002, E_b0002 => true
 | E_c0002, E_c0002 => true
 | E_b1000, E_b1000 => true
 | E_c1000, E_c1000 => true
 | E_b1001, E_b1001 => true
 | E_c1001, E_c1001 => true
 | E_b1002, E_b1002 => true
 | E_c1002, E_c1002 => true
 | E_b0100, E_b0100 => true
 | E_c0100, E_c0100 => true
 | E_b0101, E_b0101 => true
 | E_c0101, E_c0101 => true
 | E_b0102, E_b0102 => true
 | E_c0102, E_c0102 => true
 | E_b1100, E_b1100 => true
 | E_c1100, E_c1100 => true
 | E_b1101, E_b1101 => true
 | E_c1101, E_c1101 => true
 | E_b1102, E_b1102 => true
 | E_c1102, E_c1102 => true
 | E_b0010, E_b0010 => true
 | E_c0010, E_c0010 => true
 | E_b0011, E_b0011 => true
 | E_c0011, E_c0011 => true
 | E_b0012, E_b0012 => true
 | E_c0012, E_c0012 => true
 | E_b1010, E_b1010 => true
 | E_c1010, E_c1010 => true
 | E_b1011, E_b1011 => true
 | E_c1011, E_c1011 => true
 | E_b1012, E_b1012 => true
 | E_c1012, E_c1012 => true
 | E_b0110, E_b0110 => true
 | E_c0110, E_c0110 => true
 | E_b0111, E_b0111 => true
 | E_c0111, E_c0111 => true
 | E_b0112, E_b0112 => true
 | E_c0112, E_c0112 => true
 | E_b1110, E_b1110 => true
 | E_c1110, E_c1110 => true
 | E_b1111, E_b1111 => true
 | E_c1111, E_c1111 => true
 | E_b1112, E_b1112 => true
 | E_c1112, E_c1112 => true
 | _,_=>false end.

Local Definition parent (f:DiskFace) : flag_triangle full_presentation := match f with
 | F_t00002 => inr tt
 | F_t00010 => inl F_t00012
 | F_t00012 => inl F_t00002
 | F_t00020 => inl F_t00021
 | F_t00021 => inr tt
 | F_t10001 => inr tt
 | F_t10002 => inl F_t10001
 | F_t10010 => inl F_t10012
 | F_t10012 => inl F_t10002
 | F_t10020 => inl F_t10021
 | F_t10021 => inl F_t10001
 | F_t01001 => inl F_t01002
 | F_t01002 => inl F_t01012
 | F_t01010 => inl F_t01012
 | F_t01012 => inl F_t00012
 | F_t01020 => inl F_t01010
 | F_t01021 => inl F_t01020
 | F_t11001 => inl F_t11002
 | F_t11002 => inl F_t11012
 | F_t11010 => inl F_t11012
 | F_t11012 => inl F_t10012
 | F_t11020 => inl F_t11010
 | F_t11021 => inl F_t11020
 | F_t00101 => inl F_t00121
 | F_t00102 => inl F_t00101
 | F_t00110 => inl F_t00120
 | F_t00112 => inl F_t00110
 | F_t00120 => inl F_t00121
 | F_t00121 => inl F_t00021
 | F_t10101 => inl F_t10121
 | F_t10102 => inl F_t10101
 | F_t10110 => inl F_t10120
 | F_t10112 => inl F_t10110
 | F_t10120 => inl F_t10121
 | F_t10121 => inl F_t10021
 | F_t01101 => inl F_t01121
 | F_t01102 => inl F_t01112
 | F_t01110 => inl F_t00110
 | F_t01112 => inl F_t01110
 | F_t01120 => inl F_t01020
 | F_t01121 => inl F_t01120
 | F_t11101 => inl F_t11121
 | F_t11102 => inl F_t11112
 | F_t11110 => inl F_t10110
 | F_t11112 => inl F_t11110
 | F_t11120 => inl F_t11020
 | F_t11121 => inl F_t11120
 end.

Local Definition common_edge (f:DiskFace) : UnitEdge := match f with
 | F_t00002 => E_b0000
 | F_t00010 => E_b0001
 | F_t00012 => E_c0002
 | F_t00020 => E_b0002
 | F_t00021 => E_c0001
 | F_t10001 => E_a0001
 | F_t10002 => E_b1000
 | F_t10010 => E_b1001
 | F_t10012 => E_c1002
 | F_t10020 => E_b1002
 | F_t10021 => E_c1001
 | F_t01001 => E_b0100
 | F_t01002 => E_c0102
 | F_t01010 => E_b0101
 | F_t01012 => E_a1002
 | F_t01020 => E_c0100
 | F_t01021 => E_b0102
 | F_t11001 => E_b1100
 | F_t11002 => E_c1102
 | F_t11010 => E_b1101
 | F_t11012 => E_a1102
 | F_t11020 => E_c1100
 | F_t11021 => E_b1102
 | F_t00101 => E_c0011
 | F_t00102 => E_b0010
 | F_t00110 => E_c0010
 | F_t00112 => E_b0011
 | F_t00120 => E_b0012
 | F_t00121 => E_a2001
 | F_t10101 => E_c1011
 | F_t10102 => E_b1010
 | F_t10110 => E_c1010
 | F_t10112 => E_b1011
 | F_t10120 => E_b1012
 | F_t10121 => E_a2101
 | F_t01101 => E_c0111
 | F_t01102 => E_c0112
 | F_t01110 => E_a1010
 | F_t01112 => E_b0111
 | F_t01120 => E_a2010
 | F_t01121 => E_b0112
 | F_t11101 => E_c1111
 | F_t11102 => E_c1112
 | F_t11110 => E_a1110
 | F_t11112 => E_b1111
 | F_t11120 => E_a2110
 | F_t11121 => E_b1112
 end.

Local Definition position (f:DiskFace) : (Bool+Unit)%type := match f with
 | F_t00002 => inl false
 | F_t00010 => inl false
 | F_t00012 => inr tt
 | F_t00020 => inl false
 | F_t00021 => inr tt
 | F_t10001 => inl true
 | F_t10002 => inl false
 | F_t10010 => inl false
 | F_t10012 => inr tt
 | F_t10020 => inl false
 | F_t10021 => inr tt
 | F_t01001 => inl false
 | F_t01002 => inr tt
 | F_t01010 => inl false
 | F_t01012 => inl true
 | F_t01020 => inr tt
 | F_t01021 => inl false
 | F_t11001 => inl false
 | F_t11002 => inr tt
 | F_t11010 => inl false
 | F_t11012 => inl true
 | F_t11020 => inr tt
 | F_t11021 => inl false
 | F_t00101 => inr tt
 | F_t00102 => inl false
 | F_t00110 => inr tt
 | F_t00112 => inl false
 | F_t00120 => inl false
 | F_t00121 => inl true
 | F_t10101 => inr tt
 | F_t10102 => inl false
 | F_t10110 => inr tt
 | F_t10112 => inl false
 | F_t10120 => inl false
 | F_t10121 => inl true
 | F_t01101 => inr tt
 | F_t01102 => inr tt
 | F_t01110 => inl true
 | F_t01112 => inl false
 | F_t01120 => inl true
 | F_t01121 => inl false
 | F_t11101 => inr tt
 | F_t11102 => inr tt
 | F_t11110 => inl true
 | F_t11112 => inl false
 | F_t11120 => inl true
 | F_t11121 => inl false
 end.


Definition odd_chamber (f:flag_triangle full_presentation) := match f with
 | inr tt => false
 | inl F_t00002 => true
 | inl F_t00010 => true
 | inl F_t00012 => false
 | inl F_t00020 => false
 | inl F_t00021 => true
 | inl F_t10001 => true
 | inl F_t10002 => false
 | inl F_t10010 => false
 | inl F_t10012 => true
 | inl F_t10020 => true
 | inl F_t10021 => false
 | inl F_t01001 => true
 | inl F_t01002 => false
 | inl F_t01010 => false
 | inl F_t01012 => true
 | inl F_t01020 => true
 | inl F_t01021 => false
 | inl F_t11001 => false
 | inl F_t11002 => true
 | inl F_t11010 => true
 | inl F_t11012 => false
 | inl F_t11020 => false
 | inl F_t11021 => true
 | inl F_t00101 => true
 | inl F_t00102 => false
 | inl F_t00110 => false
 | inl F_t00112 => true
 | inl F_t00120 => true
 | inl F_t00121 => false
 | inl F_t10101 => false
 | inl F_t10102 => true
 | inl F_t10110 => true
 | inl F_t10112 => false
 | inl F_t10120 => false
 | inl F_t10121 => true
 | inl F_t01101 => false
 | inl F_t01102 => true
 | inl F_t01110 => true
 | inl F_t01112 => false
 | inl F_t01120 => false
 | inl F_t01121 => true
 | inl F_t11101 => true
 | inl F_t11102 => false
 | inl F_t11110 => false
 | inl F_t11112 => true
 | inl F_t11120 => true
 | inl F_t11121 => false
 end.
Local Definition incidence_mask (slot:Bool+Unit) (hit:Bool) :=
 match slot with inl true => (hit,(false,false)) | inl false => (false,(hit,false)) | inr _ => (false,(false,hit)) end.
Local Definition touches d f := orb (same_face (inl d) f) (same_face (parent d) f).
Local Definition incidence_check (d:DiskFace) (f:flag_triangle full_presentation) :
 (same_edge (common_edge d) (flag_first full_presentation f),
  (same_edge (common_edge d) (flag_last full_presentation f), same_edge (common_edge d) (flag_long full_presentation f))) =
 incidence_mask (position d) (touches d f).
Proof. destruct d; destruct f as [[]|[]]; reflexivity. Qed.
Local Definition separate_ends (d:DiskFace) (f:flag_triangle full_presentation) :
 andb (same_face (inl d) f) (same_face (parent d) f) = false.
Proof. destruct d; destruct f as [[]|[]]; reflexivity. Qed.

Local Definition change_at {Y} (y:Y) (u:idpath y=idpath y) (s:Bool+Unit) :=
 match s with inl true => FlagOrientation.lift0 y u | inl false => FlagOrientation.lift1 y u | inr _=>FlagOrientation.lift2 y u end.
Local Definition weight {Y} (y:Y) (u:idpath y=idpath y) s (b:Bool) := if b then change_at y u s else 1.
Local Definition plain_word {Y} {y:Y} (p q r:y=y) := p @ 1 @ q @ 1 @ r^ @ 1.
Local Definition check_word {Y} (y:Y) (u:idpath y=idpath y) (s:Bool+Unit) (hit:Bool) :
 FlagOrientation.ap3 (@plain_word _ y) (weight y u s (fst (incidence_mask s hit)))
    (weight y u s (fst (snd (incidence_mask s hit)))) (weight y u s (snd (snd (incidence_mask s hit))))
  = (1 @ (if hit then u else 1) @ 1).
Proof.
 destruct s as [[|]|[]],hit; try reflexivity.
 all: cbn -[FlagOrientation.lift0 FlagOrientation.lift1 FlagOrientation.lift2 FlagOrientation.ap3];
    rewrite !concat_1p, !concat_p1.
 all: first [refine (FlagOrientation.ap3_left _ _ _ _ @ FlagOrientation.lift0_beta y u)
    | refine (FlagOrientation.ap3_mid _ _ _ _ @ FlagOrientation.lift1_beta y u)
    | refine (FlagOrientation.ap3_right _ _ _ _ @ FlagOrientation.lift2_beta y u)].
Defined.

Local Definition crosses_face `{Funext} {Y} (y:Y) (u:idpath y=idpath y) (d:DiskFace) (f:flag_triangle full_presentation) :
 ap (fun k=>triangle_word full_presentation (const y) k f)
   (path_forall _ _ (fun e=>weight y u (position d) (same_edge (common_edge d) e))) =
 FlagOrientation.constant_filling full_presentation y f @ (if touches d f then u else 1)
  @ (FlagOrientation.constant_filling full_presentation y f)^.
Proof.
 rewrite FlagOrientation.word_on_edge_path, !apD10_path_forall.
 pose (q:=incidence_check d f).
 pose (lhs_mask := fun a:Bool*(Bool*Bool) => FlagOrientation.ap3 (FlagOrientation.word_on_three full_presentation y f)
             (weight y u (position d) (fst a)) (weight y u (position d) (fst (snd a)))
             (weight y u (position d) (snd (snd a)))).
 refine (ap lhs_mask q @ _). destruct f as [[]|[]]; apply check_word.
Defined.
Local Definition one_slide `{Funext} {Y} (y:Y) (u:idpath y=idpath y) d :
 triangle_spike full_presentation (same_face (inl d)) y u =
 triangle_spike full_presentation (same_face (parent d)) y u^.
Proof.
 snapply (FlagOrientation.fill_on_edge_path full_presentation y _ _
  (path_forall _ _ (fun e=>weight y u (position d) (same_edge (common_edge d) e)))).
 intro f. rewrite crosses_face. exact (FlagOrientation.shift_fill (FlagOrientation.constant_filling full_presentation y f) u _ _ (separate_ends d f)).
Qed.

Definition numeric_chamber_parity `{Funext} {Y} (y:Y) (u:idpath y=idpath y) (f:flag_triangle full_presentation) :
 triangle_spike full_presentation (same_face f) y u =
 triangle_spike full_presentation (same_face (inr tt)) y (if odd_chamber f then u^ else u).
Proof.
 destruct f as [[]|[]].
 - refine (one_slide y u F_t00002 @ _). reflexivity.
 - refine (one_slide y u F_t00010 @ _). refine (one_slide y u^ F_t00012 @ _). rewrite inv_V. refine (one_slide y u F_t00002 @ _). reflexivity.
 - refine (one_slide y u F_t00012 @ _). refine (one_slide y u^ F_t00002 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t00020 @ _). refine (one_slide y u^ F_t00021 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t00021 @ _). reflexivity.
 - refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t10002 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t10010 @ _). refine (one_slide y u^ F_t10012 @ _). rewrite inv_V. refine (one_slide y u F_t10002 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t10012 @ _). refine (one_slide y u^ F_t10002 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t10020 @ _). refine (one_slide y u^ F_t10021 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t10021 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t01001 @ _). refine (one_slide y u^ F_t01002 @ _). rewrite inv_V. refine (one_slide y u F_t01012 @ _). refine (one_slide y u^ F_t00012 @ _). rewrite inv_V. refine (one_slide y u F_t00002 @ _). reflexivity.
 - refine (one_slide y u F_t01002 @ _). refine (one_slide y u^ F_t01012 @ _). rewrite inv_V. refine (one_slide y u F_t00012 @ _). refine (one_slide y u^ F_t00002 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t01010 @ _). refine (one_slide y u^ F_t01012 @ _). rewrite inv_V. refine (one_slide y u F_t00012 @ _). refine (one_slide y u^ F_t00002 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t01012 @ _). refine (one_slide y u^ F_t00012 @ _). rewrite inv_V. refine (one_slide y u F_t00002 @ _). reflexivity.
 - refine (one_slide y u F_t01020 @ _). refine (one_slide y u^ F_t01010 @ _). rewrite inv_V. refine (one_slide y u F_t01012 @ _). refine (one_slide y u^ F_t00012 @ _). rewrite inv_V. refine (one_slide y u F_t00002 @ _). reflexivity.
 - refine (one_slide y u F_t01021 @ _). refine (one_slide y u^ F_t01020 @ _). rewrite inv_V. refine (one_slide y u F_t01010 @ _). refine (one_slide y u^ F_t01012 @ _). rewrite inv_V. refine (one_slide y u F_t00012 @ _). refine (one_slide y u^ F_t00002 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t11001 @ _). refine (one_slide y u^ F_t11002 @ _). rewrite inv_V. refine (one_slide y u F_t11012 @ _). refine (one_slide y u^ F_t10012 @ _). rewrite inv_V. refine (one_slide y u F_t10002 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t11002 @ _). refine (one_slide y u^ F_t11012 @ _). rewrite inv_V. refine (one_slide y u F_t10012 @ _). refine (one_slide y u^ F_t10002 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t11010 @ _). refine (one_slide y u^ F_t11012 @ _). rewrite inv_V. refine (one_slide y u F_t10012 @ _). refine (one_slide y u^ F_t10002 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t11012 @ _). refine (one_slide y u^ F_t10012 @ _). rewrite inv_V. refine (one_slide y u F_t10002 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t11020 @ _). refine (one_slide y u^ F_t11010 @ _). rewrite inv_V. refine (one_slide y u F_t11012 @ _). refine (one_slide y u^ F_t10012 @ _). rewrite inv_V. refine (one_slide y u F_t10002 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t11021 @ _). refine (one_slide y u^ F_t11020 @ _). rewrite inv_V. refine (one_slide y u F_t11010 @ _). refine (one_slide y u^ F_t11012 @ _). rewrite inv_V. refine (one_slide y u F_t10012 @ _). refine (one_slide y u^ F_t10002 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t00101 @ _). refine (one_slide y u^ F_t00121 @ _). rewrite inv_V. refine (one_slide y u F_t00021 @ _). reflexivity.
 - refine (one_slide y u F_t00102 @ _). refine (one_slide y u^ F_t00101 @ _). rewrite inv_V. refine (one_slide y u F_t00121 @ _). refine (one_slide y u^ F_t00021 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t00110 @ _). refine (one_slide y u^ F_t00120 @ _). rewrite inv_V. refine (one_slide y u F_t00121 @ _). refine (one_slide y u^ F_t00021 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t00112 @ _). refine (one_slide y u^ F_t00110 @ _). rewrite inv_V. refine (one_slide y u F_t00120 @ _). refine (one_slide y u^ F_t00121 @ _). rewrite inv_V. refine (one_slide y u F_t00021 @ _). reflexivity.
 - refine (one_slide y u F_t00120 @ _). refine (one_slide y u^ F_t00121 @ _). rewrite inv_V. refine (one_slide y u F_t00021 @ _). reflexivity.
 - refine (one_slide y u F_t00121 @ _). refine (one_slide y u^ F_t00021 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t10101 @ _). refine (one_slide y u^ F_t10121 @ _). rewrite inv_V. refine (one_slide y u F_t10021 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t10102 @ _). refine (one_slide y u^ F_t10101 @ _). rewrite inv_V. refine (one_slide y u F_t10121 @ _). refine (one_slide y u^ F_t10021 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t10110 @ _). refine (one_slide y u^ F_t10120 @ _). rewrite inv_V. refine (one_slide y u F_t10121 @ _). refine (one_slide y u^ F_t10021 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t10112 @ _). refine (one_slide y u^ F_t10110 @ _). rewrite inv_V. refine (one_slide y u F_t10120 @ _). refine (one_slide y u^ F_t10121 @ _). rewrite inv_V. refine (one_slide y u F_t10021 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t10120 @ _). refine (one_slide y u^ F_t10121 @ _). rewrite inv_V. refine (one_slide y u F_t10021 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t10121 @ _). refine (one_slide y u^ F_t10021 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t01101 @ _). refine (one_slide y u^ F_t01121 @ _). rewrite inv_V. refine (one_slide y u F_t01120 @ _). refine (one_slide y u^ F_t01020 @ _). rewrite inv_V. refine (one_slide y u F_t01010 @ _). refine (one_slide y u^ F_t01012 @ _). rewrite inv_V. refine (one_slide y u F_t00012 @ _). refine (one_slide y u^ F_t00002 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t01102 @ _). refine (one_slide y u^ F_t01112 @ _). rewrite inv_V. refine (one_slide y u F_t01110 @ _). refine (one_slide y u^ F_t00110 @ _). rewrite inv_V. refine (one_slide y u F_t00120 @ _). refine (one_slide y u^ F_t00121 @ _). rewrite inv_V. refine (one_slide y u F_t00021 @ _). reflexivity.
 - refine (one_slide y u F_t01110 @ _). refine (one_slide y u^ F_t00110 @ _). rewrite inv_V. refine (one_slide y u F_t00120 @ _). refine (one_slide y u^ F_t00121 @ _). rewrite inv_V. refine (one_slide y u F_t00021 @ _). reflexivity.
 - refine (one_slide y u F_t01112 @ _). refine (one_slide y u^ F_t01110 @ _). rewrite inv_V. refine (one_slide y u F_t00110 @ _). refine (one_slide y u^ F_t00120 @ _). rewrite inv_V. refine (one_slide y u F_t00121 @ _). refine (one_slide y u^ F_t00021 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t01120 @ _). refine (one_slide y u^ F_t01020 @ _). rewrite inv_V. refine (one_slide y u F_t01010 @ _). refine (one_slide y u^ F_t01012 @ _). rewrite inv_V. refine (one_slide y u F_t00012 @ _). refine (one_slide y u^ F_t00002 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t01121 @ _). refine (one_slide y u^ F_t01120 @ _). rewrite inv_V. refine (one_slide y u F_t01020 @ _). refine (one_slide y u^ F_t01010 @ _). rewrite inv_V. refine (one_slide y u F_t01012 @ _). refine (one_slide y u^ F_t00012 @ _). rewrite inv_V. refine (one_slide y u F_t00002 @ _). reflexivity.
 - refine (one_slide y u F_t11101 @ _). refine (one_slide y u^ F_t11121 @ _). rewrite inv_V. refine (one_slide y u F_t11120 @ _). refine (one_slide y u^ F_t11020 @ _). rewrite inv_V. refine (one_slide y u F_t11010 @ _). refine (one_slide y u^ F_t11012 @ _). rewrite inv_V. refine (one_slide y u F_t10012 @ _). refine (one_slide y u^ F_t10002 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t11102 @ _). refine (one_slide y u^ F_t11112 @ _). rewrite inv_V. refine (one_slide y u F_t11110 @ _). refine (one_slide y u^ F_t10110 @ _). rewrite inv_V. refine (one_slide y u F_t10120 @ _). refine (one_slide y u^ F_t10121 @ _). rewrite inv_V. refine (one_slide y u F_t10021 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t11110 @ _). refine (one_slide y u^ F_t10110 @ _). rewrite inv_V. refine (one_slide y u F_t10120 @ _). refine (one_slide y u^ F_t10121 @ _). rewrite inv_V. refine (one_slide y u F_t10021 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - refine (one_slide y u F_t11112 @ _). refine (one_slide y u^ F_t11110 @ _). rewrite inv_V. refine (one_slide y u F_t10110 @ _). refine (one_slide y u^ F_t10120 @ _). rewrite inv_V. refine (one_slide y u F_t10121 @ _). refine (one_slide y u^ F_t10021 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t11120 @ _). refine (one_slide y u^ F_t11020 @ _). rewrite inv_V. refine (one_slide y u F_t11010 @ _). refine (one_slide y u^ F_t11012 @ _). rewrite inv_V. refine (one_slide y u F_t10012 @ _). refine (one_slide y u^ F_t10002 @ _). rewrite inv_V. refine (one_slide y u F_t10001 @ _). reflexivity.
 - refine (one_slide y u F_t11121 @ _). refine (one_slide y u^ F_t11120 @ _). rewrite inv_V. refine (one_slide y u F_t11020 @ _). refine (one_slide y u^ F_t11010 @ _). rewrite inv_V. refine (one_slide y u F_t11012 @ _). refine (one_slide y u^ F_t10012 @ _). rewrite inv_V. refine (one_slide y u F_t10002 @ _). refine (one_slide y u^ F_t10001 @ _). rewrite inv_V. reflexivity.
 - reflexivity.
Qed.
