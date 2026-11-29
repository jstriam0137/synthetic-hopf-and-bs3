From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Spaces Require Import Int Finite.Fin Nat.Core.
Require BinaryOctahedral.
Local Open Scope path_scope.
Local Open Scope mc_mult_scope.
Module DicyclicPresentation.
Local Definition xorb (a b:Bool) := if a then negb b else b.
Definition coordinates := (Int*Bool)%type.
Local Definition sum (n:Int)(c d:coordinates) :=
  (fst c + (if snd c then - fst d else fst d) + (if andb (snd c) (snd d) then n else 0))%int.
Local Definition congruent (n i j:Int) := let d:=(n+n)%int in
  orb (BinaryOctahedral.BinaryOctahedral.eqb i j) (orb (BinaryOctahedral.BinaryOctahedral.eqb i (j+d)%int) (orb (BinaryOctahedral.BinaryOctahedral.eqb (i+d)%int j) (BinaryOctahedral.BinaryOctahedral.eqb i (j+d+d)%int))).
Local Definition verified (n:Int)(c d e:coordinates) :=
  andb (BinaryOctahedral.BinaryOctahedral.eqb (snd e) (xorb (snd c) (snd d))) (congruent n (fst e) (sum n c d)).
Local Definition flip (g:BinaryOctahedral.BinaryOctahedral.form) := BinaryOctahedral.BinaryOctahedral.eqb (fst(snd g)) (BinaryOctahedral.BinaryOctahedral.literal 1 1).
Definition qread (g:BinaryOctahedral.BinaryOctahedral.form):coordinates := (int_of_nat (fin_to_nat (snd(snd g))),flip g).
Local Definition six (k:nat) := match k with 0|6=>0 |1|7=>1|2|8=>2|3|9=>3|4|10=>4|_=>5 end%nat.
Definition dread (g:BinaryOctahedral.BinaryOctahedral.form):coordinates :=
  let k:=six (4*fin_to_nat (fst g) + (if BinaryOctahedral.BinaryOctahedral.eqb (snd(snd g)) (BinaryOctahedral.BinaryOctahedral.literal 7 4) then 3 else 0))%nat in
  (int_of_nat (if flip g then six (6-k)%nat else k),flip g).
Local Definition table (n:Int)(member:BinaryOctahedral.BinaryOctahedral.form->Bool)(read:BinaryOctahedral.BinaryOctahedral.form->coordinates) :=
  BinaryOctahedral.BinaryOctahedral.all_forms (fun p=>BinaryOctahedral.BinaryOctahedral.all_forms (fun q=>implb (andb (member p) (member q))
    (verified n (read p) (read q) (read (BinaryOctahedral.BinaryOctahedral.multiply p q))))).
Local Definition qtable:table 4%int BinaryOctahedral.BinaryOctahedral.q16_member qread=true.
Proof. reflexivity. Qed.
Local Definition dtable:table 3%int BinaryOctahedral.BinaryOctahedral.dic3_member dread=true.
Proof. reflexivity. Qed.
Local Definition entry (n:Int)(member:BinaryOctahedral.BinaryOctahedral.form->Bool)(read:BinaryOctahedral.BinaryOctahedral.form->coordinates)(ok:table n member read=true)
  (p q:BinaryOctahedral.BinaryOctahedral.form)(hp:member p=true)(hq:member q=true):
  verified n (read p) (read q) (read (BinaryOctahedral.BinaryOctahedral.multiply p q))=true.
Proof.
  apply (fst (@implb_impl (andb (member p) (member q)) _)).
  - exact (BinaryOctahedral.BinaryOctahedral.all_forms_sound _ (BinaryOctahedral.BinaryOctahedral.all_forms_sound _ ok p) q).
  - rewrite hp,hq. reflexivity.
Defined.
Section Lifts.
Context {G:Group}(x y:G)(n:Int)(half:grp_pow x n=y*y)(invert:grp_conj y x=inv x).
Local Notation pow := (grp_pow x).
Local Definition conj_power (l:Int):grp_conj y (pow l)=pow (-l)%int :=
  grp_pow_natural (grp_conj y) l x @ ap (fun a=>grp_pow a l) invert @ (grp_pow_neg l x)^.
Local Definition slide (l:Int) : y*pow l=pow (-l)%int*y.
Proof.
  refine (_ @ ap (.* y) (conj_power l)).
  change (y*pow l=((y*pow l)*inv y)*y). symmetry. exact (grp_inv_gV_g (y*pow l) y).
Defined.
Local Definition period:pow (n+n)%int=mon_unit.
Proof.
  pose (p:=slide n). rewrite grp_pow_neg_inv in p.
  assert (eq:pow n=inv (pow n)).
  { apply (grp_cancelR y)^-1. refine (_ @ p).
    rewrite half. symmetry;apply grp_assoc. }
  exact (grp_pow_add n n x @ ap (pow n *.) eq @ grp_inv_r _).
Defined.
Local Definition periodic (i:Int):pow (i+(n+n))%int=pow i :=
  grp_pow_add (n+n)%int i x @ ap (pow i *.) period @ grp_unit_r _.
Local Definition agree (i j:Int)(ok:congruent n i j=true):pow i=pow j.
Proof.
  unfold congruent in ok.
  destruct (dec (i=j)) as [a|a]. 1: exact (ap pow a).
  destruct (dec (i=(j+(n+n))%int)) as [b|b]. 1:exact (ap pow b @ periodic j).
  destruct (dec ((i+(n+n))%int=j)) as [c|c]. 1:exact ((periodic i)^ @ ap pow c).
  assert (last:BinaryOctahedral.BinaryOctahedral.eqb i (j+(n+n)+(n+n))%int=true).
  { unfold BinaryOctahedral.BinaryOctahedral.eqb in ok. destruct (dec (i=j)) as [l|];[contradiction|].
    destruct (dec (i=(j+(n+n))%int)) as [l|];[contradiction|].
    destruct (dec ((i+(n+n))%int=j)) as [l|];[contradiction|]. exact ok. }
  exact (ap pow (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ last) @ periodic _ @ periodic _).
Defined.
Definition value (c:coordinates):G := if snd c then pow (fst c)*y else pow (fst c).
Local Definition word_product (c d:coordinates):
  value (sum n c d,xorb (snd c) (snd d))=value c*value d.
Proof.
  destruct c as [i [|]],d as [j [|]]; unfold value,sum; cbn [fst snd andb xorb].
  - rewrite !grp_pow_add, half. rewrite <- !grp_assoc.
    rewrite (grp_assoc (pow (-j)%int) y y), <- (slide j), <- grp_assoc. reflexivity.
  - rewrite int_add_0_r, grp_pow_add. rewrite <- !grp_assoc. rewrite <- (slide j). reflexivity.
  - rewrite int_add_0_r, grp_pow_add. symmetry;apply grp_assoc.
  - rewrite int_add_0_r. apply grp_pow_add.
Defined.
Local Definition multiply_value (c d e:coordinates)(ok:verified n c d e=true):
  value e=value c*value d.
Proof.
  destruct (BinaryOctahedral.BinaryOctahedral.both_true _ _ ok) as [side k].
  refine (_ @ word_product c d). unfold value;cbn [snd fst].
  rewrite (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ side). destruct (xorb (snd c) (snd d)); [apply (ap (.* y))|]; exact (agree _ _ k).
Defined.
End Lifts.
Definition q16_hom {G:Group}(x y:G)(half:grp_pow x 4%int=y*y)(invert:grp_conj y x=inv x):
  GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 G.
Proof.
  refine (Build_GroupHomomorphism (fun a:BinaryOctahedral.BinaryOctahedral.q16=>value x y (qread a.1)) _).
  intros a b. exact (multiply_value x y 4%int half invert _ _ _ (entry _ _ _ qtable _ _ a.2 b.2)).
Defined.
Definition dic3_hom {G:Group}(x y:G)(half:grp_pow x 3%int=y*y)(invert:grp_conj y x=inv x):
  GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 G.
Proof.
  refine (Build_GroupHomomorphism (fun a:BinaryOctahedral.BinaryOctahedral.dic3=>value x y (dread a.1)) _).
  intros a b. exact (multiply_value x y 3%int half invert _ _ _ (entry _ _ _ dtable _ _ a.2 b.2)).
Defined.
Definition axial:BinaryOctahedral.BinaryOctahedral.q16 := (BinaryOctahedral.BinaryOctahedral.a;idpath).
Definition edge_q:BinaryOctahedral.BinaryOctahedral.q16 := BinaryOctahedral.BinaryOctahedral.common_q16 BinaryOctahedral.BinaryOctahedral.common_generator.
Definition diagonal:BinaryOctahedral.BinaryOctahedral.dic3 := (BinaryOctahedral.BinaryOctahedral.d;idpath).
Definition edge_d:BinaryOctahedral.BinaryOctahedral.dic3 := BinaryOctahedral.BinaryOctahedral.common_dic3 BinaryOctahedral.BinaryOctahedral.common_generator.
Definition q16_axial {G:Group}(x y:G)(half:grp_pow x 4%int=y*y)(invert:grp_conj y x=inv x):
  q16_hom x y half invert axial=x := grp_unit_r x.
Definition q16_edge {G:Group}(x y:G)(half:grp_pow x 4%int=y*y)(invert:grp_conj y x=inv x):
  q16_hom x y half invert edge_q=y := grp_unit_l y.
Definition dic3_diagonal {G:Group}(x y:G)(half:grp_pow x 3%int=y*y)(invert:grp_conj y x=inv x):
  dic3_hom x y half invert diagonal=x := grp_unit_r x.
Definition dic3_edge {G:Group}(x y:G)(half:grp_pow x 3%int=y*y)(invert:grp_conj y x=inv x):
  dic3_hom x y half invert edge_d=y := grp_unit_l y.
End DicyclicPresentation.
