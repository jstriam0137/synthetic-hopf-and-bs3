From HoTT Require Import Basics Types HSet.
From HoTT.Spaces.List Require Import Core.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces.Finite Require Import Fin.
Require BinaryOctahedral.
Local Open Scope list_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** The binary (2,3,4) triangle relations, as equations in an arbitrary
    group. A letter z denotes the central half-turn in the double cover. *)
Inductive triangle_letter := turn | back | cycle | uncycle | central.
Section Words.
Context {G:Group}(a c z:G).
Definition letter (s:triangle_letter):G :=
 match s with turn=>a | back=>inv a | cycle=>c | uncycle=>inv c | central=>z end.
Fixpoint run (w:list triangle_letter)(t:G):G:=
 match w with nil=>t | cons s rest=>letter s * run rest t end.
Definition value w:=run w mon_unit.
Definition run_product (w:list triangle_letter)(t:G): run w t=value w * t.
Proof.
 induction w as [|s w IH].
 - exact (grp_unit_l t)^.
 - change (letter s * run w t=(letter s * value w)*t).
   exact (ap (fun y=>letter s*y) IH @ grp_assoc _ _ _).
Defined.
Local Definition from_value (w v:list triangle_letter)(e:value w=value v)(t:G):run w t=run v t:=
 run_product w t @ ap (fun y=>y*t) e @ (run_product v t)^.
Context (a4:(a*a)*(a*a)=z) (c3:(c*c)*c=mon_unit)
 (ac2:(a*c)*(a*c)=z) (zz:z*z=mon_unit) (za:z*a=a*z)(zc:z*c=c*z).
Lemma rule0 (t:G):run [turn,turn,turn,turn] t=run [central] t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. repeat rewrite grp_assoc in a4. repeat rewrite grp_assoc. exact a4. Qed.
Lemma rule1 (t:G):run [cycle,cycle,cycle] t=run nil t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. repeat rewrite grp_assoc in c3. repeat rewrite grp_assoc. exact c3. Qed.
Lemma rule2 (t:G):run [turn,cycle,turn,cycle] t=run [central] t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. repeat rewrite grp_assoc in ac2. repeat rewrite grp_assoc. exact ac2. Qed.
Lemma rule3 (t:G):run [central,central] t=run nil t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. exact (zz). Qed.
Lemma rule4 (t:G):run [central,turn] t=run [turn,central] t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. exact (za). Qed.
Lemma rule5 (t:G):run [central,cycle] t=run [cycle,central] t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. exact (zc). Qed.
Lemma rule6 (t:G):run [turn,back] t=run nil t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. exact (grp_inv_r a). Qed.
Lemma rule7 (t:G):run [back,turn] t=run nil t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. exact (grp_inv_l a). Qed.
Lemma rule8 (t:G):run [cycle,uncycle] t=run nil t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. exact (grp_inv_r c). Qed.
Lemma rule9 (t:G):run [uncycle,cycle] t=run nil t.
Proof. apply from_value. cbn [value run letter]. rewrite !grp_unit_r. exact (grp_inv_l c). Qed.
Lemma rule10 (t:G):run [cycle,turn,cycle,central] t=run [turn,turn,turn,central] t.
Proof. exact (((rule0 (run [cycle,turn,cycle] t)) @ (rule5 (run [turn,cycle] t)) @ ap (run [cycle]) (rule4 (run [cycle] t)) @ ap (run [cycle,turn]) (rule5 t))^ @ (ap (run [turn,turn,turn]) (rule2 t))). Qed.
Lemma rule11 (t:G):run [cycle,cycle,central] t=run [turn,cycle,turn] t.
Proof. exact (((rule2 (run [cycle,cycle] t)) @ (rule5 (run [cycle] t)) @ ap (run [cycle]) (rule5 t))^ @ (ap (run [turn,cycle,turn]) (rule1 t))). Qed.
Lemma rule12 (t:G):run [turn,turn,turn] t=run [central,back] t.
Proof. exact ((ap (run [turn,turn,turn]) (rule6 t))^ @ ((rule0 (run [back] t)))). Qed.
Lemma rule13 (t:G):run [turn,central,back] t=run [central] t.
Proof. exact (((rule4 (run [back] t)))^ @ (ap (run [central]) (rule6 t))). Qed.
Lemma rule14 (t:G):run [central,back] t=run [back,central] t.
Proof. exact (((rule7 (run [turn,turn,turn] t)) @ (rule12 t))^ @ (ap (run [back]) (rule0 t))). Qed.
Lemma rule15 (t:G):run [cycle,turn,cycle] t=run [back,central] t.
Proof. exact (((rule7 (run [cycle,turn,cycle] t)))^ @ (ap (run [back]) (rule2 t))). Qed.
Lemma rule16 (t:G):run [cycle,cycle] t=run [uncycle] t.
Proof. exact ((ap (run [cycle,cycle]) (rule8 t))^ @ ((rule1 (run [uncycle] t)))). Qed.
Lemma rule17 (t:G):run [turn,cycle,turn] t=run [central,uncycle] t.
Proof. exact ((ap (run [turn,cycle,turn]) (rule8 t))^ @ ((rule2 (run [uncycle] t)))). Qed.
Lemma rule18 (t:G):run [cycle,central,uncycle] t=run [central] t.
Proof. exact (((rule5 (run [uncycle] t)))^ @ (ap (run [central]) (rule8 t))). Qed.
Lemma rule19 (t:G):run [cycle,turn,central,uncycle] t=run [back,cycle] t.
Proof. exact ((ap (run [cycle,turn,cycle]) (rule5 t) @ ap (run [cycle,turn]) (rule11 t) @ ap (run [cycle,turn]) (rule17 t))^ @ ((rule10 (run [cycle] t)) @ ap (run [turn,turn,turn]) (rule5 t) @ (rule12 (run [cycle,central] t)) @ (rule14 (run [cycle,central] t)) @ ap (run [back]) (rule5 (run [central] t)) @ ap (run [back,cycle]) (rule3 t))). Qed.
Lemma rule20 (t:G):run [turn,cycle,central] t=run [uncycle,back] t.
Proof. exact (((rule9 (run [turn,cycle,central] t)))^ @ (ap (run [uncycle]) (rule10 t) @ ap (run [uncycle]) (rule12 (run [central] t)) @ ap (run [uncycle]) (rule14 (run [central] t)) @ ap (run [uncycle,back]) (rule3 t))). Qed.
Lemma rule21 (t:G):run [central,uncycle,central,uncycle] t=run [cycle] t.
Proof. exact ((ap (run [turn,cycle,turn]) (rule11 t) @ (rule17 (run [turn,cycle,turn] t)) @ ap (run [central,uncycle]) (rule17 t))^ @ ((rule2 (run [cycle,central] t)) @ (rule5 (run [central] t)) @ ap (run [cycle]) (rule3 t))). Qed.
Lemma rule22 (t:G):run [central,uncycle,central] t=run [uncycle] t.
Proof. exact (((rule11 (run [central] t)) @ (rule17 (run [central] t)))^ @ (ap (run [cycle,cycle]) (rule3 t) @ (rule16 t))). Qed.
Lemma rule23 (t:G):run [central,uncycle,turn] t=run [uncycle,turn,central] t.
Proof. exact (((rule11 (run [turn] t)) @ (rule17 (run [turn] t)))^ @ (ap (run [cycle,cycle]) (rule4 t) @ (rule16 (run [turn,central] t)))). Qed.
Lemma rule24 (t:G):run [uncycle,central,uncycle] t=run [cycle,central] t.
Proof. exact ((ap (run [uncycle]) (rule11 t) @ ap (run [uncycle]) (rule17 t))^ @ ((rule9 (run [cycle,central] t)))). Qed.
Lemma rule25 (t:G):run [turn,turn,central] t=run [back,back] t.
Proof. exact (((rule0 (run [turn,turn] t)) @ (rule4 (run [turn] t)) @ ap (run [turn]) (rule4 t))^ @ (ap (run [turn,turn,turn]) (rule12 t) @ (rule12 (run [central,back] t)) @ (rule14 (run [central,back] t)) @ ap (run [back]) (rule3 (run [back] t)))). Qed.
Lemma rule26 (t:G):run [back,back,central] t=run [turn,turn] t.
Proof. exact (((rule12 (run [back] t)) @ (rule14 (run [back] t)) @ ap (run [back]) (rule14 t))^ @ (ap (run [turn,turn]) (rule6 t))). Qed.
Lemma rule27 (t:G):run [uncycle,back,central] t=run [turn,cycle] t.
Proof. exact ((ap (run [cycle,cycle]) (rule14 t) @ (rule16 (run [back,central] t)))^ @ ((rule11 (run [back] t)) @ ap (run [turn,cycle]) (rule6 t))). Qed.
Lemma rule28 (t:G):run [back,central,uncycle] t=run [cycle,turn] t.
Proof. exact (((rule15 (run [uncycle] t)))^ @ (ap (run [cycle,turn]) (rule8 t))). Qed.
Lemma rule29 (t:G):run [central,uncycle,uncycle] t=run [cycle,central] t.
Proof. exact ((ap (run [turn,cycle,turn]) (rule16 t) @ (rule17 (run [uncycle] t)))^ @ ((rule2 (run [cycle] t)) @ (rule5 t))). Qed.
Lemma rule30 (t:G):run [uncycle,uncycle] t=run [cycle] t.
Proof. exact (((rule16 (run [uncycle] t)))^ @ (ap (run [cycle]) (rule8 t))). Qed.
Lemma rule31 (t:G):run [central,uncycle] t=run [uncycle,central] t.
Proof. exact (((rule11 t) @ (rule17 t))^ @ ((rule16 (run [central] t)))). Qed.
Lemma rule32 (t:G):run [cycle,back,central] t=run [uncycle,turn,cycle] t.
Proof. exact ((ap (run [cycle]) (rule15 t))^ @ ((rule16 (run [turn,cycle] t)))). Qed.
Lemma rule33 (t:G):run [cycle,turn,uncycle] t=run [back,cycle,central] t.
Proof. exact ((ap (run [cycle,turn]) (rule16 t))^ @ ((rule15 (run [cycle] t)) @ ap (run [back]) (rule5 t))). Qed.
Lemma rule34 (t:G):run [cycle,turn,central] t=run [back,uncycle] t.
Proof. exact (((rule0 (run [cycle,turn] t)) @ (rule5 (run [turn] t)) @ ap (run [cycle]) (rule4 t))^ @ (ap (run [turn,turn,turn]) (rule17 t) @ (rule12 (run [central,uncycle] t)) @ (rule14 (run [central,uncycle] t)) @ ap (run [back]) (rule3 (run [uncycle] t)))). Qed.
Lemma rule35 (t:G):run [turn,uncycle,turn,cycle] t=run [uncycle,back,back] t.
Proof. exact ((ap (run [turn,cycle]) (rule12 t) @ ap (run [turn,cycle]) (rule14 t) @ ap (run [turn]) (rule32 t))^ @ ((rule17 (run [turn,turn] t)) @ (rule23 (run [turn] t)) @ ap (run [uncycle,turn]) (rule4 t) @ ap (run [uncycle]) (rule25 t))). Qed.
Lemma rule36 (t:G):run [turn,uncycle,central] t=run [uncycle,back,cycle] t.
Proof. exact (((rule1 (run [turn,central,uncycle] t)) @ ap (run [turn]) (rule31 t))^ @ (ap (run [cycle,cycle]) (rule19 t) @ (rule16 (run [back,cycle] t)))). Qed.
Lemma rule37 (t:G):run [back,uncycle,back] t=run [cycle,central] t.
Proof. exact ((ap (run [back]) (rule20 t))^ @ ((rule7 (run [cycle,central] t)))). Qed.
Lemma rule38 (t:G):run [turn,turn,uncycle,back] t=run [back,cycle] t.
Proof. exact ((ap (run [turn,turn]) (rule20 t))^ @ ((rule12 (run [cycle,central] t)) @ (rule14 (run [cycle,central] t)) @ ap (run [back]) (rule5 (run [central] t)) @ ap (run [back,cycle]) (rule3 t))). Qed.
Lemma rule39 (t:G):run [uncycle,back,uncycle] t=run [turn,central] t.
Proof. exact (((rule20 (run [uncycle] t)))^ @ (ap (run [turn]) (rule18 t))). Qed.
Lemma rule40 (t:G):run [uncycle,back,cycle,central] t=run [turn,uncycle] t.
Proof. exact (((rule20 (run [uncycle,central,uncycle] t)) @ ap (run [uncycle,back]) (rule24 t))^ @ (ap (run [turn,cycle]) (rule21 t) @ ap (run [turn]) (rule16 t))). Qed.
Lemma rule41 (t:G):run [back,uncycle,central] t=run [cycle,turn] t.
Proof. exact (((rule10 (run [uncycle,central] t)) @ (rule12 (run [central,uncycle,central] t)) @ (rule14 (run [central,uncycle,central] t)) @ ap (run [back]) (rule3 (run [uncycle,central] t)))^ @ (ap (run [cycle,turn,cycle]) (rule22 t) @ ap (run [cycle,turn]) (rule8 t))). Qed.
Lemma rule42 (t:G):run [cycle,back,back] t=run [back,uncycle,turn] t.
Proof. exact ((ap (run [cycle,turn,cycle]) (rule23 t) @ ap (run [cycle,turn]) (rule8 (run [turn,central] t)) @ ap (run [cycle]) (rule25 t))^ @ ((rule10 (run [uncycle,turn] t)) @ (rule12 (run [central,uncycle,turn] t)) @ (rule14 (run [central,uncycle,turn] t)) @ ap (run [back]) (rule3 (run [uncycle,turn] t)))). Qed.
Lemma rule43 (t:G):run [turn,uncycle,back] t=run [back,back,cycle] t.
Proof. exact ((ap (run [turn,turn]) (rule5 t) @ ap (run [turn]) (rule20 t))^ @ ((rule25 (run [cycle] t)))). Qed.
Lemma rule44 (t:G):run [back,back,back] t=run [turn,central] t.
Proof. exact ((ap (run [back]) (rule25 t))^ @ ((rule7 (run [turn,central] t)))). Qed.
Lemma rule45 (t:G):run [back,back,cycle,central] t=run [turn,turn,cycle] t.
Proof. exact (((rule25 (run [uncycle,central,uncycle] t)) @ ap (run [back,back]) (rule24 t))^ @ (ap (run [turn,turn]) (rule21 t))). Qed.
Lemma rule46 (t:G):run [turn,turn,uncycle] t=run [back,cycle,turn] t.
Proof. exact ((ap (run [turn,turn]) (rule22 t))^ @ ((rule25 (run [uncycle,central] t)) @ ap (run [back]) (rule41 t))). Qed.
Lemma rule47 (t:G):run [back,back,uncycle,turn,central] t=run [back,cycle,turn,turn] t.
Proof. exact ((ap (run [back,back]) (rule23 t))^ @ ((rule26 (run [uncycle,turn] t)) @ (rule46 (run [turn] t)))). Qed.
Lemma rule48 (t:G):run [turn,cycle,back] t=run [uncycle,turn,turn] t.
Proof. exact (((rule27 (run [back] t)))^ @ (ap (run [uncycle,back]) (rule14 t) @ ap (run [uncycle]) (rule26 t))). Qed.
Lemma rule49 (t:G):run [back,uncycle,turn,central] t=run [cycle,turn,turn] t.
Proof. exact ((ap (run [back]) (rule23 t))^ @ ((rule28 (run [turn] t)))). Qed.
Lemma rule50 (t:G):run [cycle,back,cycle,central] t=run [uncycle,turn,uncycle] t.
Proof. exact ((ap (run [cycle,back]) (rule5 t))^ @ ((rule32 (run [cycle] t)) @ ap (run [uncycle,turn]) (rule16 t))). Qed.
Lemma rule51 (t:G):run [cycle,back,uncycle] t=run [uncycle,turn,central] t.
Proof. exact ((ap (run [cycle,back]) (rule22 t))^ @ ((rule32 (run [uncycle,central] t)) @ ap (run [uncycle,turn]) (rule8 (run [central] t)))). Qed.
Lemma rule52 (t:G):run [cycle,turn,turn,cycle] t=run [back,cycle,back] t.
Proof. exact ((ap (run [cycle,turn]) (rule27 t))^ @ ((rule33 (run [back,central] t)) @ ap (run [back,cycle]) (rule14 (run [central] t)) @ ap (run [back,cycle,back]) (rule3 t))). Qed.
Lemma rule53 (t:G):run [uncycle,back,back,uncycle] t=run [turn,uncycle,turn] t.
Proof. exact (((rule35 (run [cycle,cycle] t)) @ ap (run [uncycle,back,back]) (rule16 t))^ @ (ap (run [turn,uncycle,turn]) (rule1 t))). Qed.
Lemma rule54 (t:G):run [turn,uncycle,turn,uncycle] t=run [uncycle,back,back,cycle] t.
Proof. exact ((ap (run [turn,uncycle,turn]) (rule16 t))^ @ ((rule35 (run [cycle] t)))). Qed.
Lemma rule55 (t:G):run [turn,uncycle,turn,central] t=run [uncycle,back,cycle,turn] t.
Proof. exact ((ap (run [turn,uncycle,turn]) (rule18 t))^ @ ((rule35 (run [central,uncycle] t)) @ ap (run [uncycle]) (rule26 (run [uncycle] t)) @ ap (run [uncycle]) (rule46 t))). Qed.
Lemma rule56 (t:G):run [uncycle,back,cycle,back] t=run [turn,turn,cycle] t.
Proof. exact (((rule36 (run [back] t)))^ @ (ap (run [turn,uncycle]) (rule14 t) @ ap (run [turn]) (rule27 t))). Qed.
Lemma rule57 (t:G):run [back,uncycle,turn,turn] t=run [cycle,back] t.
Proof. exact ((ap (run [back,uncycle]) (rule26 t))^ @ ((rule37 (run [back,central] t)) @ ap (run [cycle]) (rule14 (run [central] t)) @ ap (run [cycle,back]) (rule3 t))). Qed.
Lemma rule58 (t:G):run [cycle,back,cycle,turn] t=run [back,cycle,back,cycle] t.
Proof. exact ((ap (run [cycle,turn]) (rule40 t) @ ap (run [cycle]) (rule46 t))^ @ ((rule33 (run [back,cycle,central] t)) @ ap (run [back,cycle]) (rule14 (run [cycle,central] t)) @ ap (run [back,cycle,back]) (rule5 (run [central] t)) @ ap (run [back,cycle,back,cycle]) (rule3 t))). Qed.
Lemma rule59 (t:G):run [back,back,cycle,turn] t=run [turn,uncycle] t.
Proof. exact (((rule43 (run [turn] t)))^ @ (ap (run [turn,uncycle]) (rule7 t))). Qed.
Lemma rule60 (t:G):run [back,back,uncycle,turn,cycle] t=run [turn,uncycle,turn,turn] t.
Proof. exact (((rule43 (run [back,central] t)) @ ap (run [back,back]) (rule32 t))^ @ (ap (run [turn,uncycle]) (rule26 t))). Qed.
Lemma rule61 (t:G):run [turn,uncycle,turn,turn,cycle] t=run [back,back,uncycle,turn,uncycle] t.
Proof. exact ((ap (run [turn,uncycle]) (rule45 t))^ @ ((rule43 (run [back,cycle,central] t)) @ ap (run [back,back]) (rule50 t))). Qed.
Lemma rule62 (t:G):run [uncycle,turn,uncycle,turn] t=run [back,uncycle,turn,uncycle] t.
Proof. exact (((rule50 (run [turn] t)))^ @ (ap (run [cycle,back,cycle]) (rule4 t) @ ap (run [cycle,back]) (rule34 t) @ (rule42 (run [uncycle] t)))). Qed.
Lemma rule63 (t:G):run [cycle,back,cycle,back] t=run [uncycle,turn,turn,cycle] t.
Proof. exact ((ap (run [cycle]) (rule52 t))^ @ ((rule16 (run [turn,turn,cycle] t)))). Qed.
Lemma rule64 (t:G):run [uncycle,back,cycle,turn,turn] t=run [back,back,cycle,back] t.
Proof. exact ((ap (run [uncycle]) (rule47 t))^ @ ((rule53 (run [turn,central] t)) @ ap (run [turn,uncycle]) (rule25 t) @ (rule43 (run [back] t)))). Qed.
Lemma rule65 (t:G):run [uncycle,back,back,cycle,back] t=run [back,back,cycle,back,cycle] t.
Proof. exact (((rule54 (run [back] t)))^ @ (ap (run [turn,uncycle]) (rule43 t) @ (rule43 (run [back,cycle] t)))). Qed.
(** Short words for the 48 elements in the existing checked quaternion
    normal form. The adjacent-generator checks below use the equalities above. *)
Local Open Scope nat_scope.
Definition spelling (b:BinaryOctahedral.BinaryOctahedral.form) : list triangle_letter :=
 match fin_to_nat (fst b),fin_to_nat (fst (snd b)),fin_to_nat (snd (snd b)) with
 | 0,0,0 => nil
 | 0,0,1 => [turn]
 | 0,0,2 => [turn,turn]
 | 0,0,3 => [back,central]
 | 0,0,4 => [central]
 | 0,0,5 => [turn,central]
 | 0,0,6 => [back,back]
 | 0,0,7 => [back]
 | 0,1,0 => [back,back,uncycle,turn,uncycle]
 | 0,1,1 => [back,uncycle,turn,uncycle]
 | 0,1,2 => [uncycle,turn,uncycle]
 | 0,1,3 => [uncycle,back,back,cycle]
 | 0,1,4 => [back,back,cycle,back,cycle]
 | 0,1,5 => [back,cycle,back,cycle]
 | 0,1,6 => [cycle,back,cycle]
 | 0,1,7 => [uncycle,turn,turn,cycle]
 | 1,0,0 => [cycle]
 | 1,0,1 => [turn,cycle]
 | 1,0,2 => [turn,turn,cycle]
 | 1,0,3 => [back,cycle,central]
 | 1,0,4 => [cycle,central]
 | 1,0,5 => [uncycle,back]
 | 1,0,6 => [back,back,cycle]
 | 1,0,7 => [back,cycle]
 | 1,1,0 => [back,back,uncycle,turn]
 | 1,1,1 => [back,uncycle,turn]
 | 1,1,2 => [uncycle,turn]
 | 1,1,3 => [turn,uncycle,turn]
 | 1,1,4 => [back,cycle,turn,turn]
 | 1,1,5 => [cycle,turn,turn]
 | 1,1,6 => [uncycle,turn,central]
 | 1,1,7 => [uncycle,back,cycle,turn]
 | 2,0,0 => [uncycle]
 | 2,0,1 => [turn,uncycle]
 | 2,0,2 => [back,cycle,turn]
 | 2,0,3 => [cycle,turn]
 | 2,0,4 => [uncycle,central]
 | 2,0,5 => [uncycle,back,cycle]
 | 2,0,6 => [back,back,uncycle]
 | 2,0,7 => [back,uncycle]
 | 2,1,0 => [turn,uncycle,turn,turn]
 | 2,1,1 => [back,uncycle,turn,cycle]
 | 2,1,2 => [uncycle,turn,cycle]
 | 2,1,3 => [uncycle,back,back]
 | 2,1,4 => [back,back,cycle,back]
 | 2,1,5 => [back,cycle,back]
 | 2,1,6 => [cycle,back]
 | 2,1,7 => [uncycle,turn,turn]
 | _,_,_ => nil
 end.
Local Lemma append_turn (b:BinaryOctahedral.BinaryOctahedral.form)(t:G):run (spelling b) (a*t)=run (spelling (BinaryOctahedral.BinaryOctahedral.multiply b BinaryOctahedral.BinaryOctahedral.a)) t.
Proof.
 destruct b as [k [j i]]. destruct k as [[[[]|[]]|[]]|[]], j as [[[]|[]]|[]], i as [[[[[[[[[]|[]]|[]]|[]]|[]]|[]]|[]]|[]]|[]].
 - exact (idpath).
 - exact (idpath).
 - exact ((rule12 t) @ (rule14 t)).
 - exact (ap (run [back]) (rule4 t) @ (rule7 (run [central] t))).
 - exact ((rule4 t)).
 - exact (ap (run [turn]) (rule4 t) @ (rule25 t)).
 - exact (ap (run [back]) (rule7 t)).
 - exact ((rule7 t)).
 - exact (ap (run [back,back]) (rule62 t) @ (rule44 (run [uncycle,turn,uncycle] t)) @ ap (run [turn]) (rule23 (run [uncycle] t)) @ ap (run [turn,uncycle,turn]) (rule31 t) @ ap (run [turn,uncycle]) (rule36 t) @ ap (run [turn]) (rule30 (run [back,cycle] t)) @ (rule48 (run [cycle] t))).
 - exact (ap (run [back]) (rule62 t)).
 - exact ((rule62 t)).
 - exact (ap (run [uncycle]) (rule59 t)).
 - exact (ap (run [back,back]) (rule58 t) @ (rule44 (run [cycle,back,cycle] t)) @ ap (run [turn]) (rule5 (run [back,cycle] t)) @ ap (run [turn,cycle]) (rule14 (run [cycle] t)) @ ap (run [turn,cycle,back]) (rule5 t) @ (rule48 (run [cycle,central] t)) @ ap (run [uncycle,turn]) (rule20 t) @ ap (run [uncycle]) (rule43 t)).
 - exact (ap (run [back]) (rule58 t)).
 - exact ((rule58 t)).
 - exact (ap (run [uncycle,turn]) (rule17 t) @ ap (run [uncycle,turn]) (rule31 t) @ ap (run [uncycle]) (rule36 t) @ (rule30 (run [back,cycle] t))).
 - exact (idpath).
 - exact ((rule17 t) @ (rule31 t)).
 - exact (ap (run [turn]) (rule17 t) @ ap (run [turn]) (rule31 t) @ (rule36 t)).
 - exact (ap (run [back,cycle]) (rule4 t) @ ap (run [back]) (rule34 t)).
 - exact (ap (run [cycle]) (rule4 t) @ (rule34 t)).
 - exact (ap (run [uncycle]) (rule7 t)).
 - exact ((rule59 t)).
 - exact (idpath).
 - exact (ap (run [back]) (rule57 t)).
 - exact ((rule57 t)).
 - exact (idpath).
 - exact (idpath).
 - exact (ap (run [back,cycle]) (rule12 t) @ ap (run [back,cycle]) (rule14 t) @ ap (run [back]) (rule32 t)).
 - exact (ap (run [cycle]) (rule12 t) @ ap (run [cycle]) (rule14 t) @ (rule32 t)).
 - exact (ap (run [uncycle,turn]) (rule4 t) @ ap (run [uncycle]) (rule25 t)).
 - exact ((rule64 t)).
 - exact (idpath).
 - exact (idpath).
 - exact (idpath).
 - exact (idpath).
 - exact (ap (run [uncycle]) (rule4 t)).
 - exact (idpath).
 - exact (idpath).
 - exact (idpath).
 - exact (ap (run [turn,uncycle]) (rule12 t) @ ap (run [turn,uncycle]) (rule14 t) @ ap (run [turn]) (rule27 t)).
 - exact (ap (run [back,uncycle]) (rule17 t) @ ap (run [back]) (rule24 t)).
 - exact (ap (run [uncycle]) (rule17 t) @ (rule24 t)).
 - exact (ap (run [uncycle,back]) (rule7 t)).
 - exact (ap (run [back,back,cycle]) (rule7 t)).
 - exact (ap (run [back,cycle]) (rule7 t)).
 - exact (ap (run [cycle]) (rule7 t)).
 - exact (ap (run [uncycle]) (rule12 t) @ ap (run [uncycle]) (rule14 t) @ (rule27 t)).
Qed.
Local Lemma append_cycle (b:BinaryOctahedral.BinaryOctahedral.form)(t:G):run (spelling b) (c*t)=run (spelling (BinaryOctahedral.BinaryOctahedral.multiply b BinaryOctahedral.BinaryOctahedral.c)) t.
Proof.
 destruct b as [k [j i]]. destruct k as [[[[]|[]]|[]]|[]], j as [[[]|[]]|[]], i as [[[[[[[[[]|[]]|[]]|[]]|[]]|[]]|[]]|[]]|[]].
 - exact (idpath).
 - exact (idpath).
 - exact (idpath).
 - exact (ap (run [back]) (rule5 t)).
 - exact ((rule5 t)).
 - exact (ap (run [turn]) (rule5 t) @ (rule20 t)).
 - exact (idpath).
 - exact (idpath).
 - exact (ap (run [back,back,uncycle,turn]) (rule9 t)).
 - exact (ap (run [back,uncycle,turn]) (rule9 t)).
 - exact (ap (run [uncycle,turn]) (rule9 t)).
 - exact (ap (run [uncycle,back,back]) (rule16 t) @ (rule53 t)).
 - exact (ap (run [back,back,cycle,back]) (rule16 t) @ ap (run [back,back]) (rule51 t) @ (rule47 t)).
 - exact (ap (run [back,cycle,back]) (rule16 t) @ ap (run [back]) (rule51 t) @ (rule49 t)).
 - exact (ap (run [cycle,back]) (rule16 t) @ (rule51 t)).
 - exact (ap (run [uncycle,turn,turn]) (rule16 t) @ ap (run [uncycle]) (rule46 t)).
 - exact ((rule16 t)).
 - exact (ap (run [turn]) (rule16 t)).
 - exact (ap (run [turn,turn]) (rule16 t) @ (rule46 t)).
 - exact (ap (run [back,cycle]) (rule5 t) @ ap (run [back]) (rule11 t) @ (rule7 (run [cycle,turn] t))).
 - exact (ap (run [cycle]) (rule5 t) @ (rule11 t) @ (rule17 t) @ (rule31 t)).
 - exact (idpath).
 - exact (ap (run [back,back]) (rule16 t)).
 - exact (ap (run [back]) (rule16 t)).
 - exact ((rule60 t)).
 - exact (idpath).
 - exact (idpath).
 - exact ((rule35 t)).
 - exact (ap (run [back]) (rule52 t)).
 - exact ((rule52 t)).
 - exact (ap (run [uncycle,turn]) (rule5 t) @ ap (run [uncycle]) (rule20 t) @ (rule30 (run [back] t))).
 - exact (ap (run [uncycle,back]) (rule15 t) @ ap (run [uncycle]) (rule26 t)).
 - exact ((rule9 t)).
 - exact (ap (run [turn]) (rule9 t)).
 - exact (ap (run [back]) (rule15 t) @ (rule26 t)).
 - exact ((rule15 t)).
 - exact (ap (run [uncycle]) (rule5 t) @ (rule9 (run [central] t))).
 - exact (ap (run [uncycle,back]) (rule16 t) @ (rule39 t)).
 - exact (ap (run [back,back]) (rule9 t)).
 - exact (ap (run [back]) (rule9 t)).
 - exact ((rule61 t)).
 - exact (ap (run [back,uncycle,turn]) (rule16 t)).
 - exact (ap (run [uncycle,turn]) (rule16 t)).
 - exact (idpath).
 - exact (idpath).
 - exact (idpath).
 - exact (idpath).
 - exact (idpath).
Qed.
Definition positive_spelling (b:BinaryOctahedral.BinaryOctahedral.form) : list Bool :=
 match fin_to_nat (fst b),fin_to_nat (fst (snd b)),fin_to_nat (snd (snd b)) with
 | 0,0,0 => nil
 | 0,0,1 => [true]
 | 0,0,2 => [true,true]
 | 0,0,3 => [true,true,true]
 | 0,0,4 => [true,true,true,true]
 | 0,0,5 => [true,true,true,true,true]
 | 0,0,6 => [true,true,true,true,true,true]
 | 0,0,7 => [true,true,true,true,true,true,true]
 | 0,1,0 => [true,false,false,true,true,false]
 | 0,1,1 => [false,true,true,true,false,true]
 | 0,1,2 => [false,true,true,true,false]
 | 0,1,3 => [true,false,true,true,true,false]
 | 0,1,4 => [false,true,true,false,false,true]
 | 0,1,5 => [false,true,true,false,false]
 | 0,1,6 => [true,false,true,true,false,false]
 | 0,1,7 => [false,false,true,true,false]
 | 1,0,0 => [false]
 | 1,0,1 => [true,false]
 | 1,0,2 => [true,true,false]
 | 1,0,3 => [true,true,true,false]
 | 1,0,4 => [true,true,true,true,false]
 | 1,0,5 => [true,true,true,true,true,false]
 | 1,0,6 => [true,true,true,true,true,true,false]
 | 1,0,7 => [false,true,true,false,true]
 | 1,1,0 => [true,true,true,false,true,true]
 | 1,1,1 => [true,true,true,true,false,true,true]
 | 1,1,2 => [false,false,true]
 | 1,1,3 => [true,false,false,true]
 | 1,1,4 => [true,true,false,false,true]
 | 1,1,5 => [false,true,true]
 | 1,1,6 => [true,false,true,true]
 | 1,1,7 => [true,true,false,true,true]
 | 2,0,0 => [false,false]
 | 2,0,1 => [true,false,false]
 | 2,0,2 => [true,true,false,false]
 | 2,0,3 => [false,true]
 | 2,0,4 => [true,false,true]
 | 2,0,5 => [true,true,false,true]
 | 2,0,6 => [true,true,true,false,true]
 | 2,0,7 => [true,true,true,true,false,true]
 | 2,1,0 => [true,false,false,true,true]
 | 2,1,1 => [true,true,false,false,true,true]
 | 2,1,2 => [false,true,true,true]
 | 2,1,3 => [true,false,true,true,true]
 | 2,1,4 => [true,true,false,true,true,true]
 | 2,1,5 => [false,true,true,false]
 | 2,1,6 => [true,false,true,true,false]
 | 2,1,7 => [false,false,true,true]
 | _,_,_ => nil
 end.
Local Definition generator (s:Bool):BinaryOctahedral.BinaryOctahedral.form:=if s then BinaryOctahedral.BinaryOctahedral.a else BinaryOctahedral.BinaryOctahedral.c.
Local Definition lifted (s:Bool):G:=if s then a else c.
Local Fixpoint walk (b:BinaryOctahedral.BinaryOctahedral.form)(w:list Bool):BinaryOctahedral.BinaryOctahedral.form:=
 match w with nil=>b | cons s rest=>walk (BinaryOctahedral.BinaryOctahedral.multiply b (generator s)) rest end.
Local Lemma represents (b:BinaryOctahedral.BinaryOctahedral.form):walk BinaryOctahedral.BinaryOctahedral.identity (positive_spelling b)=b.
Proof.
 destruct b as [k [j i]]. destruct k as [[[[]|[]]|[]]|[]], j as [[[]|[]]|[]], i as [[[[[[[[[]|[]]|[]]|[]]|[]]|[]]|[]]|[]]|[]]; reflexivity.
Qed.
Definition triangle_lift (b:BinaryOctahedral.BinaryOctahedral.form):G:=value (spelling b).
Local Definition step_image (b:BinaryOctahedral.BinaryOctahedral.form)(s:Bool):
 triangle_lift (BinaryOctahedral.BinaryOctahedral.multiply b (generator s))=triangle_lift b*lifted s.
Proof. destruct s.
 - exact ((append_turn b mon_unit)^ @ ap (run (spelling b)) (grp_unit_r a) @ run_product (spelling b) a).
 - exact ((append_cycle b mon_unit)^ @ ap (run (spelling b)) (grp_unit_r c) @ run_product (spelling b) c).
Defined.
Local Lemma multiply_word (x:BinaryOctahedral.BinaryOctahedral.form)(w:list Bool):forall y,
 triangle_lift (BinaryOctahedral.BinaryOctahedral.multiply x y)=triangle_lift x*triangle_lift y ->
 triangle_lift (BinaryOctahedral.BinaryOctahedral.multiply x (walk y w))=triangle_lift x*triangle_lift (walk y w).
Proof.
 induction w as [|s w IH];intros y h.
 - exact h.
 - cbn [walk]. apply IH.
   exact (ap triangle_lift (BinaryOctahedral.BinaryOctahedral.associative x y (generator s)) @ step_image (BinaryOctahedral.BinaryOctahedral.multiply x y) s
    @ ap (fun v=>v*lifted s) h @ (grp_assoc _ _ _)^ @ ap (fun v=>triangle_lift x*v) (step_image y s)^).
Defined.
Definition binary_triangle_hom : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group G.
Proof.
 refine (@Build_GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group G triangle_lift _). intros x y.
 rewrite <- (represents y). apply multiply_word.
 exact (ap triangle_lift (@grp_unit_r BinaryOctahedral.BinaryOctahedral.group x) @ (grp_unit_r (triangle_lift x))^).
Defined.
Definition binary_triangle_turn : binary_triangle_hom BinaryOctahedral.BinaryOctahedral.a=a:=grp_unit_r a.
Definition binary_triangle_cycle : binary_triangle_hom BinaryOctahedral.BinaryOctahedral.c=c:=grp_unit_r c.
Definition binary_triangle_central : binary_triangle_hom (BinaryOctahedral.BinaryOctahedral.elt 0 0 4)=z:=grp_unit_r z.
End Words.
