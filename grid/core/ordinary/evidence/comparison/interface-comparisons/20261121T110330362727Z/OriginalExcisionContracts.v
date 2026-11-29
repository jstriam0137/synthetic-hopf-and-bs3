(** External compatibility with the independently validated original excision interfaces. *)
From SyntheticHopf Require Cochains.SectionStageExcision.
From HoTT Require Import Basics Types Limits.Pullback.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.Regions Cochains.SectionPullback Cochains.FieldDescent.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Layers.
  Context `{Funext} {Cell : Type0} (proper inclusive : Cell -> Cell -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : Cell -> nat) (X : Type0).

  Definition section_extension_layer0 (U : Cell -> Type0) (a : cochain0 U X) :=
    forall p, rank p = 0%nat -> forall u : certificate inclusive U p,
      {x : X & @res0 Cell (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const0 Cell (proper_region proper p) X x}.

  Definition section_extension_layer_path0 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain0 U X) (s : section_extension_layer0 U a)
    : transport (section_extension_layer0 V) (ap (fun j => @res0 Cell V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path0 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport0 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain0 U X) (s : section_extension_layer0 V (@res0 Cell V U alpha X a))
    : transport (section_extension_layer0 V) (ap (fun j => @res0 Cell V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res0 Cell (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const0 Cell (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport0 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor0 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain0 U X) (s : section_extension_layer0 U a)
    : section_extension_layer_path0 e a s =
      section_extension_layer_transport0 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor0 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total0 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain0 U X) (s : section_extension_layer0 U a)
    : path_sigma' (section_extension_layer0 V) (ap (fun j => @res0 Cell V U j X a) e)
        (section_extension_layer_path0 e a s) =
      ap (fun j => @res1 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total0 proper inclusive weaken rank X e a s.

  Definition section_extension_layer1 (U : Cell -> Type0) (a : cochain1 proper inclusive weaken rank U X) :=
    forall p, rank p = 1%nat -> forall u : certificate inclusive U p,
      {x : X & @res1 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const1 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path1 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain1 proper inclusive weaken rank U X) (s : section_extension_layer1 U a)
    : transport (section_extension_layer1 V) (ap (fun j => @res1 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path1 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport1 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain1 proper inclusive weaken rank U X) (s : section_extension_layer1 V (@res1 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer1 V) (ap (fun j => @res1 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res1 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const1 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport1 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor1 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain1 proper inclusive weaken rank U X) (s : section_extension_layer1 U a)
    : section_extension_layer_path1 e a s =
      section_extension_layer_transport1 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor1 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total1 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain1 proper inclusive weaken rank U X) (s : section_extension_layer1 U a)
    : path_sigma' (section_extension_layer1 V) (ap (fun j => @res1 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path1 e a s) =
      ap (fun j => @res2 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total1 proper inclusive weaken rank X e a s.

  Definition section_extension_layer2 (U : Cell -> Type0) (a : cochain2 proper inclusive weaken rank U X) :=
    forall p, rank p = 2%nat -> forall u : certificate inclusive U p,
      {x : X & @res2 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const2 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path2 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain2 proper inclusive weaken rank U X) (s : section_extension_layer2 U a)
    : transport (section_extension_layer2 V) (ap (fun j => @res2 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path2 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport2 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain2 proper inclusive weaken rank U X) (s : section_extension_layer2 V (@res2 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer2 V) (ap (fun j => @res2 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res2 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const2 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport2 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor2 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain2 proper inclusive weaken rank U X) (s : section_extension_layer2 U a)
    : section_extension_layer_path2 e a s =
      section_extension_layer_transport2 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor2 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total2 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain2 proper inclusive weaken rank U X) (s : section_extension_layer2 U a)
    : path_sigma' (section_extension_layer2 V) (ap (fun j => @res2 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path2 e a s) =
      ap (fun j => @res3 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total2 proper inclusive weaken rank X e a s.

  Definition section_extension_layer3 (U : Cell -> Type0) (a : cochain3 proper inclusive weaken rank U X) :=
    forall p, rank p = 3%nat -> forall u : certificate inclusive U p,
      {x : X & @res3 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const3 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path3 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain3 proper inclusive weaken rank U X) (s : section_extension_layer3 U a)
    : transport (section_extension_layer3 V) (ap (fun j => @res3 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path3 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport3 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain3 proper inclusive weaken rank U X) (s : section_extension_layer3 V (@res3 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer3 V) (ap (fun j => @res3 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res3 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const3 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport3 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor3 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain3 proper inclusive weaken rank U X) (s : section_extension_layer3 U a)
    : section_extension_layer_path3 e a s =
      section_extension_layer_transport3 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor3 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total3 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain3 proper inclusive weaken rank U X) (s : section_extension_layer3 U a)
    : path_sigma' (section_extension_layer3 V) (ap (fun j => @res3 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path3 e a s) =
      ap (fun j => @res4 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total3 proper inclusive weaken rank X e a s.

  Definition section_extension_layer4 (U : Cell -> Type0) (a : cochain4 proper inclusive weaken rank U X) :=
    forall p, rank p = 4%nat -> forall u : certificate inclusive U p,
      {x : X & @res4 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const4 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path4 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain4 proper inclusive weaken rank U X) (s : section_extension_layer4 U a)
    : transport (section_extension_layer4 V) (ap (fun j => @res4 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path4 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport4 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain4 proper inclusive weaken rank U X) (s : section_extension_layer4 V (@res4 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer4 V) (ap (fun j => @res4 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res4 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const4 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport4 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor4 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain4 proper inclusive weaken rank U X) (s : section_extension_layer4 U a)
    : section_extension_layer_path4 e a s =
      section_extension_layer_transport4 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor4 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total4 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain4 proper inclusive weaken rank U X) (s : section_extension_layer4 U a)
    : path_sigma' (section_extension_layer4 V) (ap (fun j => @res4 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path4 e a s) =
      ap (fun j => @res5 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total4 proper inclusive weaken rank X e a s.

  Definition section_extension_layer5 (U : Cell -> Type0) (a : cochain5 proper inclusive weaken rank U X) :=
    forall p, rank p = 5%nat -> forall u : certificate inclusive U p,
      {x : X & @res5 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const5 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path5 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain5 proper inclusive weaken rank U X) (s : section_extension_layer5 U a)
    : transport (section_extension_layer5 V) (ap (fun j => @res5 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path5 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport5 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain5 proper inclusive weaken rank U X) (s : section_extension_layer5 V (@res5 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer5 V) (ap (fun j => @res5 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res5 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const5 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport5 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor5 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain5 proper inclusive weaken rank U X) (s : section_extension_layer5 U a)
    : section_extension_layer_path5 e a s =
      section_extension_layer_transport5 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor5 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total5 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain5 proper inclusive weaken rank U X) (s : section_extension_layer5 U a)
    : path_sigma' (section_extension_layer5 V) (ap (fun j => @res5 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path5 e a s) =
      ap (fun j => @res6 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total5 proper inclusive weaken rank X e a s.

  Definition section_extension_layer6 (U : Cell -> Type0) (a : cochain6 proper inclusive weaken rank U X) :=
    forall p, rank p = 6%nat -> forall u : certificate inclusive U p,
      {x : X & @res6 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const6 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path6 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain6 proper inclusive weaken rank U X) (s : section_extension_layer6 U a)
    : transport (section_extension_layer6 V) (ap (fun j => @res6 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path6 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport6 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain6 proper inclusive weaken rank U X) (s : section_extension_layer6 V (@res6 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer6 V) (ap (fun j => @res6 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res6 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const6 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport6 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor6 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain6 proper inclusive weaken rank U X) (s : section_extension_layer6 U a)
    : section_extension_layer_path6 e a s =
      section_extension_layer_transport6 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor6 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total6 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain6 proper inclusive weaken rank U X) (s : section_extension_layer6 U a)
    : path_sigma' (section_extension_layer6 V) (ap (fun j => @res6 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path6 e a s) =
      ap (fun j => @res7 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total6 proper inclusive weaken rank X e a s.

  Definition section_extension_layer7 (U : Cell -> Type0) (a : cochain7 proper inclusive weaken rank U X) :=
    forall p, rank p = 7%nat -> forall u : certificate inclusive U p,
      {x : X & @res7 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const7 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path7 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain7 proper inclusive weaken rank U X) (s : section_extension_layer7 U a)
    : transport (section_extension_layer7 V) (ap (fun j => @res7 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path7 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport7 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain7 proper inclusive weaken rank U X) (s : section_extension_layer7 V (@res7 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer7 V) (ap (fun j => @res7 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res7 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const7 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport7 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor7 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain7 proper inclusive weaken rank U X) (s : section_extension_layer7 U a)
    : section_extension_layer_path7 e a s =
      section_extension_layer_transport7 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor7 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total7 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain7 proper inclusive weaken rank U X) (s : section_extension_layer7 U a)
    : path_sigma' (section_extension_layer7 V) (ap (fun j => @res7 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path7 e a s) =
      ap (fun j => @res8 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total7 proper inclusive weaken rank X e a s.

  Definition section_extension_layer8 (U : Cell -> Type0) (a : cochain8 proper inclusive weaken rank U X) :=
    forall p, rank p = 8%nat -> forall u : certificate inclusive U p,
      {x : X & @res8 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const8 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path8 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain8 proper inclusive weaken rank U X) (s : section_extension_layer8 U a)
    : transport (section_extension_layer8 V) (ap (fun j => @res8 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path8 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport8 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain8 proper inclusive weaken rank U X) (s : section_extension_layer8 V (@res8 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer8 V) (ap (fun j => @res8 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res8 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const8 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport8 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor8 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain8 proper inclusive weaken rank U X) (s : section_extension_layer8 U a)
    : section_extension_layer_path8 e a s =
      section_extension_layer_transport8 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor8 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total8 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain8 proper inclusive weaken rank U X) (s : section_extension_layer8 U a)
    : path_sigma' (section_extension_layer8 V) (ap (fun j => @res8 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path8 e a s) =
      ap (fun j => @res9 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total8 proper inclusive weaken rank X e a s.

  Definition section_extension_layer9 (U : Cell -> Type0) (a : cochain9 proper inclusive weaken rank U X) :=
    forall p, rank p = 9%nat -> forall u : certificate inclusive U p,
      {x : X & @res9 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const9 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path9 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain9 proper inclusive weaken rank U X) (s : section_extension_layer9 U a)
    : transport (section_extension_layer9 V) (ap (fun j => @res9 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path9 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport9 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain9 proper inclusive weaken rank U X) (s : section_extension_layer9 V (@res9 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer9 V) (ap (fun j => @res9 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res9 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const9 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport9 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor9 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain9 proper inclusive weaken rank U X) (s : section_extension_layer9 U a)
    : section_extension_layer_path9 e a s =
      section_extension_layer_transport9 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor9 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total9 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain9 proper inclusive weaken rank U X) (s : section_extension_layer9 U a)
    : path_sigma' (section_extension_layer9 V) (ap (fun j => @res9 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path9 e a s) =
      ap (fun j => @res10 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total9 proper inclusive weaken rank X e a s.

  Definition section_extension_layer10 (U : Cell -> Type0) (a : cochain10 proper inclusive weaken rank U X) :=
    forall p, rank p = 10%nat -> forall u : certificate inclusive U p,
      {x : X & @res10 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const10 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path10 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain10 proper inclusive weaken rank U X) (s : section_extension_layer10 U a)
    : transport (section_extension_layer10 V) (ap (fun j => @res10 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path10 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport10 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain10 proper inclusive weaken rank U X) (s : section_extension_layer10 V (@res10 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer10 V) (ap (fun j => @res10 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res10 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const10 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport10 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor10 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain10 proper inclusive weaken rank U X) (s : section_extension_layer10 U a)
    : section_extension_layer_path10 e a s =
      section_extension_layer_transport10 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor10 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total10 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain10 proper inclusive weaken rank U X) (s : section_extension_layer10 U a)
    : path_sigma' (section_extension_layer10 V) (ap (fun j => @res10 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path10 e a s) =
      ap (fun j => @res11 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total10 proper inclusive weaken rank X e a s.

  Definition section_extension_layer11 (U : Cell -> Type0) (a : cochain11 proper inclusive weaken rank U X) :=
    forall p, rank p = 11%nat -> forall u : certificate inclusive U p,
      {x : X & @res11 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const11 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path11 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain11 proper inclusive weaken rank U X) (s : section_extension_layer11 U a)
    : transport (section_extension_layer11 V) (ap (fun j => @res11 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path11 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport11 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain11 proper inclusive weaken rank U X) (s : section_extension_layer11 V (@res11 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer11 V) (ap (fun j => @res11 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res11 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const11 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport11 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor11 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain11 proper inclusive weaken rank U X) (s : section_extension_layer11 U a)
    : section_extension_layer_path11 e a s =
      section_extension_layer_transport11 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor11 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total11 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain11 proper inclusive weaken rank U X) (s : section_extension_layer11 U a)
    : path_sigma' (section_extension_layer11 V) (ap (fun j => @res11 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path11 e a s) =
      ap (fun j => @res12 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total11 proper inclusive weaken rank X e a s.

  Definition section_extension_layer12 (U : Cell -> Type0) (a : cochain12 proper inclusive weaken rank U X) :=
    forall p, rank p = 12%nat -> forall u : certificate inclusive U p,
      {x : X & @res12 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const12 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path12 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain12 proper inclusive weaken rank U X) (s : section_extension_layer12 U a)
    : transport (section_extension_layer12 V) (ap (fun j => @res12 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path12 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport12 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain12 proper inclusive weaken rank U X) (s : section_extension_layer12 V (@res12 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer12 V) (ap (fun j => @res12 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res12 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const12 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport12 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor12 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain12 proper inclusive weaken rank U X) (s : section_extension_layer12 U a)
    : section_extension_layer_path12 e a s =
      section_extension_layer_transport12 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor12 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total12 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain12 proper inclusive weaken rank U X) (s : section_extension_layer12 U a)
    : path_sigma' (section_extension_layer12 V) (ap (fun j => @res12 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path12 e a s) =
      ap (fun j => @res13 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total12 proper inclusive weaken rank X e a s.

  Definition section_extension_layer13 (U : Cell -> Type0) (a : cochain13 proper inclusive weaken rank U X) :=
    forall p, rank p = 13%nat -> forall u : certificate inclusive U p,
      {x : X & @res13 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const13 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path13 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain13 proper inclusive weaken rank U X) (s : section_extension_layer13 U a)
    : transport (section_extension_layer13 V) (ap (fun j => @res13 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path13 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport13 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain13 proper inclusive weaken rank U X) (s : section_extension_layer13 V (@res13 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer13 V) (ap (fun j => @res13 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res13 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const13 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport13 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor13 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain13 proper inclusive weaken rank U X) (s : section_extension_layer13 U a)
    : section_extension_layer_path13 e a s =
      section_extension_layer_transport13 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor13 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total13 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain13 proper inclusive weaken rank U X) (s : section_extension_layer13 U a)
    : path_sigma' (section_extension_layer13 V) (ap (fun j => @res13 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path13 e a s) =
      ap (fun j => @res14 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total13 proper inclusive weaken rank X e a s.

  Definition section_extension_layer14 (U : Cell -> Type0) (a : cochain14 proper inclusive weaken rank U X) :=
    forall p, rank p = 14%nat -> forall u : certificate inclusive U p,
      {x : X & @res14 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const14 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path14 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain14 proper inclusive weaken rank U X) (s : section_extension_layer14 U a)
    : transport (section_extension_layer14 V) (ap (fun j => @res14 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path14 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport14 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain14 proper inclusive weaken rank U X) (s : section_extension_layer14 V (@res14 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer14 V) (ap (fun j => @res14 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res14 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const14 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport14 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor14 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain14 proper inclusive weaken rank U X) (s : section_extension_layer14 U a)
    : section_extension_layer_path14 e a s =
      section_extension_layer_transport14 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor14 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total14 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain14 proper inclusive weaken rank U X) (s : section_extension_layer14 U a)
    : path_sigma' (section_extension_layer14 V) (ap (fun j => @res14 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path14 e a s) =
      ap (fun j => @res15 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total14 proper inclusive weaken rank X e a s.

  Definition section_extension_layer15 (U : Cell -> Type0) (a : cochain15 proper inclusive weaken rank U X) :=
    forall p, rank p = 15%nat -> forall u : certificate inclusive U p,
      {x : X & @res15 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const15 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path15 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain15 proper inclusive weaken rank U X) (s : section_extension_layer15 U a)
    : transport (section_extension_layer15 V) (ap (fun j => @res15 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path15 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport15 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain15 proper inclusive weaken rank U X) (s : section_extension_layer15 V (@res15 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer15 V) (ap (fun j => @res15 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res15 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const15 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport15 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor15 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain15 proper inclusive weaken rank U X) (s : section_extension_layer15 U a)
    : section_extension_layer_path15 e a s =
      section_extension_layer_transport15 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor15 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total15 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain15 proper inclusive weaken rank U X) (s : section_extension_layer15 U a)
    : path_sigma' (section_extension_layer15 V) (ap (fun j => @res15 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path15 e a s) =
      ap (fun j => @res16 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total15 proper inclusive weaken rank X e a s.

  Definition section_extension_layer16 (U : Cell -> Type0) (a : cochain16 proper inclusive weaken rank U X) :=
    forall p, rank p = 16%nat -> forall u : certificate inclusive U p,
      {x : X & @res16 Cell proper inclusive weaken rank (proper_region proper p) U
        (include_faces proper inclusive weaken u) X a =
        @const16 Cell proper inclusive weaken rank (proper_region proper p) X x}.

  Definition section_extension_layer_path16 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain16 proper inclusive weaken rank U X) (s : section_extension_layer16 U a)
    : transport (section_extension_layer16 V) (ap (fun j => @res16 Cell proper inclusive weaken rank V U j X a) e)
        (fun p r u => s p r (map_certificate inclusive alpha u)) =
      (fun p r u => s p r (map_certificate inclusive beta u)) :=
    SectionStageExcision.section_extension_layer_path16 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_transport16 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain16 proper inclusive weaken rank U X) (s : section_extension_layer16 V (@res16 Cell proper inclusive weaken rank V U alpha X a))
    : transport (section_extension_layer16 V) (ap (fun j => @res16 Cell proper inclusive weaken rank V U j X a) e) s =
      (fun p r u => transport (fun v : certificate inclusive U p =>
        {x : X & @res16 Cell proper inclusive weaken rank (proper_region proper p) U
          (include_faces proper inclusive weaken v) X a =
          @const16 Cell proper inclusive weaken rank (proper_region proper p) X x})
        (ap (fun j => map_certificate inclusive j u) e) (s p r u)) :=
    SectionStageExcision.section_extension_layer_transport16 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_factor16 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain16 proper inclusive weaken rank U X) (s : section_extension_layer16 U a)
    : section_extension_layer_path16 e a s =
      section_extension_layer_transport16 e a
        (fun p r u => s p r (map_certificate inclusive alpha u)) @
      path_forall _ _ (fun p => path_forall _ _ (fun r => path_forall _ _ (fun u =>
        apD (s p r) (ap (fun j => map_certificate inclusive j u) e)))) :=
    SectionStageExcision.section_extension_layer_factor16 proper inclusive weaken rank X e a s.

  Definition section_extension_layer_total16 {V U : Cell -> Type0}
    {alpha beta : forall p, V p -> U p} (e : alpha = beta)
    (a : cochain16 proper inclusive weaken rank U X) (s : section_extension_layer16 U a)
    : path_sigma' (section_extension_layer16 V) (ap (fun j => @res16 Cell proper inclusive weaken rank V U j X a) e)
        (section_extension_layer_path16 e a s) =
      ap (fun j => @res17 Cell proper inclusive weaken rank V U j X (a;s)) e :=
    SectionStageExcision.section_extension_layer_total16 proper inclusive weaken rank X e a s.
End Layers.

Section Descent.
  Context `{Funext} {Cell : Type0} (proper inclusive : Cell -> Cell -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : Cell -> nat)
    (U L R I : Cell -> Type0)
    {propU : forall p, IsHProp (U p)} {propL : forall p, IsHProp (L p)}
    {propR : forall p, IsHProp (R p)} {propI : forall p, IsHProp (I p)}.
  Local Existing Instances propU propL propR propI.
  Context (lu : forall p, L p -> U p) (ru : forall p, R p -> U p)
    (il : forall p, I p -> L p) (ir : forall p, I p -> R p).
  Local Notation CU := (certificate inclusive U).
  Local Notation CL := (certificate inclusive L).
  Local Notation CR := (certificate inclusive R).
  Local Notation CI := (certificate inclusive I).
  Context (both : forall p, CL p -> CR p -> CI p)
    (neither : forall p, (CL p -> Empty) -> (CR p -> Empty) -> CU p -> Empty)
    (dl : forall p, Decidable (CL p)) (dr : forall p, Decidable (CR p)) (X : Type0).

  Local Definition inclusion_square : (fun p i => lu p (il p i)) =
    (fun p i => ru p (ir p i))
    := path_forall _ _ (fun p => path_forall _ _ (fun i => path_ishprop _ _)).
  Local Definition cell_square p (i : CI p)
    := ap (fun j => map_certificate inclusive j i) inclusion_square.

  Definition excision_square0 (a : cochain0 U X)
    : @res0 Cell I L il X (@res0 Cell L U lu X a) =
      @res0 Cell I R ir X (@res0 Cell R U ru X a)
    := ap (fun j => @res0 Cell I U j X a) inclusion_square.

  Definition excision_square1 (a : cochain1 proper inclusive weaken rank U X)
    : @res1 Cell proper inclusive weaken rank I L il X (@res1 Cell proper inclusive weaken rank L U lu X a) =
      @res1 Cell proper inclusive weaken rank I R ir X (@res1 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res1 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square2 (a : cochain2 proper inclusive weaken rank U X)
    : @res2 Cell proper inclusive weaken rank I L il X (@res2 Cell proper inclusive weaken rank L U lu X a) =
      @res2 Cell proper inclusive weaken rank I R ir X (@res2 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res2 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square3 (a : cochain3 proper inclusive weaken rank U X)
    : @res3 Cell proper inclusive weaken rank I L il X (@res3 Cell proper inclusive weaken rank L U lu X a) =
      @res3 Cell proper inclusive weaken rank I R ir X (@res3 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res3 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square4 (a : cochain4 proper inclusive weaken rank U X)
    : @res4 Cell proper inclusive weaken rank I L il X (@res4 Cell proper inclusive weaken rank L U lu X a) =
      @res4 Cell proper inclusive weaken rank I R ir X (@res4 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res4 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square5 (a : cochain5 proper inclusive weaken rank U X)
    : @res5 Cell proper inclusive weaken rank I L il X (@res5 Cell proper inclusive weaken rank L U lu X a) =
      @res5 Cell proper inclusive weaken rank I R ir X (@res5 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res5 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square6 (a : cochain6 proper inclusive weaken rank U X)
    : @res6 Cell proper inclusive weaken rank I L il X (@res6 Cell proper inclusive weaken rank L U lu X a) =
      @res6 Cell proper inclusive weaken rank I R ir X (@res6 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res6 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square7 (a : cochain7 proper inclusive weaken rank U X)
    : @res7 Cell proper inclusive weaken rank I L il X (@res7 Cell proper inclusive weaken rank L U lu X a) =
      @res7 Cell proper inclusive weaken rank I R ir X (@res7 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res7 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square8 (a : cochain8 proper inclusive weaken rank U X)
    : @res8 Cell proper inclusive weaken rank I L il X (@res8 Cell proper inclusive weaken rank L U lu X a) =
      @res8 Cell proper inclusive weaken rank I R ir X (@res8 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res8 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square9 (a : cochain9 proper inclusive weaken rank U X)
    : @res9 Cell proper inclusive weaken rank I L il X (@res9 Cell proper inclusive weaken rank L U lu X a) =
      @res9 Cell proper inclusive weaken rank I R ir X (@res9 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res9 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square10 (a : cochain10 proper inclusive weaken rank U X)
    : @res10 Cell proper inclusive weaken rank I L il X (@res10 Cell proper inclusive weaken rank L U lu X a) =
      @res10 Cell proper inclusive weaken rank I R ir X (@res10 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res10 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square11 (a : cochain11 proper inclusive weaken rank U X)
    : @res11 Cell proper inclusive weaken rank I L il X (@res11 Cell proper inclusive weaken rank L U lu X a) =
      @res11 Cell proper inclusive weaken rank I R ir X (@res11 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res11 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square12 (a : cochain12 proper inclusive weaken rank U X)
    : @res12 Cell proper inclusive weaken rank I L il X (@res12 Cell proper inclusive weaken rank L U lu X a) =
      @res12 Cell proper inclusive weaken rank I R ir X (@res12 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res12 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square13 (a : cochain13 proper inclusive weaken rank U X)
    : @res13 Cell proper inclusive weaken rank I L il X (@res13 Cell proper inclusive weaken rank L U lu X a) =
      @res13 Cell proper inclusive weaken rank I R ir X (@res13 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res13 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square14 (a : cochain14 proper inclusive weaken rank U X)
    : @res14 Cell proper inclusive weaken rank I L il X (@res14 Cell proper inclusive weaken rank L U lu X a) =
      @res14 Cell proper inclusive weaken rank I R ir X (@res14 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res14 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square15 (a : cochain15 proper inclusive weaken rank U X)
    : @res15 Cell proper inclusive weaken rank I L il X (@res15 Cell proper inclusive weaken rank L U lu X a) =
      @res15 Cell proper inclusive weaken rank I R ir X (@res15 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res15 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square16 (a : cochain16 proper inclusive weaken rank U X)
    : @res16 Cell proper inclusive weaken rank I L il X (@res16 Cell proper inclusive weaken rank L U lu X a) =
      @res16 Cell proper inclusive weaken rank I R ir X (@res16 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res16 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition excision_square17 (a : cochain17 proper inclusive weaken rank U X)
    : @res17 Cell proper inclusive weaken rank I L il X (@res17 Cell proper inclusive weaken rank L U lu X a) =
      @res17 Cell proper inclusive weaken rank I R ir X (@res17 Cell proper inclusive weaken rank R U ru X a)
    := ap (fun j => @res17 Cell proper inclusive weaken rank I U j X a) inclusion_square.

  Definition previous_excision_contract1 : IsPullback excision_square1 :=
    SectionStageExcision.excision1 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract2 : IsPullback excision_square2 :=
    SectionStageExcision.excision2 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract3 : IsPullback excision_square3 :=
    SectionStageExcision.excision3 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract4 : IsPullback excision_square4 :=
    SectionStageExcision.excision4 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract5 : IsPullback excision_square5 :=
    SectionStageExcision.excision5 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract6 : IsPullback excision_square6 :=
    SectionStageExcision.excision6 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract7 : IsPullback excision_square7 :=
    SectionStageExcision.excision7 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract8 : IsPullback excision_square8 :=
    SectionStageExcision.excision8 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract9 : IsPullback excision_square9 :=
    SectionStageExcision.excision9 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract10 : IsPullback excision_square10 :=
    SectionStageExcision.excision10 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract11 : IsPullback excision_square11 :=
    SectionStageExcision.excision11 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract12 : IsPullback excision_square12 :=
    SectionStageExcision.excision12 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract13 : IsPullback excision_square13 :=
    SectionStageExcision.excision13 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract14 : IsPullback excision_square14 :=
    SectionStageExcision.excision14 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract15 : IsPullback excision_square15 :=
    SectionStageExcision.excision15 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract16 : IsPullback excision_square16 :=
    SectionStageExcision.excision16 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
  Definition previous_excision_contract17 : IsPullback excision_square17 :=
    SectionStageExcision.excision17 proper inclusive weaken rank U L R I lu ru il ir both neither dl dr X.
End Descent.

About previous_excision_contract17.
Print Assumptions previous_excision_contract17.
