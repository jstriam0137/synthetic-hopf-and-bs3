{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EightRunResult where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.JamesFibre using (Map; Chart)

private
  module EightRunCross where
    -- Subtract the bottom axis. The remaining readout on seven-spheres
    -- factors through S⁵ by the suspended smash coordinate and Freudenthal.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso; ⋀S∙)
    open import Cubical.HITs.SmashProduct using (Smash; ⋀→Smash; proj; gluel; gluer; basel; baser)
    open import Cubical.HITs.Susp using (toSuspPointed; ΩSuspAdjointIso)
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    import RelativeBottomAxes as A
    open import StemSeven.EightRunControl using (u; Y; L; module Along)
    open import StemSeven.EightRunDetector using (X; Z; D; χ; U; Flat; module Build)

    private
      M' = Smash (S₊∙ 2) (S₊∙ 3)
      j = SphereSmashIso 2 3
      small : S₊ 5 → M'
      small = ⋀→Smash {A = S₊∙ 2} {B = S₊∙ 3} ∘ Iso.inv j
      abstract
        value : (x : X) (z : Z) → small (χ x z) ≡ proj x z
        value x z = cong (⋀→Smash {A = S₊∙ 2} {B = S₊∙ 3}) (Iso.ret j (P.inr (x , z)))
        pointed : small (ptSn 5) ≡ basel
        pointed = cong small (sym (snd (⋀S∙ 2 3)))
          ∙ cong (⋀→Smash {A = S₊∙ 2} {B = S₊∙ 3}) (Iso.ret j (P.inl tt))

        remove : (a b : Y) → sym (a ∙ sym b) ∙ a ≡ b
        remove a b = cong (_∙ a) (symDistr a (sym b)) ∙ sym (assoc _ _ _)
          ∙ cong (b ∙_) (lCancel a) ∙ sym (rUnit b)

        invert : (a b : Y) → sym a ∙ b ≡ refl → a ≡ b
        invert a b p = rUnit a ∙ cong (a ∙_) (sym p) ∙ assoc _ _ _
          ∙ cong (_∙ b) (rCancel a) ∙ sym (lUnit b)

        desuspend : (z : S₊ 7 → typ D) → T.∥ Σ[ y ∈ (S₊ 7 → S₊ 5) ] U ∘ y ≡ z ∥₁
        desuspend z = T.map (λ h → (λ x → fst (h x)) , funExt λ x → snd (h x))
          (Dim.sphere 7 (λ x → fiber U (z x))
            (λ x → isConnectedFunSubtr 8 2 U (isConnectedσ 4 (sphereConnected 5)) (z x)))

    module For (q : Map) (s : Chart q) (h : Flat)
      (f : A.Full → Y) (bottom : (x : X) → f (P.inr (x , refl)) ≡ refl) where
      open Build q s h
      private
        a : X → Z → Y
        a x z = f (P.inr (x , u z))
        b = a (ptSn 2)
        at0 : (x : X) → a x (ptSn 3) ≡ refl
        at0 x = cong (λ p → f (P.inr (x , p))) (snd (toSuspPointed (S₊∙ 3))) ∙ bottom x

        delta : M' → Y
        delta basel = refl
        delta baser = refl
        delta (proj x z) = a x z ∙ sym (b z)
        delta (gluel x i) = (cong (_∙ sym (b (ptSn 3)))
          (at0 x ∙ sym (at0 (ptSn 2))) ∙ rCancel _) i
        delta (gluer z i) = rCancel (b z) i
      d : S₊∙ 5 →∙ L
      d = delta ∘ small , cong delta pointed

      private
        adj = ΩSuspAdjointIso {A = S₊∙ 5} {B = S₊∙ 3}
        w : typ D → Y
        w p = refl ∙∙ cong (fst (Iso.fun adj d)) p ∙∙ refl
        read = w ∘ full
        diff : A.Full → Y
        diff z = sym (read z) ∙ f z

        abstract
          match : (x : X) (z : Z) → diff (P.inr (x , u z)) ≡ b z
          match x z = cong (λ v → sym v ∙ a x z)
            (cong w (on x z) ∙ cong (λ k → fst k (χ x z)) (Iso.ret adj d)
              ∙ cong delta (value x z)) ∙ remove (a x z) (b z)
          base : diff (P.inr (ptSn 2 , refl)) ≡ refl
          base = cong (λ p → diff (P.inr (ptSn 2 , p))) (sym (snd (toSuspPointed (S₊∙ 3))))
            ∙ match (ptSn 2) (ptSn 3) ∙ at0 (ptSn 2)

        module C = Along diff (λ x z → match x z ∙ sym (match (ptSn 2) z)) base

      abstract
        cover : (y : S₊ 7 → A.Full) → T.∥ Σ[ z ∈ (S₊ 7 → S₊ 5) ] fst d ∘ z ≡ f ∘ y ∥₁
        cover y = T.map2 (λ { (z , p) e → z , funExt λ x →
          sym (cong (λ k → fst k (z x)) (Iso.ret adj d))
          ∙ cong w (funExt⁻ p x) ∙ invert _ _ (funExt⁻ e x) })
          (desuspend (full ∘ y)) (C.zero y)

private
  module EightRunFibre where
    -- The full relative fibre contributes only products with η₆ in
    -- the loop space. No connectivity extension of the axes model is needed.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
    open import Cubical.Algebra.Group.Morphisms
    open import HopfLiftDesuspension using (lift-over-sphere)
    import JamesRimPrimaryLift as J
    import RelativeBottomAxes as A
    open import StemSeven.JamesThirdStem using (EtaOnto)
    open import StemSeven.JamesEta using (η₆)
    open import SuspendedEtaChain using (η₅)
    open import StemSeven.EtaPre using (module With)
    open import StemSeven.EightRun using (seven-five)
    open import StemSeven.EightRunRetract using (Retraction; retract; F)
    open import StemSeven.EightRunControl using (Y; L)
    open import StemSeven.EightRunDetector using (X; Flat; flat)

    by = With.At.by η₅ L
    read = π'∘∙Hom 6 J.realize
    Fibre = (x : π' 7 J.Q.fib) → isInIm by (fst read x)

    private
      Factors : {B : Type₀} → (S₊ 7 → B) → Type₀
      Factors {B} f = T.∥ Σ[ a ∈ (S₊ 6 → B) ] a ∘ fst η₆ ≡ f ∥₁
      abstract
        extract : {B : Pointed₀} (f : S₊∙ 7 →∙ B) →
          isInIm (With.At.by η₅ B) ST.∣ f ∣₂ → Factors (fst f)
        extract {B} f = T.rec T.squash₁ (λ { (z , p) → use z p })
          where
          use : (z : π' 6 B) → fst (With.At.by η₅ B) z ≡ ST.∣ f ∣₂ → Factors (fst f)
          use = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ a p →
            T.map (λ r → fst a , cong fst r)
              (Iso.fun (ST.PathIdTrunc₀Iso {a = a ∘∙ η₆} {b = f}) p)

        after : {B D : Type₀} (g : B → D) (f : S₊ 7 → B) → Factors f → Factors (g ∘ f)
        after g f = T.map λ { (a , p) → g ∘ a , cong (g ∘_) p }

        first : EtaOnto → (z : S₊ 7 → X) → Factors z
        first eta z = Tr.rec T.squash₁ (λ p →
          let t = lift-over-sphere 4 (z , p)
          in subst Factors (cong fst (snd t)) (after (fst HopfMap) (fst (fst t))
            (extract (fst t) (eta ST.∣ fst t ∣₂))))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (sphereConnected 2)) (z (ptSn 7)) (ptSn 2)))

        other : (z : S₊ 7 → S₊ 5) → Factors z
        other z = Tr.rec T.squash₁ (λ p → extract (z , p) (seven-five ST.∣ z , p ∣₂))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 4 (sphereConnected 5)) (z (ptSn 7)) (ptSn 5)))

        append : (f g : S₊ 7 → Y) → Factors f → Factors g → Factors (λ x → f x ∙ g x)
        append f g = T.map2 λ { (a , p) (b , r) → (λ x → a x ∙ b x) ,
          funExt λ x → cong₂ _∙_ (funExt⁻ p x) (funExt⁻ r x) }

        point : (f : S₊∙ 7 →∙ L) → Factors (fst f) → isInIm by ST.∣ f ∣₂
        point f = T.rec T.squash₁ λ { (a , p) → Tr.rec T.squash₁
          (λ e → T.∣ ST.∣ a , e ∣₂ , cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) p) ∣₁)
          (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedSubtr 3 1 (sphereConnected 3)) _ _)
            (a (ptSn 6)) refl)) }

      module WithData (q : Map) (s : Chart q) (eta : EtaOnto)
        (t : Retraction) (h : Flat) (readout : F → Y) where
        low : X → Y
        low = readout ∘ fst J.bottom
        r = fst t
        diff : F → Y
        diff y = sym (low (r y)) ∙ readout y
        zero : (x : X) → diff (fst J.bottom x) ≡ refl
        zero x = cong (λ z → sym (low z) ∙ low x) (snd t x) ∙ lCancel _
        full = diff ∘ invEq A.flatten
        bottom : (x : X) → full (P.inr (x , refl)) ≡ refl
        bottom x = cong diff (retEq A.flatten (fst J.bottom x)) ∙ zero x
        module Cross = EightRunCross.For q s h full bottom
        abstract
          right : (y : S₊ 7 → F) → Factors (diff ∘ y)
          right y = T.rec T.squash₁ (λ { (z , p) → subst Factors
            (p ∙ funExt λ x → cong diff (retEq A.flatten (y x)))
            (after (fst Cross.d) z (other z)) }) (Cross.cover (fst A.flatten ∘ y))

          both : (y : S₊ 7 → F) → Factors (readout ∘ y)
          both y = subst Factors (funExt λ x → assoc _ _ _
            ∙ cong (_∙ readout (y x)) (rCancel _) ∙ sym (lUnit _))
            (append (low ∘ r ∘ y) (diff ∘ y) (after low _ (first eta (r ∘ y))) (right y))

    abstract
      factor : (q : Map) → Chart q → EtaOnto → (g : F → Y) (y : S₊ 7 → F) → Factors (g ∘ y)
      factor q s eta g y = T.rec T.squash₁ (λ t → T.rec T.squash₁
        (λ h → WithData.both q s eta t h g y) flat) retract

      fibre : (q : Map) → Chart q → EtaOnto → Fibre
      fibre q s eta = ST.elim (λ _ → isProp→isSet T.squash₁) λ y →
        point (J.realize ∘∙ y) (factor q s eta (fst J.realize) (fst y))

private
  module EightRunStage where
    -- Match the top projection by a product, subtract it, and use the
    -- full relative fibre on the difference. Transpose by adjunction.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.HITs.Susp using (merid; north; south)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    import JamesRimPrimaryLift as J
    open import SuspendedEtaChain using (η₅)
    open import StemSeven.JamesEta using (η₆; η₇)
    open import StemSeven.JamesThirdStem using (EtaOnto)
    open import StemSeven.TripleTop using (Triples)
    open import StemSeven.RimRunDetect using (NonzeroCube)
    open import StemSeven.EtaPre using (module With)
    open import StemSeven.EightRun using (module AtTarget; finish)
    open import StemSeven.EightRunControl using (L)
    open EightRunFibre using (Fibre; by; read; fibre)
    open import StemSeven.EightRunProjection using (project)
    open import StemSeven.EightRunCube using (Match; pre; module For)
    open import StemSeven.LowerLift using (Eight)

    word = π'∘∙Hom 6 J.read-word
    private
      open IsGroupHom
      module X = GroupStr (snd (π'Gr 6 J.stage))
      module Y = GroupStr (snd (π'Gr 6 (S₊∙ 4)))
      module V = GroupStr (snd (π'Gr 6 L))
      module W = GroupStr (snd (π'Gr 5 L))
      module S = AtTarget (S₊∙ 3)
      adj₆ = ST.setTruncIso (botᵣIso {A = S₊∙ 2} 6)
      adj₇ = ST.setTruncIso (botᵣIso {A = S₊∙ 2} 7)

      abstract
        natural : (z : π' 7 J.Q.fib) → fst read z ≡ fst word (fst (J.Q.fib→A 6) z)
        natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ST.∣_∣₂ (∘∙-assoc J.read-word (fst , refl) f)

        via : Fibre → (x : π' 7 J.stage) → isInKer project x → isInIm by (fst word x)
        via h x p = T.rec T.squash₁ (λ { (z , r) → T.map
          (λ { (a , e) → a , e ∙ natural z ∙ cong (fst word) r }) (h z) })
          (J.Q.Ker-A→B⊂Im-fib→A 6 x p)

        solve : Fibre → (x : π' 7 J.stage) (z : π' 6 J.stage) →
          fst project (fst pre z) ≡ fst project x → isInIm by (fst word x)
        solve h x z eq = T.map (λ { (a , p) → a W.· b , pres· (snd by) a b
          ∙ cong₂ V._·_ p (sym (With.commute η₅ J.read-word z))
          ∙ sym (pres· (snd word) diff y) ∙ cong (fst word) cancel }) (via h diff null)
          where
          y diff : π' 7 J.stage
          y = fst pre z
          diff = x X.· X.inv y
          b : π' 6 L
          b = fst (π'∘∙Hom 5 J.read-word) z
          null : isInKer project diff
          null = pres· (snd project) x _ ∙ cong (fst project x Y.·_)
            (presinv (snd project) y ∙ cong Y.inv eq) ∙ Y.·InvR _
          cancel : diff X.· y ≡ x
          cancel = sym (X.·Assoc _ _ _) ∙ cong (x X.·_) (X.·InvL y) ∙ X.·IdR x

        transpose : (x : π' 6 L) → fst S.h (Iso.fun adj₆ x) ≡ Iso.fun adj₇ (fst by x)
        transpose = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
          (cong (Iso.fun (botᵣIso {A = S₊∙ 2} 6) f ∘∙_) (sym (With.to-normal η₆))
            ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
              , sym (rUnit refl)))

    abstract
      stage : (q : Map) → Chart q → EtaOnto → (a : π' 8 (S₊∙ 5)) → Triples a → NonzeroCube →
        (x : π' 7 J.stage) → isInIm by (fst word x)
      stage q s eta a e nz x = T.rec T.squash₁ (λ { (z , p) → solve (fibre q s eta) x z p })
        (For.match q s a e nz x)

      onto : (q : Map) → Chart q → EtaOnto → (a : π' 8 (S₊∙ 5)) → Triples a → NonzeroCube →
        isSurjective word → isSurjective S.h
      onto q s eta a e nz cover y = T.rec T.squash₁ (λ { (x , p) → T.map
        (λ { (u , r) → Iso.fun adj₆ u , transpose u ∙ cong (Iso.fun adj₇) (r ∙ p)
           ∙ Iso.sec adj₇ y }) (stage q s eta a e nz x) }) (cover (Iso.inv adj₇ y))

      from-stage : (q : Map) → Chart q → EtaOnto → (a : π' 8 (S₊∙ 5)) → Triples a → NonzeroCube →
        isSurjective word → Eight
      from-stage q s eta a e nz cover = finish (onto q s eta a e nz cover)

-- Only the transition from the seven-skeleton to the six-skeleton
-- remains. A lift after reading into ΩS³ is sufficient.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels using (isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; sphereElim)
import Cubical.HITs.Sn.Multiplication
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import JamesRimPrimaryLift as J
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.PairCollapse using (inc)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.CellChain as Cells
import StemSeven.NineRunLift as High
open import StemSeven.NineRunExcision using (Through)
open import StemSeven.EightRunLift using (module On)
open EightRunStage using (word; from-stage)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.TripleTop using (Triples)
open import StemSeven.RimRunDetect using (NonzeroCube)
open import StemSeven.LowerLift using (Eight)

private
  abstract
    section : (y : S₊ 7 → L) → T.∥ Σ[ z ∈ (S₊ 7 → R) ] fst ∘ z ≡ y ∥₁
    section y = Tr.rec T.squash₁ (λ p → T.∣ (λ x → y x , h p x) , refl ∣₁)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2))
        (pt BT) (b (y (ptSn 7)))))
      where
      P' : S₊ 7 → Type₀
      P' x = pt BT ≡ b (y x)
      h : P' (ptSn 7) → (x : S₊ 7) → P' x
      h = sphereElim 6 {A = P'} (λ x → isOfHLevelPlus 4 (isOfHLevelPath' 3
        (Tr.isOfHLevelTrunc 4) (pt BT) (b (y x))))

    pointed : ((y : S₊ 7 → L) → Through 7 (fst J.read-word) y) → isSurjective word
    pointed cover = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.rec T.squash₁ (λ { (z , p) → Tr.rec T.squash₁ (λ a →
        T.∣ ST.∣ z , a ∣₂ , cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) p) ∣₁)
          (fst (isConnectedPath 1 c (z (ptSn 7)) (pt J.stage))) }) (cover (fst f))
      where
      c : isConnected 2 (typ J.stage)
      c = isConnectedCofib 0 (isConnectedFunCancel' _ (λ _ → tt) 1
        (isConnected→isConnectedFun 2 (isConnectedSubtr 2 1 (sphereConnected 2)))
        (isConnected→isConnectedFun 1 (isConnectedSubtr 1 3
          (isConnectedRetractFromIso 4 (Cubical.HITs.Sn.Multiplication.IsoSphereJoin 1 1) (sphereConnected 3)))))

module For (e : Enhanced) where
  open Enhanced e
  open High.On e using (X₆; X₇; r₇; g)
  open Cells.On t using (link; covers)
  Local = (y : S₊ 7 → X₇) → T.∥ Σ[ z ∈ (S₊ 7 → X₆) ] (r₇ ∘ inc a₆) ∘ z ≡ r₇ ∘ y ∥₁
  private
    w : X₇ → R
    w = g ∘ inc a₇
    abstract
      conn : isConnectedFun 8 w
      conn = isConnectedComp g (inc a₇) 8
        (isConnectedComp link (inc a₉ ∘ inc a₈) 8 (isConnectedFunSubtr 8 2 _ covers)
          (isConnectedComp (inc a₉) (inc a₈) 8
            (inrConnected 8 (λ _ → tt) a₉ (isConnected→isConnectedFun 8 (isConnectedSubtr 8 2 (sphereConnected 9))))
            (inrConnected 8 (λ _ → tt) a₈ (isConnected→isConnectedFun 8 (isConnectedSubtr 8 1 (sphereConnected 8))))))
        (inrConnected 8 (λ _ → tt) a₇ (isConnected→isConnectedFun 8 (sphereConnected 7)))

  abstract
    seven : (y : S₊ 7 → L) → Through 7 r₇ y
    seven y = T.rec T.squash₁ (λ { (z , p) → T.map
      (λ h → (λ x → fst (h x)) , funExt (λ x → cong fst (snd (h x))) ∙ p)
      (Dim.sphere 7 (λ x → fiber w (z x)) (λ x → conn (z x))) }) (section y)

    two : Local → (y : S₊ 7 → L) → Through 7 (fst J.read-word) y
    two low y = T.rec T.squash₁ (λ { (z , p) → T.rec T.squash₁ (λ { (v , r) →
      T.map (λ { (b , t) → b , t ∙ r ∙ p }) (On.two e (r₇ ∘ inc a₆) v) }) (low z) }) (seven y)

    onto : Local → isSurjective word
    onto low = pointed (two low)

abstract
  finish : (q : Map) → Chart q → EtaOnto → (a : π' 8 (S₊∙ 5)) → Triples a → NonzeroCube →
    (e : Enhanced) → For.Local e → Eight
  finish q s eta a third nz e low = from-stage q s eta a third nz (For.onto e low)
