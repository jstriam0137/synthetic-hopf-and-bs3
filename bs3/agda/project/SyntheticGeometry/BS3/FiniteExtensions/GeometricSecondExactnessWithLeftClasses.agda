{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.GeometricSecondExactnessWithLeftClasses where

-- Transfer the proved finite restriction calculation to the literal
-- geometric diagram.  The three classifying squares used below are
-- produced from its fundamental-group coordinates.  The left object is
-- allowed to be a genuine two-dimensional space, using only the actual
-- equivalence of its degree-two class restriction.  The diagonal class
-- is recovered uniquely from its common restriction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr; πFun)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.EilenbergMacLane1 as EM
import SyntheticGeometry.Cellular.LowerOrbit.Classes as Classes
import SyntheticGeometry.Cellular.LowerOrbit.SecondExactness as Exact
import SyntheticGeometry.Cellular.LowerOrbit.DiagonalExtension as Extension
open import SyntheticGeometry.Cellular.LowerOrbit.CharacterPushout using (pi-comp)
import SyntheticGeometry.BS3.Octahedral.LowerGroupCoordinates as Coordinates
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.SignCharacters as Sign
import SyntheticGeometry.BS3.LowerGeometry.CohomologyClassGroup as H
import SyntheticGeometry.BS3.LowerGeometry.BinaryAxialRestriction as Binary
import SyntheticGeometry.BS3.LowerGeometry.DiagonalClassDetection as Diagonal
import SyntheticGeometry.BS3.FiniteExtensions.ChartCohomology as Chart
import SyntheticGeometry.BS3.FiniteExtensions.ChartClassifier as Classifier

private
  variable ℓA ℓB ℓC : Level

set-surjection-equiv : {A : Type ℓA} {B : Type ℓB} → isSet B
  → (f : A → B) → ((x y : A) → f x ≡ f y → x ≡ y)
  → ((b : B) → PT.∥ fiber f b ∥₁) → isEquiv f
set-surjection-equiv set-B f injective onto .equiv-proof b = center , fiber-prop center
  where
  fiber-prop : isProp (fiber f b)
  fiber-prop (x , p) (y , q) = Σ≡Prop (λ _ → set-B _ _) (injective x y (p ∙ sym q))
  center : fiber f b
  center = PT.rec fiber-prop (λ x → x) (onto b)

module Matching {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (set-C : isSet C) (u : A → C) (v : B ≃ C) where
  Compatible = Σ[ p ∈ A × B ] u (p .fst) ≡ v .fst (p .snd)
  projection : Compatible → A
  projection x = x .fst .fst
  inverse : A → Compatible
  inverse a = (a , invEq v (u a)) , sym (secEq v (u a))
  inverse-projection : (p : Compatible) → inverse (projection p) ≡ p
  inverse-projection ((a , b) , q) = Σ≡Prop (λ _ → set-C _ _)
    (ΣPathP (refl , cong (invEq v) q ∙ retEq v b))
  equivalence : isEquiv projection
  equivalence = isoToIsEquiv (iso projection inverse (λ _ → refl) inverse-projection)

module Geometry {ℓJ ℓU ℓV ℓL ℓT ℓC : Level}
  {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV} {L : Type ℓL} {T : Type ℓT}
  (u : J → U) (v : J → V) (j : J)
  (l : P.Pushout u v → L) (r : P.Pushout u v → T)
  (cj : isConnected 2 J) (cu : isConnected 2 U) (cv : isConnected 2 V)
  (cl : isConnected 2 L) (ct : isConnected 2 T)
  (tj : isGroupoid (Tr.∥ J ∥ 4)) (tu : isGroupoid (Tr.∥ U ∥ 4))
  (tv : isGroupoid (Tr.∥ V ∥ 4))
  (tt : isGroupoid (Tr.∥ T ∥ 4))
  (coordinates : Coordinates.Geometry.Coordinates u v j l r)
  (diagonal-extension : Extension.DiagonalExtension ℓC v) where
  private
    module G = Coordinates.Geometry u v j l r
    module D = G.Diagram using (J∙; U∙; V∙; L∙; T∙; ju; jv; iu; iv; lp; rp)
    open G.Algebra.Coordinates coordinates
    module E = Exact.Diagram u v l r using (Compatible; restriction; ExactAt)

  LeftClasses : Type (ℓ-max ℓL (ℓ-suc ℓC))
  LeftClasses = (A : AbGroup ℓC) → isEquiv
    (H.pull (Classifier.Classifier.classify D.L∙ cl l-iso .fst) (EM∙ A 3) .fst)

  module Coefficient (A : AbGroup ℓC)
    (left-classes : isEquiv
      (H.pull (Classifier.Classifier.classify D.L∙ cl l-iso .fst) (EM∙ A 3) .fst)) where
    private
      Z = EM∙ A 3
      Y = pt Z ≡ pt Z
      level-Y : isOfHLevel 4 Y
      level-Y = hLevelEM A 3 _ _
      module Finite = Binary.Cohomology A using (L; T; U; axis; frame; restriction; equivalence)
      module Diag = Diagonal.Cohomology A using (restriction; injective)
      JH = H.Maps.group J Z
      UH = H.Maps.group U Z
      VH = H.Maps.group V Z
      LH = H.Maps.group L Z
      TH = H.Maps.group T Z
      module UG = GroupStr (UH .snd)
      eJ = isoToEquiv (Chart.classes D.J∙ cj j-iso tj A .fst)
      u-isomorphism : GroupIso Finite.U UH
      u-isomorphism = Chart.classes D.U∙ cu u-iso tu A
      eU = isoToEquiv (u-isomorphism .fst)
      eV = isoToEquiv (Chart.classes D.V∙ cv v-iso tv A .fst)
      eL : Finite.L .fst ≃ LH .fst
      eL = H.pull (Classifier.Classifier.classify D.L∙ cl l-iso .fst) Z .fst , left-classes
      eT = isoToEquiv (Chart.classes D.T∙ ct t-iso tt A .fst)
      module UMap = IsGroupHom (u-isomorphism .snd)
      source = isoToEquiv (prodIso (equivToIso eL) (equivToIso eT))

      pull-u : UH .fst → JH .fst
      pull-u = H.pull u Z .fst
      pull-v : VH .fst → JH .fst
      pull-v = H.pull v Z .fst
      lu : D.U∙ →∙ D.L∙
      lu = D.lp ∘∙ D.iu
      ru : D.U∙ →∙ D.T∙
      ru = D.rp ∘∙ D.iu

      diagonal-square : (a : H.Maps.Classes (EM.EM₁ S.Dic3) Z)
        → pull-v (eV .fst a) ≡ eJ .fst (Diag.restriction .fst a)
      diagonal-square = Chart.natural cj cv j-iso v-iso D.jv S.common-dic3 jv-square Z
      left-square : (a : Finite.L .fst)
        → H.pull (lu .fst) Z .fst (eL .fst a) ≡ eU .fst (Finite.axis .fst a)
      left-square = Chart.natural cu cl u-iso l-iso lu Sign.axial-character
        (λ p → cong (Iso.fun (l-iso .fst)) (pi-comp D.iu D.lp p) ∙ lu-square p) Z
      right-square : (a : Finite.T .fst)
        → H.pull (ru .fst) Z .fst (eT .fst a) ≡ eU .fst (Finite.frame .fst a)
      right-square = Chart.natural cu ct u-iso t-iso ru S.q16-inclusion
        (λ p → cong (Iso.fun (t-iso .fst)) (pi-comp D.iu D.rp p) ∙ ru-square p) Z

      diagonal-injective : (x y : VH .fst) → pull-v x ≡ pull-v y → x ≡ y
      diagonal-injective x y same = sym (secEq eV x)
        ∙ cong (eV .fst) (Diag.injective (invEq eV x) (invEq eV y)
          (isoFunInjective (equivToIso eJ) _ _
            (sym (diagonal-square (invEq eV x)) ∙ cong pull-v (secEq eV x)
              ∙ same ∙ cong pull-v (sym (secEq eV y)) ∙ diagonal-square (invEq eV y))))
        ∙ secEq eV y
      diagonal-onto : (a : JH .fst) → PT.∥ fiber pull-v a ∥₁
      diagonal-onto = ST.elim (λ _ → isProp→isSet PT.squash₁)
        (λ f → PT.map (λ { (g , h) → ST.∣ g ∣₂ , cong ST.∣_∣₂ (funExt h) })
          (diagonal-extension Y level-Y f))
      diagonal-equiv : VH .fst ≃ JH .fst
      diagonal-equiv = pull-v , set-surjection-equiv ST.squash₂ pull-v diagonal-injective diagonal-onto
      module Match = Matching ST.squash₂ pull-u diagonal-equiv using (projection; equivalence)

      axial : LH .fst × TH .fst → UH .fst
      axial (a , b) = UG._·_ (UG.inv (H.pull (lu .fst) Z .fst a)) (H.pull (ru .fst) Z .fst b)
      axial-square : (p : Finite.L .fst × Finite.T .fst)
        → axial (source .fst p) ≡ eU .fst (Finite.restriction p)
      axial-square (a , b) = cong₂ UG._·_ (cong UG.inv (left-square a)) (right-square b)
        ∙ cong₂ UG._·_ (sym (UMap.presinv (Finite.axis .fst a))) refl
        ∙ sym (UMap.pres· (GroupStr.inv (Finite.U .snd) (Finite.axis .fst a)) (Finite.frame .fst b))
      axial-equiv : isEquiv axial
      axial-equiv = rCancelIsEquiv axial (source .fst)
        (subst isEquiv (sym (funExt axial-square))
          (compEquiv (Finite.restriction , Finite.equivalence) eU .snd)) (source .snd)
      projected : (p : LH .fst × TH .fst)
        → Match.projection (E.restriction Z p) ≡ axial p
      projected (a , b) = ST.elim2 (λ x y → isProp→isSet
        (ST.squash₂ (Match.projection (E.restriction Z (x , y))) (axial (x , y))))
        (λ f g → refl) a b

    exact : E.ExactAt Z
    exact = lCancelIsEquiv Match.projection (E.restriction Z)
      (subst isEquiv (sym (funExt projected)) axial-equiv) Match.equivalence

  exactness : LeftClasses → (A : AbGroup ℓC) → Exact.Diagram.ExactAt u v l r (EM∙ A 3)
  exactness classes A = Coefficient.exact A (classes A)
