{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.DiagonalClassDetection where

-- A null restriction to the actual common cyclic subgroup gives an
-- order-four lift of the diagonal edge.  The finite splitting theorem
-- then nulls the original diagonal class, with no extension hypothesis.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; isSetBool)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as EMP
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
import SyntheticGeometry.Cellular.LowerOrbit.Classes as Classes
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class
import SyntheticGeometry.BS3.LowerGeometry.RelativeClassSection as Relative
import SyntheticGeometry.BS3.LowerGeometry.CohomologyClassGroup as C
import SyntheticGeometry.BS3.LowerGeometry.ConcreteWordResidues as Coefficients
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation as P
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicSplitting as D
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.RelatorCoordinates as R

private
  module Common = GroupStr (S.Common .snd)
abstract
  generator-four : W.value S.Common S.common-generator S.common-generator (W.fourth W.first)
    ≡ Common.1g
  generator-four = Σ≡Prop (λ z → isSetBool (S.common-member z) true)
    {u = W.value S.Common S.common-generator S.common-generator (W.fourth W.first)}
    {v = Common.1g} refl

module Null {ℓ : Level} {Z : Type ℓ} (level-Z : isOfHLevel 4 Z)
  (connected : isConnected 3 Z) (f : EM.EM₁ S.Dic3 → Z)
  (null : Relative.nullity S.common-dic3 f) where
  private
    e = FromClass.bundle S.Dic3 Z level-Z f
    module E = Class.Extension S.Dic3 Z level-Z f using (surjects)
    module Lift = Relative.Lift S.common-dic3 level-Z f null using (lift; projects)
    module G = GroupStr (total e .snd)
    y : total e .fst
    y = Lift.lift .fst S.common-generator
    over-y : proj e .fst y ≡ P.edge-d
    over-y = Lift.projects S.common-generator
    fourth : G._·_ (G._·_ y y) (G._·_ y y) ≡ G.1g
    fourth = sym (W.natural Lift.lift S.common-generator S.common-generator (W.fourth W.first))
      ∙ cong (Lift.lift .fst) generator-four ∙ IsGroupHom.pres1 (Lift.lift .snd)
  nullhomotopy : PT.∥ ((x : EM.EM₁ S.Dic3) → f EM.embase ≡ f x) ∥₁
  nullhomotopy = PT.map
    (λ { (x , px) → let section = D.Diagonal.split-from-four e x y px over-y fourth in
      FromClass.section-to-null S.Dic3 Z level-Z f (section .fst) (section .snd) })
    (E.surjects connected P.diagonal)

module Cohomology {ℓ : Level} (A : AbGroup ℓ) where
  private
    module Coeff = Coefficients.Coefficients A using (Z; Y; level-Y; connected-Y)
  diagonal : Group ℓ
  diagonal = AbGroup→Group (C.second (EM.EM₁ S.Dic3) A)
  common : Group ℓ
  common = AbGroup→Group (C.second (EM.EM₁ S.Common) A)
  restriction : GroupHom diagonal common
  restriction = C.pull (EMP.inducedFun-EM₁ S.common-dic3) Coeff.Z
  private
    module G = GroupStr (diagonal .snd)
    module H = GroupStr (common .snd)
    module F = IsGroupHom (restriction .snd)
  null-class : (z : diagonal .fst) → restriction .fst z ≡ H.1g → z ≡ G.1g
  null-class = ST.elim (λ z → isSetΠ (λ _ → isProp→isSet (ST.squash₂ _ _))) on-map
    where
    on-map : (f : EM.EM₁ S.Dic3 → typ Coeff.Y)
      → restriction .fst ST.∣ f ∣₂ ≡ H.1g → ST.∣ f ∣₂ ≡ G.1g
    on-map f zero = PT.rec (ST.squash₂ _ _) finish (Classes.class-path zero)
      where
      finish : (f ∘ EMP.inducedFun-EM₁ S.common-dic3) ≡ (λ _ → pt Coeff.Y)
        → ST.∣ f ∣₂ ≡ G.1g
      finish same = PT.rec (ST.squash₂ _ _)
        (λ h → cong ST.∣_∣₂ (funExt (λ x → sym (h x) ∙ cong (λ g → g EM.embase) same)))
        (Null.nullhomotopy Coeff.level-Y Coeff.connected-Y f
          (λ x → cong (λ g → g EM.embase) same ∙ sym (cong (λ g → g x) same)))
  injective : (x y : diagonal .fst) → restriction .fst x ≡ restriction .fst y → x ≡ y
  injective x y same = R.agree diagonal x y
    (null-class (G._·_ x (G.inv y))
      (F.pres· x (G.inv y) ∙ cong₂ H._·_ same (F.presinv y) ∙ H.·InvR (restriction .fst y)))
