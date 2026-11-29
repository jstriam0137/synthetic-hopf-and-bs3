{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.PulledWordWitness where

-- Restriction preserves the actual lifted word values.  The source lifts
-- are produced by the central extension of the restricted map itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as EMP
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.ClassExtensionMorphism
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class
import SyntheticGeometry.BS3.LowerGeometry.ExtensionLifting as Lift
import SyntheticGeometry.BS3.LowerGeometry.ExtensionWords as L
import SyntheticGeometry.BS3.LowerGeometry.ClassWordWitness as J
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W

reflects : ∀ {ℓG ℓH ℓE ℓF ℓA ℓB}
  {G : Group ℓG} {H : Group ℓH}
  {x : ExtensionData G ℓE ℓA} {y : ExtensionData H ℓF ℓB}
  {j : GroupHom G H} (m : ExtensionMap x y j)
  (faithful : (a b : coeff y .fst) → vert y .fst a ≡ vert y .fst b → a ≡ b)
  (coefficient-injective : (a b : coeff x .fst)
    → map-coeff m .fst a ≡ map-coeff m .fst b → a ≡ b)
  (u : total x .fst) (v : coeff x .fst)
  → proj x .fst u ≡ GroupStr.1g (G .snd)
  → map-total m .fst u ≡ vert y .fst (map-coeff m .fst v)
  → u ≡ vert x .fst v
reflects {x = x} {y = y} m faithful coefficient-injective u v zero h =
  sym t ∙ cong (vert x .fst)
    (coefficient-injective w v
      (faithful (map-coeff m .fst w) (map-coeff m .fst v)
        (sym (map-vert m w) ∙ cong (map-total m .fst) t ∙ h)))
  where
  w = fiber-at-unit x u zero .fst
  t = fiber-at-unit x u zero .snd

module Restrict {ℓG ℓH ℓZ : Level} {G : Group ℓG} {H : Group ℓH}
  (j : GroupHom G H) {Z : Type ℓZ} (level-Z : isOfHLevel 4 Z)
  (connected : isConnected 3 Z) (f : EM.EM₁ H → Z) where
  private
    module X = Class.Extension G Z level-Z (f ∘ EMP.inducedFun-EM₁ j)
      using (surjects)
    module Y = Class.Extension H Z level-Z f using (vertical-injective)
    module M = Pre j level-Z f using (restriction)
    module Lifted = Lift.Lifting M.restriction (X.surjects connected)
      (λ v → PT.∣ v , refl ∣₁) using (compatible)
  signed-restrictions : (a c : G .fst)
    (s : L.Lifts (FromClass.bundle H Z level-Z f) (j .fst a) (j .fst c))
    → PT.∥ Σ[ t ∈ L.Lifts (FromClass.bundle G Z level-Z (f ∘ EMP.inducedFun-EM₁ j)) a c ]
      ((w : W.Word) (d : Double (f EM.embase))
        → W.value G a c w ≡ GroupStr.1g (G .snd)
        → L.has s w d → L.has t w d) ∥₁
  signed-restrictions a c s = L.Pull.lift-words M.restriction Lifted.compatible
    (reflects M.restriction Y.vertical-injective (λ a b h → h)) a c s

module Pull {ℓG ℓH ℓI ℓY : Level} {G : Group ℓG} {H : Group ℓH}
  (j : GroupHom G H) (a c : G .fst) {I : Type ℓI} (words : I → W.Word)
  (relations : (i : I) → W.value G a c (words i) ≡ GroupStr.1g (G .snd))
  (Y : Pointed ℓY) (level-Y : isOfHLevel 4 (typ Y))
  (connected : isConnected 3 (typ Y))
  (f : (EM.EM₁ H , EM.embase) →∙ Y)
  (s : L.Lifts (FromClass.bundle H (typ Y) level-Y (f .fst)) (j .fst a) (j .fst c))
  (d : I → Double (f .fst EM.embase)) (values : (i : I) → L.has s (words i) (d i)) where
  private
    module Residue = J.Witnesses G a c words Y level-Y using (witness)
  pulled-map : (EM.EM₁ G , EM.embase) →∙ Y
  pulled-map = f .fst ∘ EMP.inducedFun-EM₁ j , f .snd
  pulled : Residue.witness ST.∣ pulled-map .fst ∣₂ (λ i → carry (f .snd) (d i))
  pulled = PT.map
    (λ { (t , reads) → pulled-map , refl , t ,
      (λ i → d i , reads (words i) (d i) (relations i) (values i) , refl) })
    (Restrict.signed-restrictions j level-Y connected (f .fst) a c s)
