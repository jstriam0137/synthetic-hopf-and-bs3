{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ClassExtension where

-- The central group extension produced by an arbitrary degree-two map
-- from the native classifying space.  Multiplicative lift sections are
-- turned back into actual nullhomotopies by the HIT eliminator.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as EMProperties
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (EH)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.AbGroup.Base using (AbGroup; Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SyntheticGeometry.Cellular.LowerOrbit.RealizeLoopTransfer using (loop-group)
import SyntheticGeometry.BS3.LowerGeometry.SecondClassKernel as Kernel

module Extension {ℓG ℓZ : Level} (G : Group ℓG) (Z : Type ℓZ)
  (level-Z : isOfHLevel 4 Z) (f : EM.EM₁ G → Z) where
  private
    module G = GroupStr (G .snd)
  b : EM.EM₁ G
  b = EM.embase
  module K = Kernel.Pullback f b using
    (P; E; point; Double; vertical; vertical-kernel; vertical-formula;
     vertical-product; kernel-element; central; lifts)
  total-groupoid : isGroupoid K.E
  total-groupoid = isGroupoidΣ EM.emsquash (λ _ → isOfHLevelPath' 3 level-Z _ _)
  Total : Group (ℓ-max ℓG ℓZ)
  Total = loop-group (K.E , K.point) total-groupoid
  Coefficient : Group ℓZ
  Coefficient = loop-group ((f b ≡ f b) , refl) (isOfHLevelPath' 3 level-Z _ _)
  CoefficientAb : AbGroup ℓZ
  CoefficientAb = Group→AbGroup Coefficient (EH {A = Z , f b} 0)
  vertical : GroupHom Coefficient Total
  vertical = K.vertical , makeIsGroupHom K.vertical-product
  classifying-loops : GroupIso G (loop-group (EM.EM₁ G , b) EM.emsquash)
  classifying-loops = invIso (EMProperties.ΩEM₁Iso G) , makeIsGroupHom (EM.emloop-comp G)
  private
    read : GroupHom Total (loop-group (EM.EM₁ G , b) EM.emsquash)
    read = cong fst , makeIsGroupHom (cong-∙ fst)
  project : GroupHom Total G
  project = compGroupHom read (GroupIso→GroupHom (invGroupIso classifying-loops))
  projects : (u : Total .fst) → EM.emloop (project .fst u) ≡ cong fst u
  projects u = Iso.sec (classifying-loops .fst) (cong fst u)
  central : (k : Coefficient .fst) (u : Total .fst)
    → GroupStr._·_ (Total .snd) (vertical .fst k) u
      ≡ GroupStr._·_ (Total .snd) u (vertical .fst k)
  central = K.central
  vertical-projects : (k : Coefficient .fst) → project .fst (vertical .fst k) ≡ G.1g
  vertical-projects k = invEq (congEquiv (isoToEquiv (classifying-loops .fst)))
    (projects (vertical .fst k) ∙ sym (EM.emloop-1g G))
  kernel-element : (u : Total .fst) → project .fst u ≡ G.1g
    → Σ[ k ∈ Coefficient .fst ] vertical .fst k ≡ u
  kernel-element u over = K.kernel-element u
    (sym (projects u) ∙ cong EM.emloop over ∙ EM.emloop-1g G)
  vertical-injective : (k l : Coefficient .fst) → vertical .fst k ≡ vertical .fst l → k ≡ l
  vertical-injective k l same = invEq (congEquiv {x = k} {y = l} K.vertical-kernel)
    (Σ≡Prop (λ _ → EM.emsquash _ _ _ _)
      (sym (K.vertical-formula k) ∙ same ∙ K.vertical-formula l))
  surjects : isConnected 3 Z → (g : G .fst) → PT.∥ fiber (project .fst) g ∥₁
  surjects connected g = PT.map (λ { (u , p) → u ,
      invEq (congEquiv (isoToEquiv (classifying-loops .fst))) (projects u ∙ p) })
    (K.lifts connected (EM.emloop g))

  module Split (h : GroupHom G Total) (right : (g : G .fst) → project .fst (h .fst g) ≡ g) where
    lift : EM.EM₁ G → K.E
    lift = EM.rec' G total-groupoid K.point (h .fst) (IsGroupHom.pres· (h .snd))
    private
      readback : (g : G .fst) → cong fst (h .fst g) ≡ EM.emloop g
      readback g = sym (projects (h .fst g)) ∙ cong EM.emloop (right g)
    projects-lift : (x : EM.EM₁ G) → lift x .fst ≡ x
    projects-lift = EM.elimSet G (λ _ → EM.emsquash _ _) refl
      (λ g i j → readback g j i)
    nullhomotopy : (x : EM.EM₁ G) → f b ≡ f x
    nullhomotopy x = lift x .snd ∙ cong f (projects-lift x)
