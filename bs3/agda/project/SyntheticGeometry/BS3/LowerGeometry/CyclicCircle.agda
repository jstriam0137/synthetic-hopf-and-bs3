{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.CyclicCircle where

-- A connected actual circle map supplies a cyclic presentation of the
-- target fundamental group at every point.  Its homomorphism is the
-- literal action on loops composed with the integral winding coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (isSetℤ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.S1 as C
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import SyntheticGeometry.BS3.TorsorFundamentalGroup using (group-action-on-paths)

Cyclic : {ℓ : Level} (X : Type ℓ) → X → Type ℓ
Cyclic X x = PT.∥ Σ[ h ∈ GroupHom ℤGroup (πGr 0 (X , x)) ]
  ((g : πGr 0 (X , x) .fst) → PT.∥ fiber (h .fst) g ∥₁) ∥₁

circle-pi : GroupIso (πGr 0 (C.S¹ , C.base)) ℤGroup
circle-pi .fst = compIso (ST.setTruncIdempotentIso (C.isGroupoidS¹ _ _)) C.ΩS¹Isoℤ
circle-pi .snd = makeIsGroupHom
  (ST.elim2 (λ _ _ → isProp→isSet (isSetℤ _ _)) C.winding-hom)

module FromCircle {ℓ : Level} {X : Type ℓ} (f : C.S¹ → X)
  (connected : isConnectedFun 2 f) where
  loops : GroupHom (πGr 0 (C.S¹ , C.base)) (πGr 0 (X , f C.base))
  loops = group-action-on-paths f C.base
  loops-onto : (g : πGr 0 (X , f C.base) .fst) → PT.∥ fiber (loops .fst) g ∥₁
  loops-onto = ST.elim (λ _ → isProp→isSet PT.squash₁)
    (λ p → PT.map (λ { (q , h) → ST.∣ q ∣₂ , cong ST.∣_∣₂ h })
      (isConnectedSuc→isSurjection (isConnectedCong 1 f connected) p))

  hom : GroupHom ℤGroup (πGr 0 (X , f C.base))
  hom = compGroupHom (GroupIso→GroupHom (invGroupIso circle-pi)) loops

  onto : (g : πGr 0 (X , f C.base) .fst) → PT.∥ fiber (hom .fst) g ∥₁
  onto g = PT.map (λ { (p , q) → Iso.fun (circle-pi .fst) p ,
    cong (loops .fst) (Iso.ret (circle-pi .fst) p) ∙ q }) (loops-onto g)

  at-image : Cyclic X (f C.base)
  at-image = PT.∣ hom , onto ∣₁

  at : (x : X) → Cyclic X x
  at x = PT.rec PT.squash₁
    (λ { (z , p) → PT.rec PT.squash₁
      (λ q → subst (Cyclic X) (cong f q ∙ p) at-image)
      (C.isConnectedS¹ z) })
    (isConnectedSuc→isSurjection connected x)
