{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteCofiberCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙; coHomHom∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import HopfInvariantOne.Geometry.ColoredJoinLayerSummands as Splitters
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Shift
import HopfInvariantOne.Geometry.ColoredJoinLayerCohomology as Layer
import HopfInvariantOne.Geometry.FiniteWedgeCohomology as Finite

module At (T : Type₀) (ft : isFinSet T) {A D : T → Type₀} (e : (t : T) → A t → D t)
  (X : Pointed₀) (n : cofib∙ (Splitters.Split.input T e) ≃∙ X) (G : AbGroup ℓ-zero) (d : ℕ)
  (H : T → AbGroup ℓ-zero) (row : (t : T) → AbGroupEquiv (coHomRedGr d G (cofib∙ (e t))) (H t)) where
  module S = Splitters.Split T e
  module F = Finite.At T ft (λ t → cofib∙ (e t)) G d
  inclusion : (t : T) → cofib∙ (e t) →∙ X
  inclusion t = ≃∙map n ∘∙ S.local t

  forward : coHomRedGr d G X .fst → ΠAbGroup H .fst
  forward x t = row t .fst .fst (coHomFun∙ d (inclusion t) x)

  private
    through = compGroupEquiv (Shift.pull G d n) (compGroupEquiv (Shift.pull G d (invEquiv∙ S.split))
      (compGroupEquiv F.coordinates (Layer.pointwise row)))
    recover : (t : T) → ≃∙map (invEquiv∙ S.split) ∘∙ F.W.enter t ≡ S.local t
    recover t = cong (≃∙map (invEquiv∙ S.split) ∘∙_) (sym (S.on-cell t))
      ∙ sym (∘∙-assoc _ _ (S.local t)) ∙ cong (_∘∙ S.local t) (≃∙→ret/sec∙ S.split .fst)
      ∙ ∘∙-idʳ (S.local t)
    agrees : (x : coHomRedGr d G X .fst) → through .fst .fst x ≡ forward x
    agrees x = funExt λ t → cong (row t .fst .fst)
      (Functor.compose G d (F.W.enter t) (≃∙map (invEquiv∙ S.split)) (coHomFun∙ d (≃∙map n) x)
      ∙ cong (λ h → coHomFun∙ d h (coHomFun∙ d (≃∙map n) x)) (recover t)
      ∙ Functor.compose G d (S.local t) (≃∙map n) x)
  coordinates : AbGroupEquiv (coHomRedGr d G X) (ΠAbGroup H)
  coordinates .fst = forward , subst isEquiv (funExt agrees) (through .fst .snd)
  coordinates .snd = makeIsGroupHom λ x y → funExt λ t →
    cong (row t .fst .fst) (IsGroupHom.pres· (coHomHom∙ d (inclusion t) .snd) x y)
      ∙ IsGroupHom.pres· (row t .snd) _ _
