{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinSphereShift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Bool using (Bool*∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv; makeIsGroupHom)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (Susp∙; S¹≃SuspBool)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀CommIso; ⋀≃)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀lIdEquiv∙)
open import Cubical.Homotopy.Connected using (isEquiv→isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomRedGr)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SmashCofiberRightConnecting using (module SuspensionSmashRight)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (plus)
import HopfInvariantOne.Geometry.ConnectedCohomology as H

pull : {X Y : Pointed₀} (G : AbGroup ℓ-zero) (d : ℕ) (e : X ≃∙ Y)
  → AbGroupEquiv (coHomRedGr d G Y) (coHomRedGr d G X)
pull G d e = H.Pullback.cohomology-equivalence G d (≃∙map e)
  (isEquiv→isConnected (e .fst .fst) (e .fst .snd) (2 + d))

module Added (A : Type₀) (Z : Pointed₀) where
  maps : Iso (plus A →∙ Z) (A → typ Z)
  Iso.fun maps f a = f .fst (real a)
  Iso.inv maps h .fst (real a) = h a
  Iso.inv maps h .fst (extra tt) = pt Z
  Iso.inv maps h .snd = refl
  Iso.sec maps h = refl
  Iso.ret maps f i .fst (real a) = f .fst (real a)
  Iso.ret maps f i .fst (extra tt) = f .snd (~ i)
  Iso.ret maps f i .snd j = f .snd (~ i ∨ j)

ordinary : (A : Type₀) (G : AbGroup ℓ-zero) (d : ℕ)
  → AbGroupEquiv (coHomRedGr d G (plus A)) (coHomGr d G A)
ordinary A G d .fst = isoToEquiv (ST.setTruncIso (Added.maps A (EM∙ G d)))
ordinary A G d .snd = makeIsGroupHom (ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _)) (λ x y → refl))

private
  lift-sphere-zero : S₊∙ 0 ≃∙ Bool*∙ {ℓ-zero}
  lift-sphere-zero = LiftEquiv , refl

  next-sphere : (s : ℕ) → S₊∙ (suc s) ≃∙ Susp∙ (S₊ s)
  next-sphere zero = S¹≃SuspBool , refl
  next-sphere (suc s) = idEquiv∙ _

  zero-layer : (A : Pointed₀) → (A ⋀∙ S₊∙ 0) ≃∙ A
  zero-layer A = compEquiv∙ (isoToEquiv ⋀CommIso , refl)
    (compEquiv∙ (⋀≃ lift-sphere-zero (idEquiv∙ A) , refl) ⋀lIdEquiv∙)

  next-layer : (A : Pointed₀) (s : ℕ) → Susp∙ (typ (A ⋀∙ S₊∙ s)) ≃∙ (A ⋀∙ S₊∙ (suc s))
  next-layer A s = compEquiv∙ (SuspensionSmashRight.equivalence A (S₊∙ s))
    (⋀≃ (idEquiv∙ A) (invEquiv∙ (next-sphere s)) , refl)

reduce : (A : Pointed₀) (G : AbGroup ℓ-zero) (s t : ℕ)
  → AbGroupEquiv (coHomRedGr (s + t) G (A ⋀∙ S₊∙ s)) (coHomRedGr t G A)
reduce A G zero t = pull G t (invEquiv∙ (zero-layer A))
reduce A G (suc s) t = compGroupEquiv (pull G (suc (s + t)) (next-layer A s))
  (compGroupEquiv (GroupIso→GroupEquiv (coHomRedℤ.suspMapIso {G = G} (pos (s + t)) {A = A ⋀∙ S₊∙ s})) (reduce A G s t))

coefficient : (A : Type₀) (G : AbGroup ℓ-zero) (s t : ℕ) →
  AbGroupEquiv (coHomRedGr (s + t) G (plus A ⋀∙ S₊∙ s)) (coHomGr t G A)
coefficient A G s t = compGroupEquiv (reduce (plus A) G s t) (ordinary A G t)
