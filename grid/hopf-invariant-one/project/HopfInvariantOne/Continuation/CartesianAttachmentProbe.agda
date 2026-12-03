{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CartesianAttachmentProbe where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; isEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
import HopfInvariantOne.Geometry.PointedPushout as Push
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
import HopfInvariantOne.Continuation.CartesianNativeCohomology as Native
import HopfInvariantOne.Continuation.AcyclicCellChart as Transport

private
  up : {A B C : Type₀} (f : B → C) (g : A → B) →
    suspFun∙ f ∘∙ suspFun∙ g ≡ suspFun∙ (λ a → f (g a))
  up f g = sym (ΣPathP (suspFunComp f g , rUnit refl))

module At {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) where
  module N = Native.At f g
  module K = N.N
  module X = K.X
  L = Push.PointedPushout (idfun∙ A ⋀→∙ g) (f ⋀→∙ idfun∙ C)
  module On (U : Pointed₀) (h : U →∙ B ⋀∙ D) (e : typ L ≃ typ U)
    (square : (x : typ L) → K.S.attachment .fst x ≡ h .fst (e .fst x)) where
    private module M = Change.Construction (K.S.attachment .fst) (h .fst) e (idEquiv _) square
    T = cofib∙ (h .fst)
    latch : X.Latch → typ U
    latch x = e .fst (K.latching x)
    probe : X.total →∙ T
    probe = ≃∙map M.cofiberEquiv ∘∙ K.comparison
    module With (G : AbGroup ℓ-zero) (d : ℕ) where
      private
        module P = Exact.Functor G d
        both = compGroupEquiv (Transport.pull G d M.cofiberEquiv) (N.With.equivalence G d)
      abstract
        reads-equiv : isEquiv (coHomFun∙ {G = G} d probe)
        reads-equiv = subst isEquiv (funExt (P.compose K.comparison (≃∙map M.cofiberEquiv))) (both .fst .snd)

    abstract
      connecting : Cof.connecting∙ (h .fst) ∘∙ probe ≡ suspFun∙ latch ∘∙ Cof.connecting∙ X.attach
      connecting = sym (∘∙-assoc (Cof.connecting∙ (h .fst)) (≃∙map M.cofiberEquiv) K.comparison)
        ∙ cong (_∘∙ K.comparison) (Cof.connecting-natural∙ (K.S.attachment .fst) (h .fst) (e .fst) (λ z → z) square)
        ∙ ∘∙-assoc (suspFun∙ (e .fst)) (Cof.connecting∙ (K.S.attachment .fst)) K.comparison ∙ cong (suspFun∙ (e .fst) ∘∙_) K.connecting-square
        ∙ sym (∘∙-assoc (suspFun∙ (e .fst)) (suspFun∙ K.latching) (Cof.connecting∙ X.attach)) ∙ cong (_∘∙ Cof.connecting∙ X.attach) (up (e .fst) K.latching)

    module Arm {Y W : Pointed₀} (v : W →∙ Y) (r : X.Latch → typ W) (p : T →∙ Susp∙ (typ Y))
      (obs : typ U → typ Y) (rep : p ≡ suspFun∙ obs ∘∙ Cof.connecting∙ (h .fst))
      (arm : (z : X.Latch) → obs (latch z) ≡ v .fst (r z)) where
      boundary = suspFun∙ r ∘∙ Cof.connecting∙ X.attach
      abstract
        restricts : p ∘∙ probe ≡ suspFun∙ (v .fst) ∘∙ boundary
        restricts = cong (_∘∙ probe) rep ∙ ∘∙-assoc (suspFun∙ obs) (Cof.connecting∙ (h .fst)) probe
          ∙ cong (suspFun∙ obs ∘∙_) connecting ∙ sym (∘∙-assoc (suspFun∙ obs) (suspFun∙ latch) (Cof.connecting∙ X.attach))
          ∙ cong (_∘∙ Cof.connecting∙ X.attach) (up obs latch ∙ cong suspFun∙ (funExt arm) ∙ sym (up (v .fst) r))
          ∙ ∘∙-assoc (suspFun∙ (v .fst)) (suspFun∙ r) (Cof.connecting∙ X.attach)
