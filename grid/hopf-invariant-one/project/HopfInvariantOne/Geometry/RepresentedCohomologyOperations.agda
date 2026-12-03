{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RepresentedCohomologyOperations where

-- Natural operations between ordinary mod-two cohomology functors are
-- represented by their value on the fundamental class. The action and
-- both inverse identities are on actual set-truncated cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ2)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Sq
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as Test

module At (n t : ℕ) where
  module U = Sq.Universal n using (Space; fundamental)
  H : ℕ → Type₀ → Type₀
  H d X = coHom d ℤ/2 X
  Actions = (X : Type₀) → H n X → H t X
  Natural : Actions → Type₁
  Natural f = (X Y : Type₀) (g : X → Y) (u : H n Y) →
    f X (coHomFun n g u) ≡ coHomFun t g (f Y u)
  Operation = Σ Actions Natural
  natural-prop : (f : Actions) → isProp (Natural f)
  natural-prop f = isPropΠ λ X → isPropΠ λ Y → isPropΠ λ g → isPropΠ λ u → ST.squash₂ _ _
  evaluate : Operation → H t U.Space
  evaluate op = op .fst U.Space U.fundamental
  realize : H t U.Space → Operation
  realize v .fst X u = Test.At.Test.pull X n u t .fst v
  realize v .snd X Y g = ST.elim {B = λ u → realize v .fst X (coHomFun n g u) ≡ coHomFun t g (realize v .fst Y u)}
    (λ _ → ST.isSetPathImplicit) λ h → ST.elim
      {B = λ z → coHomFun t (λ x → h (g x)) z ≡ coHomFun t g (coHomFun t h z)}
      (λ _ → ST.isSetPathImplicit) (λ _ → refl) v
  private
    recovery : (v : H t U.Space) → evaluate (realize v) ≡ v
    recovery = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
    agrees : (op : Operation) → realize (evaluate op) ≡ op
    agrees op = Σ≡Prop natural-prop (funExt λ X → funExt
      (ST.elim {B = λ u → realize (evaluate op) .fst X u ≡ op .fst X u} (λ _ → ST.isSetPathImplicit)
        (λ f → sym (op .snd X U.Space f U.fundamental))))
  classifying : H t U.Space ≃ Operation
  classifying = isoToEquiv iso
    where
    iso : Iso _ _
    Iso.fun iso = realize
    Iso.inv iso = evaluate
    Iso.sec iso = agrees
    Iso.ret iso = recovery
