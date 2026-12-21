{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaConstruction where

-- The obstruction in stem thirteen vanishes for every representative
-- of ε once the ν-action is onto. This gives a nonempty family of
-- classes in stem fourteen, without choosing a particular filling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (raise)
open import LowProducts using (η)
open import EpsilonNu using (ν₂₆)
open import EpsilonBracket using (Representative; module On)
open import EpsilonObstruction using (obstruction; Defined; criterion; compatible)
open import ThirteenImage using (ν-action)
import KappaImage
import KappaOuter

-- Membership is independent of which representative of ε was used
-- in the definition. It still records the full fourfold indeterminacy.
Member : π' 32 (S₊∙ 18) → Type₀
Member x = T.∥ Σ[ w ∈ Representative ] On.Four.Member w x ∥₁

private
  module X = GroupStr (snd KappaOuter.G)
  module Y = GroupStr (snd (Stem.G 14 0))
  up = GroupEquiv→GroupHom (Stem.stabilize 14 2)

abstract
  at : (w : Representative) (x : π' 32 (S₊∙ 18)) → Member x → On.Four.Member w x
  at w x = T.rec T.squash₁ λ { (v , t) → T.rec T.squash₁
    (λ p → subst (λ (u : Representative) → On.Four.Member u x)
      (Σ≡Prop (λ _ → S.squash₂ _ _) {u = v} {v = w} p) t)
    (Iso.fun S.PathIdTrunc₀Iso (snd v ∙ sym (snd w))) }

  closed : {x : π' 32 (S₊∙ 18)} → Member x → (u : π' 32 (S₊∙ 18)) →
    Member (KappaOuter.Twice u X.· x)
  closed m u = T.map (λ { (w , t) → w ,
    KappaOuter.For.closed (raise 17 9 8 (fst w)) ν₂₆ (η 26) t u }) m

-- Read the bracket on the first stable sphere.
Kappa : fst (Stem.G 14 0) → Type₀
Kappa x = Member (fst up x)

abstract
  stable-closed : {x : fst (Stem.G 14 0)} → Kappa x → (u : fst (Stem.G 14 0)) →
    Kappa ((pos 2 ℤ[ Stem.G 14 0 ]· u) Y.· x)
  stable-closed {x} m u = subst Member
    (sym (IsGroupHom.pres· (snd up) (pos 2 ℤ[ Stem.G 14 0 ]· u) x
      ∙ cong (λ y → y X.· fst up x) (homPresℤ· up u (pos 2)))) (closed m (fst up u))

module Construction (onto : isSurjective ν-action) where
  abstract
    defined : Defined
    defined = KappaImage.sufficient onto

    obstruction-zero : obstruction ≡ 1π' 31
    obstruction-zero = transport (sym criterion) defined

    system : (w : Representative) → T.∥ On.Four.System w ∥₁
    system = compatible obstruction-zero

    inhabited : T.∥ Σ[ x ∈ π' 32 (S₊∙ 18) ] Member x ∥₁
    inhabited = T.map (λ { (w , x , t) → x , T.∣ w , t ∣₁ }) defined

    stable : T.∥ Σ[ x ∈ fst (Stem.G 14 0) ] Kappa x ∥₁
    stable = let e = fst (Stem.stabilize 14 2) in
      T.map (λ { (v , p) → invEq e v , subst Member (sym (secEq e v)) p }) inhabited
