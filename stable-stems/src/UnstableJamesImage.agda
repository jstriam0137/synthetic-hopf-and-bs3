{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableJamesImage where

-- Exact kernel of the connecting map out of π₁₁(S⁸).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Third using (third-stem)
open import StemSeven.FourthStem using (two-cosets)
open import StemSeven.PrimaryAssembly using (james-nonzero)
import StemSeven.JamesBottomLift as J
import StemSeven.JamesDescent as D
import BS3Seventh as BS³
open import UnstableJamesPower using (A; B; project; square)
open import UnstableJamesNonzero using (hit)
open import UnstableInvolution using (unique)

module On (mono : isInjective D.double) (e : GroupEquiv (ℤGroup/ 15) (π'Gr 10 (S₊∙ 4))) where
  private
    two : (x : fst A) → pos 2 ℤ[ B ]· fst project x ≡ 1π' 11
    two = square mono (two-cosets james-nonzero)

  abstract
    forward : (x : π' 11 (S₊∙ 8)) → isInKer (J.Q.B→fib 9) x →
      pos 2 ℤ[ B ]· x ≡ 1π' 11
    forward x h = T.rec (ST.squash₂ _ _) (λ { (v , p) →
      cong (pos 2 ℤ[ B ]·_) (sym p) ∙ two v }) (J.Q.Ker-B→fib⊂Im-A→B 9 x h)

    backward : (x : π' 11 (S₊∙ 8)) → pos 2 ℤ[ B ]· x ≡ 1π' 11 →
      isInKer (J.Q.B→fib 9) x
    backward x h = J.Q.Im-A→B⊂Ker-B→fib 9 x (T.map (λ { (v , p) →
      choose v (unique (third-stem 3) (fst project v) x p (two v) h) })
      (hit e BS³.Calculation.sphere-seven))
      where
      choose : (v : fst A) → (x ≡ 1π' 11) Cubical.Data.Sum.Base.⊎ (x ≡ fst project v) →
        Σ[ u ∈ fst A ] fst project u ≡ x
      choose v (inl p) = 1π' 11 , IsGroupHom.pres1 (snd project) ∙ sym p
      choose v (inr p) = v , sym p
