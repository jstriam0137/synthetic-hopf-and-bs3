{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.IsolatedNextPage where

-- Two local homology facts, followed by their application with the
-- literal precision shifts of the iterated stable exact couple.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.AbstractHomology as AH
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
import HopfInvariantOne.Serre.IteratedStableExactCouple as I

module Local {ℓ : Level} (C : H.ShortComplex ℓ) where
  module S = H.ShortComplex C
  module Q = H.Construction C
  private module In = AbGroupStr (S.Incoming .snd)
  private module Mid = AbGroupStr (S.Middle .snd)

  abstract
    class-injective : isContr (S.Incoming .fst) → isInjective Q.classHom
    class-injective incoming z zero = PT.rec (Q.Zg.is-set _ _)
      (λ { (a , equation) → sym equation
        ∙ cong (Q.boundaryHom .fst) (isContr→isProp incoming a In.0g)
        ∙ IsGroupHom.pres1 (Q.boundaryHom .snd) }) (Q.class-zero→image z zero)

    isolated : isContr (S.Incoming .fst) → isContr (S.Outgoing .fst)
      → AbGroupEquiv S.Middle Q.Homology
    isolated incoming outgoing = compGroupEquiv (isoToEquiv cycles , makeIsGroupHom (λ a b → Q.cycle≡ refl))
      (BijectionIsoToGroupEquiv (bijIso Q.classHom (class-injective incoming) Q.class-surjective))
      where
      cycles : Iso (S.Middle .fst) (Q.Cycles .fst)
      cycles .Iso.fun x = x , isContr→isProp outgoing _ _
      cycles .Iso.inv = fst
      cycles .Iso.sec x = Q.cycle≡ refl
      cycles .Iso.ret x = refl

    outgoing-injective : isContr (S.Incoming .fst) → isContr (Q.Homology .fst) → isInjective S.outgoing
    outgoing-injective incoming homology x dx =
      cong fst (class-injective incoming (x , dx) (isContr→isProp homology _ _))

module Page {ℓ : Level} (C : Couple 0 ℓ) (r N k t : ℕ) where
  module P = I.Construction C
  module At = Local (P.complex r N k (suc t))
  module Z = H.Construction (P.complex r N k (suc t))
  next : AbGroup ℓ
  next = P.Page.Layer (suc r) N (suc (r + k)) t

  class-equivalence : AbGroupEquiv Z.Homology next
  class-equivalence = compGroupEquiv (AH.actual-homology (P.complex r N k (suc t)))
    (P.next-homology-equivalence r N k t)

  abstract
    isolated : isContr (P.Page.Layer r N k (suc t) .fst)
      → isContr (P.Page.Layer r (suc (suc N)) (advance r (advance r k)) (suc t) .fst)
      → AbGroupEquiv next (P.Page.Layer r (suc N) (advance r k) (suc t))
    isolated incoming outgoing = invGroupEquiv (compGroupEquiv (At.isolated incoming outgoing) class-equivalence)

    outgoing-injective : isContr (P.Page.Layer r N k (suc t) .fst)
      → isContr (next .fst) → isInjective (P.differential r (suc N) (advance r k) (suc t))
    outgoing-injective incoming zero = At.outgoing-injective incoming
      (isOfHLevelRespectEquiv 0 (invEquiv (class-equivalence .fst)) zero)
