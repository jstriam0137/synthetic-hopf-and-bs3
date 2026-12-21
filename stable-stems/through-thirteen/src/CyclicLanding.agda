{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicLanding where

-- A suspension into a cyclic quotient. A James homomorphism
-- which hits all doubles leaves at most one nonzero suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; Ker; isInIm; isInKer; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound)
open import StemThree.BoundTransfers using (image-precompose; group-extension; image-two-candidates)
import CyclicDouble

module At {A B Y : Group₀} (k m : ℕ) (size : 2 · m ≡ suc (suc k))
  (e : GroupEquiv (ℤGroup/ suc (suc k)) Y)
  (f : GroupHom Y B) (onto : isSurjective f) (s : GroupHom A B)
  (small : Bound 4 (Ker s)) (g : fst B) (marked : fst f (fst (fst e) (1 , tt)) ≡ g) where
  private
    module V = GroupStr (snd B)
    module C = Chart (suc k) Y e
  involution = fst f (pos m ℤ[ Y ]· C.generator)
  Live = ¬ ((x : fst A) → isInKer s x)
  record Test : Type₀ where
    field
      h : GroupHom B Y
      hit : (y : fst Y) → isInIm h (pos 2 ℤ[ Y ]· y)
      null : (x : fst A) → isInKer h (fst s x)
    module K = CyclicDouble.At (suc k) m size e f onto h (hit C.generator)

  module With (t : T.∥ Test ∥₁) where
    abstract
      image : (x : fst A) → T.∥ (fst s x ≡ V.1g) ⊎ (fst s x ≡ involution) ∥₁
      image x = T.rec T.squash₁ (λ v → Test.K.kernel v (fst s x) (Test.null v x)) t

      binary : ImageBound 2 (fst s)
      binary = image-two-candidates (fst s) V.1g involution image

      eight : Bound 8 (fst A)
      eight = group-extension {m = 2} {n = 4} s binary small

      live : ¬ Bound 4 (fst A) → Live
      live big z = big (image-precompose fst (λ x → x , z x) (source-bound fst small))

      survives : Live → ¬ (involution ≡ V.1g)
      survives nz p = nz λ x → T.rec (V.is-set _ _) (Sum.rec (λ q → q) (λ q → q ∙ p)) (image x)

      injects : Live → isInjective f
      injects nz x r = T.rec (GroupStr.is-set (snd Y) _ _) (λ v →
        Test.K.injects v (survives nz) x r) t

    chart : Live → GroupEquiv (ℤGroup/ suc (suc k)) B
    chart nz = compGroupEquiv e (BijectionIsoToGroupEquiv (bijIso f (injects nz) onto))

    six : ¬ Bound 4 (fst A) → GroupEquiv (ℤGroup/ suc (suc k)) B
    six big = chart (live big)

    abstract
      at-one : (nz : Live) → fst (fst (chart nz)) (1 , tt) ≡ g
      at-one nz = marked
