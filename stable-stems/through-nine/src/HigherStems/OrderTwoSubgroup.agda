{-# OPTIONS --safe --cubical --guardedness #-}
module HigherStems.OrderTwoSubgroup where

-- A nonzero class killed by two gives a marked cyclic subgroup.
-- No claim of exhaustion of the ambient group is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.Data.Empty as Empty
open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import StemThree.CyclicPower as Power

module At (G : Group₀) (x : fst G)
  (two : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (nonzero : x ≡ GroupStr.1g (snd G) → Empty.⊥) where

  private module G = GroupStr (snd G)
  module P = Power.Generated G x 1 two
  open P public using (map; hom)

  abstract
    at-one : fst hom (1 , tt) ≡ x
    at-one = G.·IdR x

    kernel-trivial : isInjective hom
    kernel-trivial = ℤ/2-elim (λ _ → refl)
      (λ p → Empty.rec (nonzero (sym at-one ∙ p)))

    distinct : isMono hom
    distinct = isInjective→isMono hom kernel-trivial

  embedding : Fin 2 ↪ fst G
  embedding = map , injEmbedding G.is-set distinct
