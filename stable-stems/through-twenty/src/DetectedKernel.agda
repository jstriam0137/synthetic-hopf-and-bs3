{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DetectedKernel where

-- Read a kernel of size at most two one stage further up a tower.
-- A single detected lift proves that the kernel is nontrivial and
-- excludes every lift on which the same observation is zero.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInjective)
open import DyadicPowers using (module Op)
open import SmallKernel using (module Pair; module For)
open import DivisibleKernel using (module Compare)
open IsGroupHom

module At {A B C D : Group₀} (p : GroupHom B A) (q : GroupHom C B) (r : GroupHom C D) where
  module X = Op B
  module Y = Op D
  Witness = T.∥ Σ[ v ∈ fst C ] isInKer p (fst q v) × (¬ isInKer r v) ∥₁
  Invisible = (v : fst C) → isInKer q v → isInKer r v

  abstract
    fails : Invisible → Witness → ¬ isInjective p
    fails i w h = T.rec Empty.isProp⊥ (λ { (v , t , nz) → nz (i v (h _ t)) }) w

    cancel : For.Small p → Invisible → Witness →
      (x : fst C) → isInKer p (fst q x) → isInKer r x → isInKer q x
    cancel s i w x h e = T.rec (X.is-set _ _) (λ { (v , t , nz) →
      T.rec (X.is-set _ _) (decide v nz) (s _ _ h t) }) w
      where
      decide : (v : fst C) → ¬ isInKer r v → Pair.Few B (fst q x) (fst q v) → isInKer q x
      decide v nz (inl z) = z
      decide v nz (inr (inl z)) = Empty.rec (nz (i v z))
      decide v nz (inr (inr z)) = Empty.rec (nz (Compare.equal q r i v x (sym z) ∙ e))
