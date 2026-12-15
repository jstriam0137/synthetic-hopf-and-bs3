{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenLift where

-- The class σ′η₁₄η₁₅ does not depend on a choice of James map.
-- Exactness one stem lower gives Hσ′ = η₁₃. Naturality supplies
-- the two remaining factors and hence the nonzero class η³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as T
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (1π')
import SevenRestriction as R
import SevenFibre as F
import SevenLiftCompose as Right
open import SevenLiftClass public using (a; σ′; η³; two)
open import SevenLiftClass using (η; nonzero; identify; missed)
open import SevenFibreHopf using (James; H)

module On (h : James) (p : h ∘∙ toSuspPointed (S₊∙ 6) ≡ const∙ (S₊∙ 6) (Ω (S₊∙ 13)))
  (comparison : (A : AbGroup ℓ-zero) → isEmbedding (R.Extend.compare A 17 (fst h))) where
  abstract
    lower-value : fst (H h 12) σ′ ≡ T.∣ η 10 ∣₂
    lower-value = identify (fst (H h 12) σ′) λ e →
      PT.rec isProp⊥ (λ { (x , q) → missed x q }) (F.On.exact-lower h p comparison σ′ e)

    value : fst (H h 14) a ≡ η³
    value = Right.With.natural 13 (η 11) h (T.map (_∘∙ η 11) σ′)
      ∙ cong (T.map (_∘∙ η 12)) (Right.With.natural 12 (η 10) h σ′
        ∙ cong (T.map (_∘∙ η 11)) lower-value)
      ∙ cong T.∣_∣₂ (∘∙-assoc (η 10) (η 11) (η 12))

    detect : fst (H h 14) a ≡ 1π' 16 → ⊥
    detect q = nonzero (sym value ∙ q)
