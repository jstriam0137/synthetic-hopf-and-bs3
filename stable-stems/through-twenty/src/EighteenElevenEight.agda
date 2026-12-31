{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenEight where

-- The fourth multiple of 63x is σ₁₁ζ₁₈, possibly corrected
-- by the independent η-axis. In particular it survives.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Foundations.HLevels using (isProp×)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import EighteenBinaryBounds using (A)
open import ThreeByThree using (Period)
import EighteenElevenShuffle as S
import EighteenElevenReading as R
import EighteenZetaTest as Z

Long : fst (A 11) → Type
Long x = Period 8 (A 11) x × (¬ Period 4 (A 11) x)

prop : (x : fst (A 11)) → isProp (Long x)
prop x = isProp× (ST.squash₂ _ _) (isProp¬ _)

abstract
  detects : (x : fst (A 11)) → S.A.Member x → Long (fst R.Test.scale x)
  detects x m = T.rec (prop _) (λ { (t , q , r) → T.rec (prop _)
    (λ { (u , v , e) → R.Test.read x (fst S.Q.pre u) (fst S.Q.post v) (fst S.post t) e
        (R.before u) (R.after v) (R.read t r) })
    (S.compare x m t q) }) Z.exists

  exists : T.∥ Σ[ x ∈ fst (A 11) ] Long x ∥₁
  exists = T.map (λ { (x , m) → fst R.Test.scale x , detects x m }) S.exists
