{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySeventhHopf where

-- The ηκ axis in π₂₈(S¹³) belongs to the image of H₇. Lift κ as far
-- as S¹², then use H₇(σ′) = η₁₃ and naturality under precomposition.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import SuspensionComposition using (iterate; module Post)
open import LowProducts using (η)
open import SevenLiftClass using (σ′)
open import SevenRestriction using (encode; u)
open import TwentySeventhTransfer using (Large; short; Z; module L)
open import TwentySeventhColumn using (module Cup)
import SevenLift
import SevenColumns
import SixthFibre
import FourteenthLifts
import FourteenBinary as Mark
import FifteenEta as Eta
import FifteenComplete as Fifteen
import FifteenThroughThirteen as Stable
open ST using (∣_∣₂)

chart : GroupEquiv Large Z
chart = compGroupEquiv Fifteen.Charts.stable (invGroupEquiv Stable.stable)

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  private
    H = L.H h 26
    a = fst Stable.stable
    read : π' 26 (S₊∙ 12) → fst Z
    read x = fst (π'∘∙Hom 27 (η 10)) (fst (iterate 25 11 2) x)

    abstract
      hit : (x : π' 26 (S₊∙ 12)) → isInIm H (read x)
      hit = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
        let g = suspMap 25 f in T.∣ ST.map (_∘∙ suspMap 26 g) σ′ ,
          L.Right.natural 26 12 g h σ′
          ∙ cong (ST.map (_∘∙ suspMap 26 g)) (SevenLift.On.lower-value h (fst p)
            (SevenColumns.On.embedding h (SixthFibre.On.pulls h p))) ∣₁

      identify : (x : π' 26 (S₊∙ 12)) → fst (iterate 25 11 4) x ≡ Mark.κ →
        read x ≡ fst (fst chart) short
      identify x t = sym (retEq a (read x)) ∙ cong (invEq a)
        (Post.natural 27 13 12 (η 10) 4 (fst (iterate 25 11 2) x)
          ∙ cong (fst Eta.product) t ∙ Mark.eta ∙ sym Fifteen.stable-short)

  abstract
    short-lifts : isInIm H (fst (fst chart) short)
    short-lifts = T.rec T.squash₁ (λ { (x , t) → subst (isInIm H) (identify x t) (hit x) })
      (FourteenthLifts.through Mark.κ)
