{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeLetter where

-- Restriction to the first six letters preserves precisely the
-- incidence row needed for the final ν detection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_<_; ≤-trans)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import SteenrodChains using (count; shift; all; good; _#_; column; apply; Rows)
open import SteenrodBasisCoverage using (True; entries)
open import AdamsTerms using (H)
open import StableProfiles using (P4; R5)
open import FreeSteenrodLayer using (module Layer)
open import TwentyRelativeDomain
import AdamsContraction as Chain
import ColumnCoverage
open ST using (∣_∣₂)

open import Cubical.Data.List using (_∷_; [])
import ColumnTransport
import TwentyRelativeStage as Stage
open Stage using (module M)

import LayerSubstitution
open import HopfInvariantOne.Geometry.FiniteEMTower using (evaluation)
open import AdamsTerms using (module At)

module Old = Layer P4 41 using (Idx; L; at; reads; strand; expression; fundamental; module C; coordinates; connected)
i₄ : M.Idx → Old.Idx
i₄ i = fst i , <→<ᵗ (≤-trans (<ᵗ→< (snd i)) (5 , refl))

p : Old.L →∙ M.L
p = evaluation {L = M.coordinates} (λ i → Old.at (i₄ i))

private
  rows : Rows
  rows n = n # [] ∷ []

  graded : (n : ℕ) → n < count Q → True (all (good P4 (shift Q n)) (rows n))
  graded = entries 6 (λ i → all (good P4 (shift Q i)) (rows i)) tt

  module J₄ = At Old.L using (module R)
  module Map = LayerSubstitution.Along 41 Q P4 rows p graded using (map; module Rule)

  abstract
    bare : (n : ℕ) → Old.fundamental n ≡ Old.C.term (shift P4 n) (n # [])
    bare n = J₄.R.faithful _ _ _ (sym (Old.C.actual (shift P4 n) (n # []) (+-zero _)))

    rule : (n : ℕ) (a : n < count Q) →
      fst (Map.map (shift Q n)) (M.fundamental n) ≡ Old.expression (shift Q n) (rows n)
    rule n a = cong (fst (Map.map (shift Q n))) (M.reads i)
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (42 + shift Q n)) refl)
      ∙ sym (Old.reads (i₄ i)) ∙ bare n ∙ sym (AbGroupStr.+IdR (snd (H Old.L (42 + shift Q n))) _)
      where i : M.Idx
            i = n , <→<ᵗ a

  module Send = ColumnCoverage.At (M.strand 22) (Old.strand 22) rows
    (Map.map 22) (Map.Rule.realizes rule 22) using (send)

abstract
  same : coHomFun∙ 64 p (M.expression 22 test) ≡ Old.expression 22 (R5 6)
  same = Send.send test tt
    ∙ ColumnTransport.Equality.equal (Old.strand 22) (R5 6) (apply (column rows) test) tt
