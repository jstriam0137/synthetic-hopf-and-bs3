{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableLeftPowers where

-- Postcomposition by the ordinary pinch degrees, on the whole
-- stable range, without choosing a desuspension of the input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StablePrecomposition using (module StableRight)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open ST using (∣_∣₂)
open IsGroupHom

module At (s k : ℕ) where
  private
    S = S₊∙ (Stem.dimension s k)
    n = suc (k + s)
    Y = π'Gr n S
    G = Stem.G s k
    module A = GroupStr (snd G)
    i = ∣ idfun∙ S ∣₂
    d = ∙Π (idfun∙ S) (idfun∙ S)
    pre : (u : Stem.Representative s k) → GroupHom Y G
    pre u = StableRight.precompose s k u S

  abstract
    twice : (x : fst G) → fst (π'∘∙Hom (Stem.index s k) d) x ≡ x A.· x
    twice = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      pres· (snd (pre u)) i i ∙ cong₂ A._·_ (cong ∣_∣₂ (∘∙-idʳ u)) (cong ∣_∣₂ (∘∙-idʳ u))

    scale : (r : ℕ) (u : Stem.Representative s k) → ∣ degree n r ∘∙ u ∣₂ ≡ pos r ℤ[ G ]· ∣ u ∣₂
    scale r u = cong (fst (pre u)) (sym (pinchMultiple-class n r (idfun∙ S)))
      ∙ homPresℤ· (pre u) i (pos r) ∙ cong (pos r ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idʳ u))
