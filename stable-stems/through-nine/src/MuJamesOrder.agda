{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuJamesOrder where

-- The complex Hopf map sends 9 times the generator of π₆(S³) to an
-- element of exact order four. A lift of the generator of π₆(S²)
-- suffices, so no comparison of chosen Hopf-fibration charts is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat.Properties using (·-comm; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Relation.Nullary using (¬_)
open import HopfLiftDesuspension using (lift-over-sphere)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)

private
  A = π'Gr 5 (S₊∙ 3)
  B = π'Gr 5 (S₊∙ 2)
  f = π'∘∙Hom 5 HopfMap

module On (e : GroupEquiv (ℤGroup/ 12) A) (d : GroupEquiv (ℤGroup/ 12) B) where
  private
    module X = Chart 11 A e
    module Y = Chart 11 B d

    abstract
      transfer : pos 18 ℤ[ B ]· fst f X.generator ≡ 1π' 6 →
        (x : fst B) → pos 18 ℤ[ B ]· x ≡ 1π' 6
      transfer p = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        let u , q = lift-over-sphere 3 g
            n = fst (invEq (fst e) ∣ u ∣₂)
            y = fst f X.generator
        in cong (pos 18 ℤ[ B ]·_) (sym (cong ∣_∣₂ q)
          ∙ cong (fst f) (sym (X.generates ∣ u ∣₂)) ∙ homPresℤ· f X.generator (pos n))
          ∙ sym (multiply B y 18 n) ∙ cong (λ i → pos i ℤ[ B ]· y) (·-comm 18 n)
          ∙ multiply B y n 18 ∙ cong (pos n ℤ[ B ]·_) p ∙ rUnitℤ· B (pos n)

  image = fst f (pos 9 ℤ[ A ]· X.generator)

  abstract
    survives : ¬ (pos 2 ℤ[ B ]· image ≡ 1π' 6)
    survives p = snotz (Y.detect 18 (transfer hit Y.generator))
      where
      hit : pos 18 ℤ[ B ]· fst f X.generator ≡ 1π' 6
      hit = multiply B (fst f X.generator) 2 9
        ∙ cong (pos 2 ℤ[ B ]·_) (sym (homPresℤ· f X.generator (pos 9))) ∙ p
