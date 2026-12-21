{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenRightNu where

-- The right action of ν on stem ten is killed by three.
-- Work on S¹², where the triple of the generator is μη.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open IsGroupHom
open S using (∣_∣₂)

open import LowProducts using (module StableRight; η; ν)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspensionComposition using (iterate; module Post)
open import ThirteenFive using (A; stabilize)
open import ThirteenJames using (Stable)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (times)
import Cubical.Homotopy.Group.SuspensionMap
import TenthComplete as Ten
import MuClassification as M
import MuProduct as Mu
import NineClassification as Nine
import MarkedNullHopf as Mark

pre = StableRight.precompose 3 10 (ν 10) (S₊∙ 5)
high = StableRight.precompose 3 17 (ν 17) (S₊∙ 12)
G = π'Gr 24 (S₊∙ 12)

private
  module C = Chart 5 Mu.Ten Ten.chart
  module X = GroupStr (snd Mu.Ten)
  module Y = GroupStr (snd G)
  abstract
    right : (x : fst Mu.Nine) → isInKer high (fst Mu.right x)
    right = S.elim (λ _ → S.isSetPathImplicit) λ g →
      let f = Cubical.Homotopy.Group.SuspensionMap.suspMap 19 g
          h = π'∘∙Hom 24 f in
      cong ∣_∣₂ (∘∙-assoc f (η 18) (ν 17))
      ∙ cong (fst h) (isContr→isProp (fourth-stem 15) ∣ η 18 ∘∙ ν 17 ∣₂ (1π' 25))
      ∙ pres1 (snd h)

    generator : Period 3 G (fst high C.generator)
    generator = sym (homPresℤ· high C.generator (pos 3))
      ∙ cong (fst high) (sym (homPresℤ· (Cubical.Algebra.Group.MorphismProperties.GroupEquiv→GroupHom Ten.chart)
        (1 , tt) (pos 3)) ∙ Ten.at-three)
      ∙ T.rec (Y.is-set _ _) (λ c → cong (fst high) (Mark.Eta.computes c) ∙ right (Nine.μ c)) M.exists

    compare : (x : π' 15 (S₊∙ 5)) →
      fst (iterate 17 4 7) (fst pre x) ≡ fst high (fst (iterate 14 4 7) x)
    compare = S.elim (λ _ → S.isSetPathImplicit) λ f → Post.natural 17 14 4 f 7 ∣ ν 10 ∣₂

abstract
  triple : (x : fst Mu.Ten) → Period 3 G (fst high x)
  triple x = let n = fst (invEq (fst Ten.chart) x) in
    cong (pos 3 ℤ[ G ]·_) (cong (fst high) (sym (C.generates x)) ∙ homPresℤ· high C.generator (pos n))
      ∙ times G n 3 (fst high C.generator) generator

  killed : (x : π' 15 (S₊∙ 5)) → Period 3 Stable (fst stabilize (fst pre x))
  killed x = send {n = 3} (iterate 24 11 3) _ (cong (pos 3 ℤ[ G ]·_) (compare x) ∙ triple (fst (iterate 14 4 7) x))
