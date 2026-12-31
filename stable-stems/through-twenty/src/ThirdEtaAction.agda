{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdEtaAction where

-- After passage along the Hopf fibration, suspension out of S²
-- is postcomposition with η₃. Iterating gives η² on E².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import UnstableClient using (four-three)
open import ThirdFirstSuspensions public using (post)
open import SuspendedEtaChain using (η₃; η₄)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspensionComposition using (S; iterate; module Post)
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)

module At (n : ℕ) where
  G = π'Gr n (S₊∙ 3)
  H = π'Gr (suc n) (S₊∙ 3)
  private module B = GroupStr (snd H)
  E² = iterate n 2 2
  q = π'∘∙Hom (suc (suc n)) (η₃ ∘∙ η₄)

  abstract
    two : (x : fst G) → Period 2 H (fst (post n) x)
    two = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (pos 2 ℤ[ H ]·_) (Post.natural n 2 1 HopfMap 1 ∣ u ∣₂)
        ∙ send {n = 2} (Pre.With.At.by u (S₊∙ 3)) ∣ η₃ ∣₂ (Chart.period 1 _ four-three _)

    triple : (x : fst G) → fst (post n) (pos 3 ℤ[ G ]· x) ≡ fst (post n) x
    triple x = homPresℤ· (post n) x (pos 3)
      ∙ cong (fst (post n) x B.·_) (two x) ∙ B.·IdR _

    square : (v : fst G) → fst (post (suc n)) (fst (post n) v) ≡ fst q (fst E² v)
    square = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
      (suspend-composite-at 2 (suc n) HopfMap (suspMap n (HopfMap ∘∙ g))
        ∙ cong (η₃ ∘∙_) (cong (suspMap (suc n)) (suspend-composite-at 2 n HopfMap g)
          ∙ suspend-composite-at 3 (suc n) η₃ (suspMap n g))
        ∙ sym (∘∙-assoc η₃ η₄ (suspMap (suc n) (suspMap n g))))
