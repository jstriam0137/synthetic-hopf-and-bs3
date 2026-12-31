{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteImageCancellation where

-- A quotient of a finitely generated p-divisible abelian
-- group has no p-torsion. More generally, only p-torsion
-- elements need belong to the image.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse)
open import RelativeMultiple using (Divisible)
open import GeneratedFrames using (Generated)
open import ThreeByThree using (Period)
open import PrimaryVanishing using (Free)
import FiniteDivision

module At (p : ℕ) (V : AbGroup ℓ-zero) {B : Group₀}
  (i : GroupHom (AbGroup→Group V) B) (gen : Generated V)
  (d : Divisible p (AbGroup→Group V)) where
  private module L = GroupStr (snd B)
  private module D = FiniteDivision.For V (pos p)

  abstract
    free : ((x : fst B) → Period p B x → isInIm i x) → Free p B
    free h x t = T.rec2 (L.is-set _ _) (λ { (v , q) (a , e) →
      sym q ∙ cong (fst i) (sym (e v) ∙ sym (homPresℤ· (multₗHom V a) v (pos p)))
        ∙ homPresℤ· i _ a ∙ cong (a ℤ[ B ]·_) (homPresℤ· i v (pos p)
          ∙ cong (pos p ℤ[ B ]·_) q ∙ t) ∙ rUnitℤ· B a })
      (h x t) (D.scalar {W = V} idGroupHom gen d)

    multiple : (k : ℕ) → Inverse p k →
      ((x : fst B) → isInIm i (pos k ℤ[ B ]· x)) → Free p B
    multiple k (a , u) h = free λ x t → T.map
      (λ { (v , q) → pos a ℤ[ AbGroup→Group V ]· v , homPresℤ· i v (pos a) ∙ cong (pos a ℤ[ B ]·_) q ∙ u B x t })
      (h x)
