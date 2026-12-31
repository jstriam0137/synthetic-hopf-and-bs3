{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreGap where

-- Adjacent sphere groups of exponent prime to p give a gap in
-- the homotopy groups of a Moore space in the excision range.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemSeven.CircleExponents using (Exponent)
import MooreCyclic

module At (m p j : ℕ) (r : 2 + j + 1 ≤ (2 + m + suc m)) (s : 3 + j + 1 ≤ (2 + m + suc m))
  (u : 1 ≤ ((m + suc m) ∸ j)) (v : 1 ≤ ((m + suc m) ∸ suc j)) where
  module A = MooreCyclic.Model.At m p j r s u v
  open A using (F; G; H; b)
  abstract
    gap : (e f : ℕ) → Inverse p e → Inverse f p → Exponent e H → Exponent f F →
      isContr (fst G)
    gap e f i k a c = GroupStr.1g (snd G) , λ x →
      T.rec (GroupStr.is-set (snd G) _ _) (λ { (v , t) → sym (zero v) ∙ t }) (A.cover e i a x)
      where
      zero : (x : fst F) → fst b x ≡ GroupStr.1g (snd G)
      zero x = cong (fst b) (sym (snd k F x (c x)))
        ∙ homPresℤ· b (pos p ℤ[ F ]· x) (pos (fst k))
        ∙ cong (pos (fst k) ℤ[ G ]·_) (A.kill x)
        ∙ rUnitℤ· G (pos (fst k))
