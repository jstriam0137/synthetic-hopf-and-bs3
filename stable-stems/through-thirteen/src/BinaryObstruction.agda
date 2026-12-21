{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryObstruction where

-- In a comparison of fibres let i be the bottom inclusion, d the
-- obstruction to lifting through i and p the projection. If a binary
-- multiple of p(v) lifts, the unscaled obstruction is already realized
-- in ker p when that kernel has finite exponent and the target of d has no 2-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (cancel; commute)
open IsGroupHom

module Along {A V W X : Group₀} (i : GroupHom A V) (d : GroupHom V W) (p : GroupHom V X)
  (exact : (x : fst V) → isInKer d x → isInIm i x)
  (zero : (x : fst V) → isInIm i x → isInKer d x)
  (no-two : (w : fst W) → Period 2 W w → w ≡ GroupStr.1g (snd W))
  (k r : ℕ) (kernel : (v : fst V) → isInKer p v → Period ((2 ^ k) · suc (2 · r)) V v) where
  private
    module V = GroupStr (snd V)
    module W = GroupStr (snd W)
    module X = GroupStr (snd X)
    m = suc (2 · r)

  module At (n : ℕ) (inv : Inverse m (2 ^ n)) (v : fst V) (a : fst A)
    (comparison : fst p (fst i a) ≡ pos (2 ^ n) ℤ[ X ]· fst p v) where
    u = (pos (2 ^ n) ℤ[ V ]· v) V.· V.inv (fst i a)
    abstract
      vertical : isInKer p u
      vertical = pres· (snd p) _ _ ∙ cong₂ X._·_ (homPresℤ· p v (pos (2 ^ n)))
        (presinv (snd p) _ ∙ cong X.inv comparison) ∙ X.·InvR _

      obstruction : fst d u ≡ pos (2 ^ n) ℤ[ W ]· fst d v
      obstruction = pres· (snd d) _ _ ∙ cong₂ W._·_ (homPresℤ· d v (pos (2 ^ n)))
        (presinv (snd d) _ ∙ cong W.inv (zero _ T.∣ a , refl ∣₁) ∙ GroupTheory.inv1g W) ∙ W.·IdR _

      odd : Period m W (fst d v)
      odd = cancel {G = W} no-two n _ (commute W (2 ^ n) m _
        ∙ cong (pos m ℤ[ W ]·_) (sym obstruction)
        ∙ cancel {G = W} no-two k _ (sym (multiply W (fst d u) (2 ^ k) m)
          ∙ send {n = (2 ^ k) · m} d u (kernel u vertical)))

      corrected : T.∥ Σ[ b ∈ fst A ] (fst p (fst i b) ≡ fst p v) ∥₁
      corrected = T.map (λ { (b , t) → b , cong (fst p) t ∙ pres· (snd p) v _
        ∙ cong (fst p v X.·_) (presinv (snd p) _ ∙ cong X.inv
          (homPresℤ· p u _ ∙ cong (pos (fst inv) ℤ[ X ]·_) vertical ∙ rUnitℤ· X _) ∙ GroupTheory.inv1g X) ∙ X.·IdR _ })
        (exact (v V.· V.inv (pos (fst inv) ℤ[ V ]· u))
          (pres· (snd d) v _ ∙ cong (fst d v W.·_) (presinv (snd d) _
            ∙ cong W.inv (homPresℤ· d u _ ∙ cong (pos (fst inv) ℤ[ W ]·_) obstruction
              ∙ snd inv W (fst d v) odd)) ∙ W.·InvR _))
