{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HalvingBoundary where

-- If a subgroup is closed under taking halves, any homomorphism
-- on it of bounded 2-primary exponent vanishes. We work with an
-- exact sequence, without constructing representatives of a quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import BinaryExponent using (commute)
open IsGroupHom

module Along {V W X Y : Group₀} (d : GroupHom V W) (r : GroupHom W X)
  (exact : (w : fst W) → isInKer r w → isInIm d w)
  (zero-map : (w : fst W) → isInIm d w → isInKer r w)
  (closed : (w : fst W) → Period 2 X (fst r w) → isInKer r w)
  (half : (w : fst W) → T.∥ Σ[ u ∈ fst W ] pos 2 ℤ[ W ]· u ≡ w ∥₁)
  (f : GroupHom V Y) (kills : (v : fst V) → isInKer d v → isInKer f v) where
  private
    module V = GroupStr (snd V)
    module W = GroupStr (snd W)
    module Y = GroupStr (snd Y)
    abstract
      same : (v u : fst V) → fst d v ≡ fst d u → fst f v ≡ fst f u
      same v u p = GroupTheory.·CancelR Y (Y.inv (fst f u))
        (cong (fst f v Y.·_) (sym (presinv (snd f) u))
          ∙ sym (pres· (snd f) v (V.inv u))
          ∙ kills (v V.· V.inv u) (pres· (snd d) v (V.inv u)
            ∙ cong₂ W._·_ p (presinv (snd d) u) ∙ W.·InvR _)
          ∙ sym (Y.·InvR _))

  abstract
    divides : (v : fst V) → T.∥ Σ[ u ∈ fst V ] pos 2 ℤ[ Y ]· fst f u ≡ fst f v ∥₁
    divides v = T.rec T.squash₁ (λ { (w , t) → T.map
      (λ { (u , e) → u , sym (homPresℤ· f u (pos 2)) ∙ same (pos 2 ℤ[ V ]· u) v
        (homPresℤ· d u (pos 2) ∙ cong (pos 2 ℤ[ W ]·_) e ∙ t) })
      (exact w (closed w (sym (homPresℤ· r w (pos 2))
         ∙ cong (fst r) t ∙ zero-map _ T.∣ v , refl ∣₁))) }) (half (fst d v))

    vanish : (k : ℕ) → ((v : fst V) → Period (2 ^ k) Y (fst f v)) →
      (v : fst V) → isInKer f v
    vanish zero p v = sym (Y.·IdR _) ∙ p v
    vanish (suc k) p = vanish k λ v → T.rec (Y.is-set _ _) (λ { (u , t) →
      cong (pos (2 ^ k) ℤ[ Y ]·_) (sym t) ∙ commute Y (2 ^ k) 2 _
        ∙ sym (multiply Y (fst f u) 2 (2 ^ k)) ∙ p u }) (divides v)
