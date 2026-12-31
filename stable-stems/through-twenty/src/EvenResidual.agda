{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenResidual where

-- Dividing in the image of the connecting map requires a correction
-- in the next group. A bound on its two-primary torsion suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Sum.Base as Sum
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import PrimeTransfer using (Reduced)
open IsGroupHom

module At (X : Group₀) (c : Comm X) where
  module A = GroupStr (snd X)
  two = Torsion.scale X c 2
  four = Torsion.scale X c 4
  Fits : fst X → Type₀
  Fits x = isInIm four (fst two x)

  abstract
    images : {Y : Group₀} (d : Comm Y) (f : GroupHom Y X) (x : fst Y) →
      isInIm (Torsion.scale Y d 4) (pos 2 ℤ[ Y ]· x) → Fits (fst f x)
    images d f x = T.map (λ { (v , t) → fst f v ,
      sym (homPresℤ· f v (pos 4)) ∙ cong (fst f) t ∙ homPresℤ· f x (pos 2) })

    add : (x y : fst X) → Fits x → Fits y → Fits (x A.· y)
    add x y = T.map2 (λ { (v , t) (w , u) → v A.· w , pres· (snd four) v w
      ∙ cong₂ A._·_ t u ∙ sym (pres· (snd two) x y) })

    double : (x : fst X) → Fits (fst two x)
    double x = T.∣ x , multiply X x 2 2 ∣₁

    involution : (x : fst X) → Period 2 X x → Fits x
    involution x t = T.∣ A.1g , pres1 (snd four) ∙ sym t ∣₁

    undo : (x y : fst X) → Fits y → Fits (x A.· A.inv y) → Fits x
    undo x y t p = subst Fits
      (sym (A.·Assoc x (A.inv y) y) ∙ cong (x A.·_) (A.·InvL y) ∙ A.·IdR _)
      (add (x A.· A.inv y) y p t)

    odd : (k : ℕ) (x : fst X) → Fits (pos (suc (2 · k)) ℤ[ X ]· x) → Fits x
    odd k x p = subst Fits (sym (A.·Assoc x y (A.inv y)) ∙ cong (x A.·_) (A.·InvR y) ∙ A.·IdR _)
      (add (x A.· y) (A.inv y) (subst Fits (cong (x A.·_) (multiply X x 2 k)) p)
        (subst Fits (presinv (snd two) _) (double (A.inv (pos k ℤ[ X ]· x)))))
      where
      y : fst X
      y = fst two (pos k ℤ[ X ]· x)

    thirty : (x : fst X) → Period 30 X x → Fits x
    thirty x t = T.∣ pos 8 ℤ[ X ]· x , sym (multiply X x 4 8)
      ∙ distrℤ· X x (pos 2) (pos 30) ∙ cong (fst two x A.·_) t ∙ A.·IdR _ ∣₁

  module Exact {B D Y : Group₀}
    (i : GroupHom B X) (d : GroupHom X D) (j : GroupHom D Y)
    (prev : (x : fst X) → isInKer d x → isInIm i x)
    (next : (x : fst D) → isInKer j x → isInIm d x)
    (last : (x : fst D) → isInIm d x → isInKer j x)
    (fits : (x : fst B) → Fits (fst i x))
    (halve : (x : fst D) → T.∥ Σ[ y ∈ fst D ] pos 2 ℤ[ D ]· y ≡ x ∥₁)
    (small : Reduced 8 Y) where
    private
      module Z = GroupStr (snd D)
      abstract
        divide : (k : ℕ) (x : fst D) →
          T.∥ Σ[ y ∈ fst D ] pos (2 ^ k) ℤ[ D ]· y ≡ x ∥₁
        divide zero x = T.∣ x , Z.·IdR x ∣₁
        divide (suc k) x = T.rec T.squash₁ (λ { (y , p) → T.map
          (λ { (z , t) → z , multiply D z 2 (2 ^ k)
            ∙ cong (pos 2 ℤ[ D ]·_) t ∙ p }) (divide k y) }) (halve x)

        right : (x : fst X) (z : fst D) → pos 64 ℤ[ D ]· z ≡ fst d x →
          isInIm d (pos 8 ℤ[ D ]· z)
        right x z p = next _ (homPresℤ· j z (pos 8) ∙ small _
          (sym (multiply Y (fst j z) 8 8)
          ∙ sym (homPresℤ· j z (pos 64)) ∙ cong (fst j) p ∙ last _ T.∣ x , refl ∣₁))

        adjust : (x z : fst X) → fst d z ≡ fst d x → Fits z → Fits x
        adjust x z e t = undo x z t (T.rec T.squash₁
          (λ { (u , r) → subst Fits r (fits u) })
          (prev (x A.· A.inv z) (pres· (snd d) x (A.inv z)
            ∙ cong (fst d x Z.·_) (presinv (snd d) z ∙ cong Z.inv e) ∙ Z.·InvR _)))

    abstract
      all : (x : fst X) → Fits x
      all x = T.rec T.squash₁ (λ { (z , e) → T.rec T.squash₁
        (λ { (u , t) → adjust x (fst two (pos 4 ℤ[ X ]· u))
          (homPresℤ· d _ (pos 2) ∙ cong (pos 2 ℤ[ D ]·_) (homPresℤ· d u (pos 4))
            ∙ sym (multiply D (fst d u) 2 4) ∙ cong (pos 8 ℤ[ D ]·_) t
            ∙ sym (multiply D z 8 8) ∙ e)
          (double _) }) (right x z e) }) (divide 6 (fst d x))
