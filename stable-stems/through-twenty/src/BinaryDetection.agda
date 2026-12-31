{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryDetection where

-- An odd multiple detects all elements of 2-power order. A bound on
-- its image bounds their entire subgroup, even without finite choice.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _^_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; Comm; two)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open IsGroupHom

module At (G : Group₀) (c : Comm G) where
  scale = Torsion.scale G c
  private module A = GroupStr (snd G)

  Binary : fst G → Type₀
  Binary x = T.∥ Σ[ k ∈ ℕ ] pos (2 ^ k) ℤ[ G ]· x ≡ A.1g ∥₁
  Part = Σ[ x ∈ fst G ] Binary x

  Detects : GroupHom G G → Type₀
  Detects f = (x : fst G) → Binary x → isInKer f x → x ≡ A.1g

  abstract
    stable : (f : GroupHom G G) (x : fst G) → Binary x → Binary (fst f x)
    stable f x = T.map (λ { (k , p) → k , sym (homPresℤ· f x (pos (2 ^ k)))
      ∙ cong (fst f) p ∙ pres1 (snd f) })

    odd : (n : ℕ) → Detects (scale (suc (2 · n)))
    odd n x p k = T.rec (A.is-set _ _) (λ { (l , t) → cancel l x t k }) p
      where
      cancel : (l : ℕ) (y : fst G) → pos (2 ^ l) ℤ[ G ]· y ≡ A.1g →
        pos (suc (2 · n)) ℤ[ G ]· y ≡ A.1g → y ≡ A.1g
      cancel zero y t q = sym (A.·IdR y) ∙ t
      cancel (suc l) y t q = sym (snd (two n) G y q)
        ∙ cong (pos (suc n) ℤ[ G ]·_) (cancel l (fst (scale 2) y)
          (sym (multiply G y (2 ^ l) 2) ∙ cong (λ j → pos j ℤ[ G ]· y) (·-comm (2 ^ l) 2) ∙ t)
          (sym (homPresℤ· (scale 2) y (pos (suc (2 · n)))) ∙ cong (fst (scale 2)) q ∙ pres1 (snd (scale 2))))
        ∙ rUnitℤ· G (pos (suc n))

    compose : (f g : GroupHom G G) → Detects f → Detects g → Detects (compGroupHom f g)
    compose f g a b x p t = a x p (b (fst f x) (stable f x p) t)

  module Via (f : GroupHom G G) (det : Detects f)
    (period : (v : fst G) → pos 4 ℤ[ G ]· fst f v ≡ A.1g) where
    abstract
      fourth : (x : fst G) → Binary x → pos 4 ℤ[ G ]· x ≡ A.1g
      fourth x p = det _ (stable (scale 4) x p) (homPresℤ· f x (pos 4) ∙ period x)

      mono : (x y : Part) → fst f (fst x) ≡ fst f (fst y) → x ≡ y
      mono (x , p) (y , q) t = Σ≡Prop (λ _ → T.squash₁)
        (GroupTheory.invUniqueL G (det _ T.∣ 2 , diff (scale 4) (fourth x p ∙ sym (fourth y q)) ∣₁ (diff f t))
          ∙ GroupTheory.invInv G y)
        where
        diff : (h : GroupHom G G) → fst h x ≡ fst h y → isInKer h (x A.· A.inv y)
        diff h eq = pres· (snd h) x _ ∙ cong₂ A._·_ eq (presinv (snd h) y) ∙ A.·InvR _

      bound : {m : ℕ} → ImageBound m (fst f) → Bound m Part
      bound b l g = T.map (λ { (a , t) → a , λ i j r → mono (g i) (g j) (t i j r) })
        (b l (λ i → fst (g i)))
