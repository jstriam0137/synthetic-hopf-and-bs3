{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CompareProjective where

-- Compare two nullhomotopies after matching normalized restrictions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.Join as Join
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
import SyntheticGeometry.PathProjective as PP
open import StemSeven.CoefficientSphere using (Constant)

module On (B : Pointed₀) {Y : Type₀} (f g : typ B → Y) where
  module P = PP.Projective (typ B) (pt B)
  At : ℕ → Type₀
  At n = (u : P.HP n) → f (fst u) ≡ g (fst u)

  abstract
    extend : (n : ℕ) (h : At n) → Constant (λ t → h (pt B , t)) → At (suc n)
    extend n h base = next
      where
      along : (x : typ B) → pt B ≡ x → Constant (λ u → h (x , u))
      along x p = J (λ t _ → Constant (λ u → h (t , u))) base p

      next : At (suc n)
      next (x , Join.inl t) = h (x , t)
      next (x , Join.inr p) = fst (along x p)
      next (x , Join.push t p i) = snd (along x p) t i

    compare : (n : ℕ) (c : Y)
      (p : f (pt B) ≡ c) (q : g (pt B) ≡ c)
      (h : (u : P.HP n) → f (fst u) ≡ c) (k : (u : P.HP n) → g (fst u) ≡ c)
      → ((t : P.coordinates n (pt B)) →
         sym p ∙ h (pt B , t) ≡ sym q ∙ k (pt B , t))
      → At (suc n)
    compare n c p q h k e = extend n (λ u → h u ∙ sym (k u))
      (p ∙ sym q , λ t → base (h (pt B , t)) (k (pt B , t)) (e t))
      where
      base : (a : f (pt B) ≡ c) (b : g (pt B) ≡ c)
        → sym p ∙ a ≡ sym q ∙ b → a ∙ sym b ≡ p ∙ sym q
      base a b v = cong (_∙ sym b) (sym (compPathl-cancel p a) ∙ cong (p ∙_) v)
        ∙ sym (Cubical.Foundations.GroupoidLaws.assoc p (sym q ∙ b) (sym b))
        ∙ cong (p ∙_) (compPathr-cancel (sym b) (sym q))

    finish : (n k : ℕ) → isConnected k (P.coordinates n (pt B)) → isConnected 2 (typ B)
      → isOfHLevel k (f (pt B) ≡ g (pt B)) → At n → (x : typ B) → f x ≡ g x
    finish n k conn cb l h x = Tr.rec lev (λ u → h (x , u)) (fst at)
      where
      point : Tr.∥ pt B ≡ x ∥ 1
      point = fst (isConnectedPath 1 cb (pt B) x)
      lev : isOfHLevel k (f x ≡ g x)
      lev = Tr.rec (isPropIsOfHLevel _) (λ p → subst (λ t → isOfHLevel k (f t ≡ g t)) p l) point
      at : isConnected k (P.coordinates n x)
      at = Tr.rec isPropIsContr (λ p → subst (λ t → isConnected k (P.coordinates n t)) p conn) point
