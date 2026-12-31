{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RaisedSecond where

-- Read the marked second stem in iterate coordinates. Transport
-- the two-value statement together with its sphere dimensions,
-- so no long comparison of suspension iterates is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem; second-stem-at-one)
open import SuspendedEtaChain using (η₄; η₅)
open import SuspensionComposition using (S; raise; module Post)
open import ReadSuspensions using (on-map)
import IndexedSuspensions as I
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = Stem 2
  Covers : I.Classes.Total → Type
  Covers ((m , d) , v) = (w : π' (suc m) (S d)) → (w ≡ 1π' _) ⊎ (w ≡ v)

  base = ∣ η₄ ∘∙ η₅ ∣₂
  abstract
    bottom : Covers (I.Classes.pack 5 3 base)
    bottom x = subst (λ y → (y ≡ 1π' _) ⊎ (y ≡ base)) (secEq e x)
      (ℤ/2-elim {A = λ i → (fst e i ≡ 1π' _) ⊎ (fst e i ≡ base)}
        (inl (pres1 (snd (second-stem 0)))) (inr (second-stem-at-one 0)) (invEq e x))
      where
      e : fst (ℤGroup/ 2) ≃ fst (A.G 0)
      e = fst (second-stem 0)

    raised : (k : ℕ) → Covers (I.Classes.pack (A.index k) (suc (k + 2))
      (fst (fst (A.stabilize k)) base))
    raised k x = split (bottom (invEq e x))
      where
      e : fst (A.G 0) ≃ fst (A.G k)
      e = fst (A.stabilize k)
      split : (invEq e x ≡ 1π' _) ⊎ (invEq e x ≡ base) →
        (x ≡ 1π' _) ⊎ (x ≡ fst e base)
      split (inl p) = inl (sym (secEq e x) ∙ cong (fst e) p ∙ pres1 (snd (A.stabilize k)))
      split (inr p) = inr (sym (secEq e x) ∙ cong (fst e) p)

module At (k : ℕ) where
  a = raise 4 3 k η₄
  b = raise 5 4 k η₅
  private
    pack = I.Classes.pack (k + 5) (k + 3)
  abstract
    cases : Covers (pack ∣ a ∘∙ b ∣₂)
    cases = subst Covers (I.through 2 0 k base ∙ cong pack
      (Post.natural 5 4 3 η₄ k ∣ η₅ ∣₂ ∙ cong (fst (π'∘∙Hom (k + 5) a)) (on-map 5 4 k η₅)))
      (raised (k + 0))

  module Vanishing {X : Pointed₀} (f : S (k + 3) →∙ X) (p : ∣ f ∘∙ a ∣₂ ≡ 1π' _) where
    private
      post = π'∘∙Hom (k + 5) f
      extra : ∣ f ∘∙ (a ∘∙ b) ∣₂ ≡ 1π' _
      extra = cong ∣_∣₂ (sym (∘∙-assoc f a b))
        ∙ cong (ST.map (_∘∙ b)) p ∙ cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))
    abstract
      zero : (x : π' (suc (k + 5)) (S (k + 3))) → isInKer post x
      zero x = split (cases x)
        where
        split : (x ≡ 1π' _) ⊎ (x ≡ ∣ a ∘∙ b ∣₂) → isInKer post x
        split (inl e) = cong (fst post) e ∙ pres1 (snd post)
        split (inr e) = cong (fst post) e ∙ extra
