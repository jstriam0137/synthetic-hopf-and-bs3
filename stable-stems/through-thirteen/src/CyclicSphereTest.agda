{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicSphereTest where

-- A quotient of πₙ(Sⁿ) with a faithful integral reading is either
-- trivial or free on its given generator. This is a constructive
-- disjunction, obtained by inspecting the degree of the reading.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupIso; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; ·lCancel; ·rCancel)
open import Cubical.Data.Nat using (snotz; suc)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open IsGroupHom

module Test {G H : Group₀} (u : fst G)
    (multiple : (x : fst G) → Σ[ k ∈ ℤ ] x ≡ k ℤ[ G ]· u)
    (w : GroupHom G H) (onto : isSurjective w)
    (h : GroupHom H ℤGroup) (detect : isInjective h) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    r = compGroupHom w h

    abstract
      trivial : fst r u ≡ pos 0 → isContr (fst H)
      trivial p = B.1g , λ x → T.rec (B.is-set _ _) (λ { (v , t) →
        let k = fst (multiple v) in sym
          (sym t ∙ cong (fst w) (snd (multiple v)) ∙ homPresℤ· w u k
            ∙ cong (k ℤ[ H ]·_) (detect (fst w u) p) ∙ rUnitℤ· H k) }) (onto x)

      free : ¬ (fst r u ≡ pos 0) → isInjective w
      free nz x p = snd m ∙ cong (_ℤ[ G ]· u)
        (·rCancel (fst r u) (fst m) (pos 0)
          (ℤ·≡· (fst m) (fst r u) ∙ sym (homPresℤ· r u (fst m))
            ∙ cong (fst r) (sym (snd m)) ∙ cong (fst h) p ∙ pres1 (snd h)) nz)
        where
        m : Σ[ k ∈ ℤ ] x ≡ k ℤ[ G ]· u
        m = multiple x

      choose : (a : ℤ) → fst r u ≡ a → isContr (fst H) ⊎ isInjective w
      choose (pos 0) p = inl (trivial p)
      choose (pos (suc n)) p = inr (free (λ q → snotz (cong abs (sym p ∙ q))))
      choose (negsuc n) p = inr (free (λ q → snotz (cong abs (sym p ∙ q))))

  dichotomy : isContr (fst H) ⊎ isInjective w
  dichotomy = choose _ refl
