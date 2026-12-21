{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryHyperplane where

-- A homomorphism from a binary three-space with a nontrivial
-- two-point image. Choose a pivot and drop its coordinate.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import SplitKernel using (C₂; Klein; Cube; a₁; a₂; a₃)
open IsGroupHom

private
  module P = GroupStr (snd Cube)
  module K = GroupStr (snd Klein)
  o : fst C₂
  o = 0 , tt
  i : fst C₂
  i = 1 , tt
  swap₁₂ swap₁₃ : fst Cube → fst Cube
  swap₁₂ (a , b , c) = b , a , c
  swap₁₃ (a , b , c) = c , b , a
  s₁₂ s₁₃ : GroupEquiv Cube Cube
  s₁₂ = isoToEquiv (iso swap₁₂ swap₁₂ (λ _ → refl) (λ _ → refl)) , makeIsGroupHom λ _ _ → refl
  s₁₃ = isoToEquiv (iso swap₁₃ swap₁₃ (λ _ → refl) (λ _ → refl)) , makeIsGroupHom λ _ _ → refl

module At {A B : Group₀} (f : GroupHom A B) (u : fst B)
  (nz : ¬ (u ≡ GroupStr.1g (snd B)))
  (binary : (x : fst A) → T.∥ isInKer f x ⊎ (fst f x ≡ u) ∥₁)
  (live : ¬ ((x : fst A) → isInKer f x)) where
  private
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
  abstract
    image : (x : fst A) → isInKer f x ⊎ (fst f x ≡ u)
    image x = T.rec (isProp⊎ (B.is-set _ _) (B.is-set _ _) (λ p q → nz (sym q ∙ p))) (λ t → t) (binary x)

  Pivot = Σ[ e ∈ GroupEquiv Cube A ] fst f (fst (fst e) a₁) ≡ u

  module Pick (e : GroupEquiv Cube A) where
    private
      x = fst (fst e)
      check : (v : fst Cube) → isInKer f (x v) ⊎ (fst f (x v) ≡ u)
      check v = image (x v)
      excluded : isInKer f (x a₁) → isInKer f (x a₂) → isInKer f (x a₃) → Empty.⊥
      excluded p q r = live λ z → cong (fst f) (sym (secEq (fst e) z)) ∙ all (invEq (fst e) z)
        where
        F : fst Cube → Type₀
        F v = isInKer f (x v)
        zero : F P.1g
        zero = cong (fst f) (pres1 (snd e)) ∙ pres1 (snd f)
        add : (a b : fst Cube) → F a → F b → F (a P.· b)
        add a b s t = cong (fst f) (pres· (snd e) a b) ∙ pres· (snd f) (x a) (x b)
          ∙ cong₂ B._·_ s t ∙ B.·IdR _
        all : (v : fst Cube) → F v
        all (a , b , c) = subst F
          (≡-× (GroupStr.·IdR (snd C₂) a) (≡-×
            (GroupStr.·IdL (snd C₂) _ ∙ GroupStr.·IdR (snd C₂) b)
            (GroupStr.·IdL (snd C₂) _ ∙ GroupStr.·IdL (snd C₂) c)))
          (add (a , o , o) ((o , b , o) P.· (o , o , c))
            (ℤ/2-elim {A = λ k → F (k , o , o)} zero p a)
            (add (o , b , o) (o , o , c)
              (ℤ/2-elim {A = λ k → F (o , k , o)} zero q b)
              (ℤ/2-elim {A = λ k → F (o , o , k)} zero r c)))
    pivot : Pivot
    pivot with check a₁ | check a₂ | check a₃
    ... | inr p | _ | _ = e , p
    ... | inl p | inr q | _ = compGroupEquiv s₁₂ e , q
    ... | inl p | inl q | inr r = compGroupEquiv s₁₃ e , r
    ... | inl p | inl q | inl r = Empty.rec (excluded p q r)

  module Drop (e : GroupEquiv Cube A) (hit : fst f (fst (fst e) a₁) ≡ u) where
    private
      x = fst (fst e)
      p = invEq (fst e)
      projection : GroupHom (kerGroup f) Klein
      fst projection (a , _) = snd (p a)
      snd projection = makeIsGroupHom λ a b → cong snd
        (pres· (snd (invGroupEquiv e)) (fst a) (fst b))

      abstract
        injective : isInjective projection
        injective (a , t) q = kerGroup≡ f (sym equal ∙ decide (fst (p a)) (cong (fst f) equal ∙ t))
          where
          equal : x (fst (p a) , K.1g) ≡ a
          equal = cong (λ z → x (fst (p a) , z)) (sym q) ∙ secEq (fst e) a
          decide : (b : fst C₂) → isInKer f (x (b , K.1g)) → x (b , K.1g) ≡ A.1g
          decide = ℤ/2-elim {A = λ b → isInKer f (x (b , K.1g)) → x (b , K.1g) ≡ A.1g}
            (λ _ → pres1 (snd e)) (λ z → Empty.rec (nz (sym hit ∙ z)))

        onto : isSurjective projection
        onto y with image (x (o , y))
        ... | inl t = T.∣ (x (o , y) , t) , cong snd (retEq (fst e) (o , y)) ∣₁
        ... | inr t = T.∣ (z , member) , cong snd
          (pres· (snd (invGroupEquiv e)) (x (o , y)) (A.inv (x a₁))
            ∙ cong₂ P._·_ (retEq (fst e) (o , y))
              (presinv (snd (invGroupEquiv e)) (x a₁) ∙ cong P.inv (retEq (fst e) a₁)))
          ∙ K.·IdR y ∣₁
          where
          z : fst A
          z = x (o , y) A.· A.inv (x a₁)
          member : isInKer f z
          member = pres· (snd f) (x (o , y)) (A.inv (x a₁))
            ∙ cong₂ B._·_ t (presinv (snd f) (x a₁) ∙ cong B.inv hit) ∙ B.·InvR u

    chart : GroupEquiv Klein (kerGroup f)
    chart = invGroupEquiv (BijectionIsoToGroupEquiv (bijIso projection injective onto))

  module With (e : GroupEquiv Cube A) where
    b = Pick.pivot e
    kernel : GroupEquiv Klein (kerGroup f)
    kernel = Drop.chart (fst b) (snd b)
    preimage : Σ[ x ∈ fst A ] fst f x ≡ u
    preimage = fst (fst (fst b)) a₁ , snd b

  abstract
    onto : T.∥ GroupEquiv Cube A ∥₁ → isInIm f u
    onto = T.map With.preimage

    classified : T.∥ GroupEquiv Cube A ∥₁ → T.∥ GroupEquiv Klein (kerGroup f) ∥₁
    classified = T.map With.kernel
