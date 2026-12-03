{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCochainSupportedFunctions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.FiniteCochainBiweight as F

module At (X : Type₀) (G : AbGroup ℓ-zero) (a b : X → Bool) where
  open AbGroupStr (G .snd) using (0g)
  Index = Σ[ x ∈ X ] (a x ≡ true) × (b x ≡ true)
  Full = ΠAbGroup {X = X} (λ _ → G)
  Term = ΠAbGroup {X = Index} (λ _ → G)
  gate : Bool → G .fst → G .fst
  gate false x = 0g
  gate true x = x
  private
    choose : (z : Bool) → (z ≡ true → G .fst) → G .fst
    choose false h = 0g
    choose true h = h refl
    yes : ∀ z h → (e : z ≡ true) → choose z h ≡ h e
    yes false h e = Empty.rec (false≢true e)
    yes true h e = cong h (isSetBool _ _ refl e)
    held : ∀ v w (f : v ≡ true → w ≡ true → G .fst) → gate v (choose v λ p → choose w (f p)) ≡ choose v λ p → choose w (f p)
    held false w f = refl
    held true w f = refl
    held₂ : ∀ v w (f : v ≡ true → w ≡ true → G .fst) → gate w (choose v λ p → choose w (f p)) ≡ choose v λ p → choose w (f p)
    held₂ false false f = refl
    held₂ false true f = refl
    held₂ true false f = refl
    held₂ true true f = refl
    normalized : ∀ v w x → gate v x ≡ x → gate w x ≡ x → choose v (λ _ → choose w λ _ → x) ≡ x
    normalized false w x p q = p
    normalized true false x p q = q
    normalized true true x p q = refl
  extend : Term .fst → Full .fst
  extend f x = choose (a x) λ p → choose (b x) λ q → f (x , p , q)
  module Coordinates (S : AbGroup ℓ-zero) (e : AbGroupEquiv S Full) (p q : AbGroupHom S S)
    (first : ∀ u x → e .fst .fst (p .fst u) x ≡ gate (a x) (e .fst .fst u x))
    (second : ∀ u x → e .fst .fst (q .fst u) x ≡ gate (b x) (e .fst .fst u x)) where
    module Sub = F.Fixed S p q
    private
      inject : ∀ {u v} → e .fst .fst u ≡ e .fst .fst v → u ≡ v
      inject {u} {v} h = sym (retEq (e .fst) u) ∙ cong (invEq (e .fst)) h ∙ retEq (e .fst) v
    read : Sub.Coeff → Term .fst
    read u z = e .fst .fst (u .fst) (z .fst)
    restore : Term .fst → Sub.Coeff
    restore f = z , inject (funExt (λ x → first z x ∙ cong (gate (a x)) (run x) ∙ held (a x) (b x) (λ d w → f (x , d , w)) ∙ sym (run x)))
      , inject (funExt (λ x → second z x ∙ cong (gate (b x)) (run x) ∙ held₂ (a x) (b x) (λ d w → f (x , d , w)) ∙ sym (run x)))
      where
      z = invEq (e .fst) (extend f)
      run : ∀ x → e .fst .fst z x ≡ extend f x
      run = funExt⁻ (secEq (e .fst) (extend f))
    private
      sec : ∀ f → read (restore f) ≡ f
      sec f = funExt (λ z → funExt⁻ (secEq (e .fst) (extend f)) (z .fst)
        ∙ yes (a (z .fst)) (λ h → choose (b (z .fst)) (λ j → f (z .fst , h , j))) (z .snd .fst)
        ∙ yes (b (z .fst)) (λ j → f (z .fst , z .snd .fst , j)) (z .snd .snd))
      ret : ∀ u → restore (read u) ≡ u
      ret u = Sub.same (cong (invEq (e .fst)) (funExt (λ x → normalized (a x) (b x) (e .fst .fst (u .fst) x)
        (sym (first (u .fst) x) ∙ cong (λ v → e .fst .fst v x) (u .snd .fst))
        (sym (second (u .fst) x) ∙ cong (λ v → e .fst .fst v x) (u .snd .snd)))) ∙ retEq (e .fst) (u .fst))
    equivalence : AbGroupEquiv Sub.group Term
    equivalence .fst = isoToEquiv (iso read restore sec ret)
    equivalence .snd = makeIsGroupHom (λ u v → funExt (λ z → funExt⁻ (IsGroupHom.pres· (e .snd) (u .fst) (v .fst)) (z .fst)))
