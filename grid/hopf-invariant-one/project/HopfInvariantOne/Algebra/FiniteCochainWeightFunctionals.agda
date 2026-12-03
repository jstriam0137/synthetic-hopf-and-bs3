{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCochainWeightFunctionals where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Algebra.CochainFixedGroup as Fixed

module At (X : Type₀) (V : AbGroup ℓ-zero) (w : X → Bool) where
  G = ΠAbGroup {X = X} (λ _ → V)
  Index = Σ[ x ∈ X ] w x ≡ true
  H = ΠAbGroup {X = Index} (λ _ → V)
  gate : Bool → V .fst → V .fst
  gate false v = AbGroupStr.0g (V .snd)
  gate true v = v
  private
    choose : (b : Bool) → (b ≡ true → V .fst) → V .fst
    choose false h = AbGroupStr.0g (V .snd)
    choose true h = h refl
    hold : ∀ b h → gate b (choose b h) ≡ choose b h
    hold false f = refl
    hold true f = refl
    run : ∀ b h (p : b ≡ true) → choose b h ≡ h p
    run false h p = Empty.rec (false≢true p)
    run true h p = cong h (isSetBool _ _ refl p)
    recover : ∀ b v → gate b v ≡ v → choose b (λ _ → v) ≡ v
    recover false v p = p
    recover true v p = refl
  module With (p : AbGroupHom G G) (law : ∀ f x → p .fst f x ≡ gate (w x) (f x)) where
    module F = Fixed.Fixed {G = G} p
    read : F.Point → H .fst
    read u z = u .fst (z .fst)
    restore : H .fst → F.Point
    restore f = g , funExt (λ x → law g x ∙ hold (w x) (λ e → f (x , e)))
      where g : X → V .fst
            g x = choose (w x) λ e → f (x , e)
    equivalence : AbGroupEquiv F.group H
    equivalence .fst = isoToEquiv (iso read restore
      (λ f → funExt (λ z → run (w (z .fst)) (λ e → f (z .fst , e)) (z .snd)))
      (λ u → F.same (funExt (λ x → recover (w x) (u .fst x) (sym (law (u .fst) x) ∙ funExt⁻ (u .snd) x)))))
    equivalence .snd = makeIsGroupHom (λ _ _ → refl)
