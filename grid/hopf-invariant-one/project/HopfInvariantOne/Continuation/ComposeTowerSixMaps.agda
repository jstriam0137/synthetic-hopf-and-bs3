{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.ComposeTowerSixMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)

private
  paste : ∀ {ℓ} {A B C A' B' C' : Pointed ℓ}
    {a : A' →∙ A} {b : B' →∙ B} {c : C' →∙ C}
    {f' : A' →∙ B'} {f : A →∙ B} {g' : B' →∙ C'} {g : B →∙ C}
    → c ∘∙ g' ≡ g ∘∙ b → b ∘∙ f' ≡ f ∘∙ a → c ∘∙ (g' ∘∙ f') ≡ (g ∘∙ f) ∘∙ a
  paste {a = a} {b} {c} {f'} {f} {g'} {g} p q =
    sym (∘∙-assoc c g' f') ∙ cong (_∘∙ f') p ∙ ∘∙-assoc g b f'
    ∙ cong (g ∘∙_) q ∙ sym (∘∙-assoc g f a)


compose : ∀ {ℓ} {A B C : TowerSix ℓ} → TowerSixMap A B → TowerSixMap B C → TowerSixMap A C
compose {A = a} {B = b} {C = c} f g = record { on₀ = G.on₀ ∘∙ F.on₀ ; on₁ = G.on₁ ∘∙ F.on₁ ; on₂ = G.on₂ ∘∙ F.on₂ ;
  on₃ = G.on₃ ∘∙ F.on₃ ; on₄ = G.on₄ ∘∙ F.on₄ ; on₅ = G.on₅ ∘∙ F.on₅ ;
  square₀ = paste {a = A.i₀} {B.i₀} {C.i₀} {F.on₁} {F.on₀} {G.on₁} {G.on₀} G.square₀ F.square₀ ;
  square₁ = paste {a = A.i₁} {B.i₁} {C.i₁} {F.on₂} {F.on₁} {G.on₂} {G.on₁} G.square₁ F.square₁ ;
  square₂ = paste {a = A.i₂} {B.i₂} {C.i₂} {F.on₃} {F.on₂} {G.on₃} {G.on₂} G.square₂ F.square₂ ;
  square₃ = paste {a = A.i₃} {B.i₃} {C.i₃} {F.on₄} {F.on₃} {G.on₄} {G.on₃} G.square₃ F.square₃ ;
  square₄ = paste {a = A.i₄} {B.i₄} {C.i₄} {F.on₅} {F.on₄} {G.on₅} {G.on₄} G.square₄ F.square₄ }
  where
  module F = TowerSixMap f
  module G = TowerSixMap g
  module A = TowerSix a
  module B = TowerSix b
  module C = TowerSix c
