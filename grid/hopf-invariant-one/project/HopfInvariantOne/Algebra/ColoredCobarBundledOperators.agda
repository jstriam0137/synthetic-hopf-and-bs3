{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarBundledOperators where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
import HopfInvariantOne.Algebra.ColoredCobarBundledGroups as Groups
import HopfInvariantOne.Algebra.ColoredCobarFiniteCone as Cone
import HopfInvariantOne.Algebra.ColoredCobarNamedSubcomplex as Named
import HopfInvariantOne.Algebra.ColoredCobarBigradedComparison as Comparison

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  module G = Groups.At A combine V twice m
  module K = Comparison.At A weight combine preserves V twice m
  module F = G.F
  module N = Named.At A combine V twice m using (chain-map; reflect)
  open AbGroupStr (V .snd) using (0g; +Assoc; +Comm; +IdL) renaming (_+_ to _⊕_)
  C = G.Colored zero m
  P = G.Normal zero m
  inc = G.inclusion zero m
  private
    shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
    shuffle a b c d = sym (+Assoc _ _ _) ∙ cong (a ⊕_) (+Assoc _ _ _ ∙ cong (_⊕ d) (+Comm b c) ∙ sym (+Assoc _ _ _)) ∙ +Assoc _ _ _
    couple-add : ∀ {j} (f g : F.Q.W m j) ts x → F.Q.c-step (λ a y → f a y ⊕ g a y) ts x ≡ F.Q.c-step f ts x ⊕ F.Q.c-step g ts x
    couple-add {j} f g ts x = cong (λ z → z ts .fst x) (IsGroupHom.pres· (F.Q.coupling m j .snd) (λ a → f a , 0g) (λ a → g a , 0g))
    sum-boundary : ∀ j n (u v : F.Q.W m j) f g → F.dC j n (λ ts x → u ts x ⊕ v ts x) (F.addC j n f g)
      ≡ F.addC j n (F.dC j n u f) (F.dC j n v g)
    sum-boundary j zero u v tt tt = refl
    sum-boundary j (suc n) u v (f , fs) (g , gs) = ΣPathP
      (funExt (λ ts → funExt (λ x → cong ((u ts x ⊕ v ts x) ⊕_) (F.B.δ-add (f ts) (g ts) x) ∙ shuffle _ _ _ _))
      , cong (λ z → F.dC (suc j) n z (F.addC (suc j) n fs gs))
        (funExt (λ ts → funExt (couple-add f g ts)))
        ∙ sum-boundary (suc j) n (F.Q.c-step f) (F.Q.c-step g) fs gs)
  dC : AbGroupHom C C
  dC .fst = K.R.δ
  dC .snd = makeIsGroupHom (λ f g → cong (λ u → F.dC zero m u (F.addC zero m f g))
      (funExt (λ ts → funExt (λ x → sym (+IdL 0g))))
    ∙ sum-boundary zero m (λ _ _ → 0g) (λ _ _ → 0g) f g)
  degreeC : ∀ s → AbGroupHom C C
  degreeC s = K.D.selectC s zero m , makeIsGroupHom (K.D.addition s zero m)
  weightC : ∀ w → AbGroupHom C C
  weightC w = K.W.cutC w zero m , makeIsGroupHom (K.W.add-cut w zero m)
  private
    descend : (f : P .fst → P .fst) (g : AbGroupHom C C) (commutes : ∀ x → g .fst (inc .fst x) ≡ inc .fst (f x))
      → AbGroupHom P P
    descend f g commutes .fst = f
    descend f g commutes .snd = makeIsGroupHom (λ x y → N.reflect zero m (Cone.full-window m) _ _
      (sym (commutes _) ∙ cong (g .fst) (IsGroupHom.pres· (inc .snd) x y)
       ∙ IsGroupHom.pres· (g .snd) _ _ ∙ cong₂ (F.addC zero m) (commutes x) (commutes y)
       ∙ sym (IsGroupHom.pres· (inc .snd) (f x) (f y))))
  dN : AbGroupHom P P
  dN = descend K.R.∂ dC N.chain-map
  degreeN : ∀ s → AbGroupHom P P
  degreeN s = descend (K.D.selectN s zero m) (degreeC s) (K.D.inclusion s zero m)
  weightN : ∀ w → AbGroupHom P P
  weightN w = descend (K.W.cutN w zero m) (weightC w) (K.W.include-cut w zero m)
