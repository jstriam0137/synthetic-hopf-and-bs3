{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangPaths where

-- Pick components of paths, never representatives of those components.
-- Source suspension converts precomposition into a homomorphism,
-- allowing either endpoint to be translated to the constant map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; ∙Π; -Π; ∙Π-lCancel; ∙Π-lUnit;
  ∙Π-rUnit; ∙Π-assoc; ∙Π-rCancel)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isSurjective)
import CubicNullComponents as Comp
import HigherStems.TodaNullVariation as V
import PointedShuffle
import PostNull

module Equal {n : ℕ} (X : Pointed₀)
  (zero : isContr (fst (π'Gr (suc n) X))) where
  S = S₊∙ (suc n)
  abstract
    choose : (f g : S →∙ X) → ∣ f ∣₂ ≡ ∣ g ∣₂ → ∥ f ≡ g ∥₂
    choose f g p = ST.map translate
      (Comp.Unique.canonical {A = S} {D = X} zero (∙Π (-Π g) f)
        (cong (ST.map (∙Π (-Π g))) p ∙ cong ∣_∣₂ (∙Π-lCancel g)))
      where
      translate : ∙Π (-Π g) f ≡ const∙ _ _ → f ≡ g
      translate q = sym (∙Π-assoc g (-Π g) f ∙ cong (λ z → ∙Π z f) (∙Π-rCancel g)
        ∙ ∙Π-lUnit f) ∙ cong (∙Π g) q ∙ ∙Π-rUnit g

module Pull {m n : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc n)) (X : Pointed₀)
  (kills : (u : S₊∙ (suc (suc (suc n))) →∙ X) →
    ∣ u ∘∙ suspFun∙ (fst (suspFun∙ (fst β))) ∣₂ ≡ 1π' (suc (suc (suc m)))) where
  S = S₊∙ (suc (suc n))
  d = suspFun∙ (fst β)
  private
    module A = PointedShuffle.Pull β X
    abstract
      move : (f : S →∙ X) → A.pre f ≡ f ∘∙ d
      move f = ΣPathP (refl , lUnit (snd f))

      pair : (f g : S →∙ X) → ∙Π (f ∘∙ d) (g ∘∙ d) ≡ ∙Π f g ∘∙ d
      pair f g = sym (cong₂ ∙Π (move f) (move g)) ∙ sym (A.pre-product f g) ∙ move (∙Π f g)

      translate : (f g : S →∙ X) → ∙Π (-Π g) f ∘∙ d ≡ const∙ _ _ → f ∘∙ d ≡ g ∘∙ d
      translate f g p = sym (∙Π-assoc a b c ∙ cong (λ z → ∙Π z c)
          (pair g (-Π g) ∙ cong (_∘∙ d) (∙Π-rCancel g)
          ∙ ΣPathP (refl , sym (rUnit refl))) ∙ ∙Π-lUnit c)
        ∙ cong (∙Π a) (pair (-Π g) f ∙ p) ∙ ∙Π-rUnit a
        where
        a b c : S₊∙ (suc (suc m)) →∙ X
        a = g ∘∙ d
        b = -Π g ∘∙ d
        c = f ∘∙ d

  abstract
    choose : (f g : S →∙ X) → ∣ f ∣₂ ≡ ∣ g ∣₂ → ∥ f ∘∙ d ≡ g ∘∙ d ∥₂
    choose f g p = ST.map (translate f g) (Comp.On.At.choose {D = X} d kills
      (∙Π (-Π g) f) (cong (ST.map (∙Π (-Π g))) p ∙ cong ∣_∣₂ (∙Π-lCancel g)))

module Reflect {n : ℕ} {Y Z : Pointed₀} (f : Y →∙ Z)
  (injective : isInjective (π'∘∙Hom (suc n) f))
  (surj : isSurjective (π'∘∙Hom (suc n) f)) (u : S₊∙ (suc n) →∙ Y) where
  module A = PostNull.On f u
  module W = V.Adjunct (S₊∙ (suc n)) Y

  private
    abstract
      same : (p q : A.Null) → A.send p ≡ A.send q → ∣ p ∣₂ ≡ ∣ q ∣₂
      same p q h = T.rec (ST.squash₂ _ _) (λ e → cong ∣_∣₂
        (rUnit p ∙ cong (p ∙_) (sym (cong sym e)) ∙ back)) (W.null-loop r (injective _ test))
        where
        open import Cubical.Foundations.GroupoidLaws using (assoc; rCancel; symDistr)
        r : A.Loop
        r = sym (sym p ∙ q)
        back : p ∙ sym r ≡ q
        back = assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)
        test : fst (π'∘∙Hom (suc n) f) ∣ W.map r ∣₂ ≡ 1π' (suc (suc n))
        test = transport (A.preserves p r) (cong A.send back ∙ sym h)

  choose : ∣ u ∣₂ ≡ 1π' (suc n) → A.Target → ∥ A.Null ∥₂
  choose h v = T.rec→Set ST.squash₂ (λ z → ∣ fst z ∣₂)
    (λ x y → same (fst x) (fst y) (snd x ∙ sym (snd y)))
    (A.onto surj (Iso.fun ST.PathIdTrunc₀Iso h) v)
