{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SmashProductExtension where

open import Cubical.Foundations.Prelude hiding (Lift; lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
  using (_+ₖ_; _-ₖ_; -ₖ_; -0ₖ; rUnitₖ; lCancelₖ; rCancelₖ; assocₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SmashMapping as Smash

module At (d : ℕ) where
  private
    Z = EM∙ ℤ/2 d
    zero = pt Z
    add = _+ₖ_ {G = ℤ/2} {n = d}
    sub = _-ₖ_ {G = ℤ/2} {n = d}
    neg = -ₖ_ {G = ℤ/2} {n = d}
    subtract-zero : (x : typ Z) → sub x zero ≡ x
    subtract-zero x = cong (add x) (-0ₖ d) ∙ rUnitₖ d x

  module Along {A A′ : Pointed₀} (a : A →∙ A′) (f : typ A → typ Z) where
    Lift = Σ[ g ∈ (typ A′ → typ Z) ] ((x : typ A) → g (a .fst x) ≡ f x)
    private
      c = f (pt A)
      based : A →∙ Z
      based = (λ x → sub (f x) c) , rCancelₖ d c
      restore : (x : typ Z) → add (sub x c) c ≡ x
      restore x = sym (assocₖ d x (neg c) c) ∙ cong (add x) (lCancelₖ d c) ∙ rUnitₖ d x
      read : (u : coHomRed d ℤ/2 A′) → coHomFun∙ d a u ≡ ST.∣ based ∣₂ → PT.∥ Lift ∥₁
      read = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁) λ g e →
        PT.map (λ eq → (λ x′ → add (g .fst x′) c) ,
          (λ x → cong (λ k → add (k .fst x) c) eq ∙ restore (f x)))
          (Iso.fun ST.PathIdTrunc₀Iso e)
    abstract
      lift : isSurjective (coHomHom∙ {G = ℤ/2} d a) → PT.∥ Lift ∥₁
      lift onto = PT.rec PT.squash₁ (λ { (v , e) → read v e }) (onto ST.∣ based ∣₂)

  module Product {A A′ B B′ : Pointed₀} (a : A →∙ A′) (b : B →∙ B′)
    (u : A ⋀∙ B →∙ Z) (h : typ A′ → typ B′ → typ Z)
    (agrees : (x : typ A) (y : typ B) → h (a .fst x) (b .fst y) ≡ u .fst (inr (x , y))) where
    private
      row : typ A′ → typ B′ → typ Z
      row x y = sub (h x y) (h x (pt B′))
      centered : A′ →∙ (B′ →∙ Z ∙)
      centered .fst x .fst y = sub (row x y) (row (pt A′) y)
      centered .fst x .snd = cong₂ sub (rCancelₖ d (h x (pt B′))) (rCancelₖ d (h (pt A′) (pt B′)))
        ∙ rCancelₖ d zero
      centered .snd = →∙Homogeneous≡ (isHomogeneousEM d) (funExt λ y → rCancelₖ d (row (pt A′) y))
      axis-y : (x : typ A) → h (a .fst x) (pt B′) ≡ zero
      axis-y x = cong (h (a .fst x)) (sym (b .snd)) ∙ agrees x (pt B)
        ∙ cong (u .fst) (sym (push (inl x))) ∙ u .snd
      axis-x : (y : typ B) → h (pt A′) (b .fst y) ≡ zero
      axis-x y = cong (λ x → h x (b .fst y)) (sym (a .snd)) ∙ agrees (pt A) y
        ∙ cong (u .fst) (sym (push (inr y))) ∙ u .snd
      origin : h (pt A′) (pt B′) ≡ zero
      origin = cong (h (pt A′)) (sym (b .snd)) ∙ axis-x (pt B)
    extension : A′ ⋀∙ B′ →∙ Z
    extension = Smash.uncurry centered
    abstract
      restricts : extension ∘∙ (a ⋀→∙ b) ≡ u
      restricts = ⋀→∙Homogeneous≡ (isHomogeneousEM d) λ x y →
        cong₂ sub (cong₂ sub (agrees x y) (axis-y x)) (cong₂ sub (axis-x y) origin)
        ∙ cong₂ sub (subtract-zero _) (rCancelₖ d zero) ∙ subtract-zero _
