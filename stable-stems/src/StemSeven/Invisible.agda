{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Invisible where

-- Simultaneous vanishing on S²⁸ and on the mod-two Moore space.
-- The four low lifts have this property, as do all their Steenrod words.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import StemSeven.TenTools as Tools
open import StemSeven.EleventhRestriction using (module M)

private
  module V = Support.At 26 26 (Spherical.Initial.twice 25)
  module S = Sphere.Initial 27 using (other-degree)
  open IsGroupHom

module At (X : Pointed₀) where
  H = coHomRedGr 28 ℤ/2 X
  module A = AbGroupStr (H .snd)

  Vanish : (d : ℕ) → coHomRed d ℤ/2 X → Type₀
  Vanish d x = ((f : S₊∙ 28 →∙ X) → coHomFun∙ d f x ≡ 0ₕ∙ d)
             × ((m : M.Cofiber →∙ X) → coHomFun∙ d m x ≡ 0ₕ∙ d)
  abstract
    low20 : (x : coHomRed 20 ℤ/2 X) → Vanish 20 x
    low20 x = (λ f → S.other-degree 19 (<→≢ (7 , refl)) _) ,
      (λ m → V.vanishes 18 (<→≢ (7 , refl)) (<→≢ (6 , refl)) _)
    low22 : (x : coHomRed 22 ℤ/2 X) → Vanish 22 x
    low22 x = (λ f → S.other-degree 21 (<→≢ (5 , refl)) _) ,
      (λ m → V.vanishes 20 (<→≢ (5 , refl)) (<→≢ (4 , refl)) _)
    low23 : (x : coHomRed 23 ℤ/2 X) → Vanish 23 x
    low23 x = (λ f → S.other-degree 22 (<→≢ (4 , refl)) _) ,
      (λ m → V.vanishes 21 (<→≢ (4 , refl)) (<→≢ (3 , refl)) _)
    low26 : (x : coHomRed 26 ℤ/2 X) → Vanish 26 x
    low26 x = (λ f → S.other-degree 25 (<→≢ (1 , refl)) _) ,
      (λ m → V.vanishes 24 (<→≢ (1 , refl)) (<→≢ (0 , refl)) _)

    square : (d i : ℕ) {x : coHomRed d ℤ/2 X} → Vanish d x → Vanish (d + i) (SqRed⁺ d i x)
    square d i {x} v = (λ f → step f (fst v f)) , (λ m → step m (snd v m))
      where
      step : {Y : Pointed₀} (f : Y →∙ X) → coHomFun∙ d f x ≡ 0ₕ∙ d →
           coHomFun∙ (d + i) f (SqRed⁺ d i x) ≡ 0ₕ∙ (d + i)
      step {Y} f p = SqRed⁺-natural d i f x ∙ cong (SqRed⁺ d i) p
        ∙ pres1 (SqRed⁺Hom {A = Y} d i .snd)

    zero : Vanish 28 A.0g
    zero = (λ f → pres1 (coHomHom∙ {G = ℤ/2} 28 f .snd)) ,
      (λ m → pres1 (coHomHom∙ {G = ℤ/2} 28 m .snd))
    add : {x y : fst H} → Vanish 28 x → Vanish 28 y → Vanish 28 (x A.+ y)
    add {x} {y} p q = (λ f → step f (fst p f) (fst q f)) ,
      (λ m → step m (snd p m) (snd q m))
      where
      step : {Y : Pointed₀} (f : Y →∙ X) → coHomFun∙ 28 f x ≡ 0ₕ∙ 28 →
        coHomFun∙ 28 f y ≡ 0ₕ∙ 28 → coHomFun∙ 28 f (x A.+ y) ≡ 0ₕ∙ 28
      step {Y} f a b = pres· (coHomHom∙ {G = ℤ/2} 28 f .snd) x y
        ∙ cong₂ B._+_ a b ∙ B.+IdR _
        where module B = AbGroupStr (coHomRedGr 28 ℤ/2 Y .snd)

  module With (e : fst H) where
    Either : fst H → Type₀
    Either x = Vanish 28 x ⊎ Vanish 28 (x A.+ e)
    private
      open A using (+Assoc; +Comm; +IdR) renaming (_+_ to _⊕_)
      move : (x y : fst H) → (x ⊕ e) ⊕ y ≡ (x ⊕ y) ⊕ e
      move x y = sym (+Assoc x e y) ∙ cong (x ⊕_) (+Comm e y) ∙ +Assoc x y e
    abstract
      special : Either e
      special = inr (subst (Vanish 28) (sym (Tools.RedGroup.twice X 28 e)) zero)

      closed : {x y : fst H} → Either x → Either y → Either (x ⊕ y)
      closed {x} {y} (inl p) (inl q) = inl (add p q)
      closed {x} {y} (inl p) (inr q) = inr (subst (Vanish 28) (+Assoc x y e) (add p q))
      closed {x} {y} (inr p) (inl q) = inr (subst (Vanish 28) (move x y) (add p q))
      closed {x} {y} (inr p) (inr q) = inl (subst (Vanish 28)
        (move x (y ⊕ e) ∙ cong (_⊕ e) (+Assoc x y e) ∙ sym (+Assoc (x ⊕ y) e e)
          ∙ cong ((x ⊕ y) ⊕_) (Tools.RedGroup.twice X 28 e) ∙ +IdR _) (add p q))
