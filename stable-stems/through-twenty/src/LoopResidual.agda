{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopResidual where

-- A map B → Y vanishing on A factors on homotopy groups through
-- the connecting map of A → B. The factor is a single pointed map
-- on the fibre, hence compatible with precomposition in every degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; isHomogeneousProd; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; assoc)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; module Square)
import AdditiveAdjunction
open ST using (∣_∣₂)
open IsGroupHom

module _ {X Y Z : Pointed₀} where
  abstract
    post : (n : ℕ) (g : Y →∙ Z) (f : X →∙ Y) (x : π' (suc n) X) →
      fst (π'∘∙Hom n (g ∘∙ f)) x ≡ fst (π'∘∙Hom n g) (fst (π'∘∙Hom n f) x)
    post n g f = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (∘∙-assoc g f u)

module _ {Y Z : Pointed₀} where
  abstract
    natural : (n : ℕ) (g : Y →∙ Z) (x : π' (suc (suc n)) Y) →
      Iso.fun (fst (AdditiveAdjunction.On.At.adj Z n)) (fst (π'∘∙Hom (suc n) g) x) ≡
      fst (π'∘∙Hom n (Ω→ g)) (Iso.fun (fst (AdditiveAdjunction.On.At.adj Y n)) x)
    natural n g = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ t → Ω→∘ g u (fst (toSuspPointed (S₊∙ (suc n))) t)))

module Over {A B Y : Pointed₀} (f : A →∙ B) (g : B →∙ Y) (q : g ∘∙ f ≡ const∙ _ _) where
  private
    module S = Square f (const∙ A Y) (idfun∙ A) g (q ∙ sym (∘∙-idʳ (const∙ A Y)))

  factor : fiber∙ f →∙ Ω Y
  factor = (λ x → snd (fst S.on-fiber x)) , cong snd (snd S.on-fiber)

  abstract
    commutes : factor ∘∙ boundary f ≡ Ω→ g
    commutes = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
      cong snd (S.boundary-point x) ∙ sym (lUnit _))

    through : (n : ℕ) (x : π' (suc (suc n)) B) →
      Iso.fun (fst (AdditiveAdjunction.On.At.adj Y n)) (fst (π'∘∙Hom (suc n) g) x) ≡
      fst (π'∘∙Hom n factor) (fst (π'∘∙Hom n (boundary f))
        (Iso.fun (fst (AdditiveAdjunction.On.At.adj B n)) x))
    through n x = natural n g x
      ∙ cong (λ z → fst (π'∘∙Hom n z) (Iso.fun (fst (AdditiveAdjunction.On.At.adj B n)) x)) (sym commutes)
      ∙ post n factor (boundary f) _

module Product (Y : Pointed₀) (n : ℕ) where
  private
    L = Ω Y
    P : Pointed₀
    P = (typ L × typ L) , (refl , refl)
    μ : P →∙ L
    μ = (λ x → fst x ∙ snd x) , sym (rUnit refl)
    D = S₊∙ (suc n)
    H = π'Gr n L
    K = π'Gr n P
    module H = GroupStr (snd H)
    module K = GroupStr (snd K)
    p = π'∘∙Hom {A = P} {B = L} n (fst , refl)
    q = π'∘∙Hom {A = P} {B = L} n (snd , refl)
    m = π'∘∙Hom n μ

    pair : fst H → fst H → fst K
    pair = ST.rec2 K.is-set λ f g →
      ∣ (λ x → fst f x , fst g x) , (λ i → snd f i , snd g i) ∣₂

    abstract
      recover : (y : fst K) → pair (fst p y) (fst q y) ≡ y
      recover = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousProd (isHomogeneousPath _ _) (isHomogeneousPath _ _)) refl)

      law : (f g h : D →∙ L) → ((t : typ D) → fst h t ≡ fst f t ∙ fst g t) →
        ∣ h ∣₂ ≡ ∣ f ∣₂ H.· ∣ g ∣₂
      law f g h s = same {v = μ ∘∙ ((λ t → fst f t , fst g t) , (λ i → snd f i , snd g i))} (funExt s)
        ∙ cong (fst m) (sym decompose) ∙ pres· (snd m) a b ∙ cong₂ H._·_ left right
        where
        x y : fst H
        x = ∣ f ∣₂
        y = ∣ g ∣₂
        a : fst K
        a = ∣ (λ t → fst f t , refl) , (λ i → snd f i , refl) ∣₂
        b : fst K
        b = ∣ (λ t → refl , fst g t) , (λ i → refl , snd g i) ∣₂
        same : {u v : D →∙ L} → fst u ≡ fst v → ∣ u ∣₂ ≡ ∣ v ∣₂
        same e = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) e)
        left : fst m a ≡ x
        left = same (funExt λ t → sym (rUnit (fst f t)))
        right : fst m b ≡ y
        right = same (funExt λ t → sym (lUnit (fst g t)))
        decompose : a K.· b ≡ pair x y
        decompose = sym (recover _) ∙ cong₂ pair
          (pres· (snd p) a b ∙ cong₂ H._·_ (same refl) (same refl) ∙ H.·IdR x)
          (pres· (snd q) a b ∙ cong₂ H._·_ (same refl) (same refl) ∙ H.·IdL y)

  abstract
    sum : {X : Pointed₀} (f g h : X →∙ L) → ((t : typ X) → fst h t ≡ fst f t ∙ fst g t) →
      (x : π' (suc n) X) → fst (π'∘∙Hom n h) x ≡ fst (π'∘∙Hom n f) x H.· fst (π'∘∙Hom n g) x
    sum f g h r = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      law (f ∘∙ u) (g ∘∙ u) (h ∘∙ u) λ t → r (fst u t)

module _ {X Y : Pointed₀} where
  plus : (f g : X →∙ Ω Y) → X →∙ Ω Y
  plus f g = (λ x → fst f x ∙ fst g x) , cong₂ _∙_ (snd f) (snd g) ∙ sym (rUnit refl)

  minus : (f g : X →∙ Ω Y) → X →∙ Ω Y
  minus f g = (λ x → fst f x ∙ sym (fst g x)) , cong₂ _∙_ (snd f) (cong sym (snd g)) ∙ sym (rUnit refl)

  abstract
    add : (n : ℕ) (f g : X →∙ Ω Y) (x : π' (suc n) X) →
      let h : (X →∙ Ω Y) → π' (suc n) (Ω Y)
          h k = fst (π'∘∙Hom n k) x
      in h (plus f g) ≡ GroupStr._·_ (snd (π'Gr n (Ω Y))) (h f) (h g)
    add n f g = Product.sum Y n f g (plus f g) (λ _ → refl)

    difference : (n : ℕ) (f g : X →∙ Ω Y) (x : π' (suc n) X) →
      let h : (X →∙ Ω Y) → π' (suc n) (Ω Y)
          h k = fst (π'∘∙Hom n k) x
      in h f ≡ GroupStr._·_ (snd (π'Gr n (Ω Y))) (h (minus f g)) (h g)
    difference n f g = Product.sum Y n (minus f g) g f (λ x →
      rUnit _ ∙ cong (fst f x ∙_) (sym (Cubical.Foundations.GroupoidLaws.lCancel _)) ∙ assoc _ _ _)
