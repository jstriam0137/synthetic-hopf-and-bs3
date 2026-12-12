{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CrossEffect where

-- Additivity for maps K(ℤ,3) → K(A,7), and vanishing of a third
-- difference on K(ℤ,4) with values in K(A,8).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
import Cubical.Foundations.Path
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; rUnitₖ; lUnitₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.JamesDimension using (section-connectivity)

module Three (T : Pointed₀) (conn : isConnected 8 (typ (Ω T))) (level : isOfHLevel 9 (typ (Ω T))) where
  private
    X = coHomK 3
    K = coHomK-ptd 3
    o = 0ₖ 3
    L = typ (Ω T)
    module ExtendAxis (A : Pointed₀) (a : isConnected 4 (typ A))
      (f g : X → typ A → L) (axis : (x : X) → f x (pt A) ≡ g x (pt A)) where
      private
        F G : X → A →∙ Ω T
        F x = (λ y → f x y ∙ sym (g x (pt A))) ,
          cong (_∙ sym (g x (pt A))) (axis x) ∙ Cubical.Foundations.GroupoidLaws.rCancel _
        G x = (λ y → g x y ∙ sym (g x (pt A))) , Cubical.Foundations.GroupoidLaws.rCancel _
        trunc : isOfHLevel 6 (A →∙ Ω T)
        trunc = isConnected→∙ {A = A} {B = Ω T} 4 5 a level

      abstract
        enlarge : ((x : S₊ 3) (y : typ A) → f Tr.∣ x ∣ₕ y ≡ g Tr.∣ x ∣ₕ y) →
          (x : X) (y : typ A) → f x y ≡ g x y
        enlarge small x y = sym (Cubical.Foundations.Path.compPathr-cancel (g x (pt A)) (f x y))
          ∙ cong (λ h → fst h y ∙ g x (pt A)) (eq x)
          ∙ Cubical.Foundations.Path.compPathr-cancel (g x (pt A)) (g x y)
          where
          eq : (t : X) → F t ≡ G t
          eq = Tr.elim (λ _ → isOfHLevelPath' 5 trunc _ _) λ t →
            →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z →
              cong (_∙ sym (g Tr.∣ t ∣ₕ (pt A))) (small t z))

  abstract
    additive : (u : K →∙ Ω T) → PT.∥ ((x y : X) → fst u (x +ₖ y) ≡ fst u x ∙ fst u y) ∥₁
    additive u = PT.map (λ h → Left.enlarge (λ x y → Right.enlarge (λ b a → h a b) y x))
      (Dim.sphere 3 (λ x → (y : S₊ 3) → F Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ ≡ G Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ)
        (λ x → section-connectivity 3 (Dim.sphere 3) 4
          (λ y → F Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ ≡ G Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ)
          (λ y → isConnectedPath 7 conn _ _)))
      where
      F G : X → X → L
      F x y = fst u (x +ₖ y)
      G x y = fst u x ∙ fst u y
      module Left = ExtendAxis K (isConnectedKn 2) F G (λ x → cong (fst u) (rUnitₖ 3 x)
        ∙ rUnit (fst u x) ∙ cong (fst u x ∙_) (sym (snd u)))
      module Right = ExtendAxis (S₊∙ 3) (sphereConnected 3)
        (λ y x → F Tr.∣ x ∣ₕ y) (λ y x → G Tr.∣ x ∣ₕ y) (λ y → cong (fst u) (lUnitₖ 3 y)
        ∙ lUnit (fst u y) ∙ cong (_∙ fst u y) (sym (snd u)))

module Four (T : Pointed₀) (conn : isConnected 9 (typ (Ω T))) (level : isOfHLevel 10 (typ (Ω T))) where
  private
    X = coHomK 4
    K = coHomK-ptd 4
    o = 0ₖ 4
    L = typ (Ω T)
    map-set : isSet (Ω T →∙ Ω T)
    map-set = isConnected→∙ {A = Ω T} {B = Ω T} 9 1 conn level

    mul : L → (Ω T →∙ Ω T)
    mul p = (λ q → p ∙ q ∙ sym p) ,
      cong (p ∙_) (sym (lUnit (sym p))) ∙ Cubical.Foundations.GroupoidLaws.rCancel p

    small : isOfHLevel 6 (K →∙ Ω T)
    small = isConnected→∙ {A = K} {B = Ω T} 5 5 (isConnectedKn 3) level

    tiny : isSet (K →∙ (K →∙ Ω T ∙))
    tiny = isConnected→∙ {A = K} {B = (K →∙ Ω T ∙)} 5 1 (isConnectedKn 3) small

  abstract
    commute : (p q : L) → p ∙ q ≡ q ∙ p
    commute p q = sym (Cubical.Foundations.Path.compPathr-cancel p (p ∙ q))
      ∙ cong (_∙ p) (sym (Cubical.Foundations.GroupoidLaws.assoc p q (sym p))
        ∙ cong (λ h → fst h q) eq ∙ sym (lUnit (q ∙ refl)) ∙ sym (rUnit q))
      where
      eq : mul p ≡ mul refl
      eq = Tr.rec (map-set _ _) (cong mul)
        (fst (isConnectedSubtr 1 7 (isConnectedPath 8 conn p refl)))

  module Vanish (h : X → X → X → L)
    (first : (y z : X) → h o y z ≡ refl)
    (second : (x z : X) → h x o z ≡ refl)
    (third : (x y : X) → h x y o ≡ refl) where
    private
      A : X → K →∙ (K →∙ Ω T ∙)
      A x = (λ y → h x y , third x y) ,
        →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (second x))

    abstract
      zero : (x y z : X) → h x y z ≡ refl
      zero x y z = cong (λ a → fst (fst a y) z) eq ∙ first y z
        where
        eq : A x ≡ A o
        eq = Tr.rec (tiny _ _) (cong A)
          (fst (isConnectedSubtr 1 3 (isConnectedPath 4 (isConnectedKn 3) x o)))
