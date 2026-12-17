{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedWord where

-- The pinch on a suspension as a natural transformation. Its
-- composition law includes the compatibility with a chosen zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun; UnitIsoSuspUnit)
open import WordCoherence

private
  variable
    X Y Z : Type₀

  -- A composite of squares and the pointwise composite of slices.
  abstract
    slices : {x y : Y} {p q r : x ≡ y} (a : p ≡ q) (b : q ≡ r) →
      PathP (λ i → (λ j → (a ∙ b) j i) ≡ (λ j → a j i) ∙ (λ j → b j i))
        (rUnit refl) (rUnit refl)
    slices {x = x} {y} {p} a b i t j =
      hcomp (λ k → λ { (t = i0) → compPath-filler a b k j i
                     ; (t = i1) → compPath-filler (λ j → a j i) (λ j → b j i) k j
                     ; (i = i0) → compPath-filler (refl {x = x}) refl (k ∧ t) j
                     ; (i = i1) → compPath-filler (refl {x = y}) refl (k ∧ t) j
                     ; (j = i0) → p i
                     ; (j = i1) → b k i }) (a j i)

D : X → Susp X → Susp X
D x north = north
D x south = north
D x (merid z i) = W (merid z) (merid x) i

N : (x : X) (f : X → Y) (z : Susp X) → suspFun f (D x z) ≡ D (f x) (suspFun f z)
N x f north = refl
N x f south = refl
N x f (merid z i) j = actW (suspFun f) (merid z) (merid x) j i

module Duo {X Y Z : Type₀} (x : X) (f : Y → Z) (g : X → Y) where
  private
    F = suspFun f
    G = suspFun g
    U = F ∘ G

  N₂ : (z : Susp X) → U (D x z) ≡ D (f (g x)) (U z)
  N₂ z = cong F (N x g z) ∙ N (g x) f (G z)

  strict : (z : Susp X) → U (D x z) ≡ D (f (g x)) (U z)
  strict north = refl
  strict south = refl
  strict (merid z i) j = actW U (merid z) (merid x) j i

  private
    step : (z : Susp X) → U (D x z) ≡ D (f (g x)) (U z)
    step north = refl
    step south = refl
    step (merid z i) j =
      ((λ k l → F (actW G (merid z) (merid x) k l))
       ∙ actW F (merid (g z)) (merid (g x))) j i

    first : (z : Susp X) → strict z ≡ step z
    first north = refl
    first south = refl
    first (merid z i) t j = chainW G F (merid z) (merid x) t j i

    last : (z : Susp X) → step z ≡ N₂ z
    last north = rUnit refl
    last south = rUnit refl
    last (merid z i) = slices (λ k l → F (actW G (merid z) (merid x) k l))
      (actW F (merid (g z)) (merid (g x))) i

  abstract
    chain : (z : Susp X) → strict z ≡ N₂ z
    chain z = first z ∙ last z

private
  Section : {X Y : Type₀} → (x : X) (y : Y) → Type₀
  Section {X} {Y} x y = Σ[ u ∈ (Susp∙ X →∙ Susp∙ Y) ]
    ((z : Susp X) → fst u (D x z) ≡ D y (fst u z))

  lifted : (x : X) (a : X → Y) → Section x (a x)
  lifted x a = (suspFun a , refl) , N x a

  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Susp.Base using (suspFun∙)

  abstract
    vary : (x : X) (a : X → Y)
      (p : _≡_ {A = (X , x) →∙ (Y , a x)} (a , refl) (const∙ _ _)) →
      lifted x a ≡ lifted x (λ _ → a x)
    vary {X} {Y} x a p = ΣPathP
      ((λ i → suspFun∙ (fst (p i))) , λ i z j →
       hcomp (λ k → λ { (i = i0) → N x a z j
                      ; (i = i1) → N x (λ _ → a x) z j
                      ; (j = i0) → suspFun (fst (p i)) (D x z)
                      ; (j = i1) → D (snd (p i) k) (suspFun (fst (p i)) z) })
         (N x (fst (p i)) z j))

  module Rectify {X Y Z : Type₀} (x : X) (f : Y → Z) (g : X → Y) where
    open Duo x f g
    U = suspFun f ∘ suspFun g
    y = f (g x)
    start : Section x y
    start = (U , refl) , N₂

    η : (z : Susp X) → U z ≡ suspFun (f ∘ g) z
    η north = refl
    η south = refl
    η (merid z i) = refl

    square : (z : Susp X) →
      Square (strict z) (N x (f ∘ g) z) (η (D x z)) (cong (D y) (η z))
    square north i = refl
    square south i = refl
    square (merid z t) i j = actW (λ u → η u i) (merid z) (merid x) j t

    abstract
      path : start ≡ lifted x (f ∘ g)
      path = ΣPathP (refl , sym (funExt chain)) ∙
        ΣPathP (ΣPathP (funExt η , refl) , λ i z → square z i)

  -- Any factorization through the suspension of a point can be
  -- contracted compatibly with the pinch.
  Collapse : {X Y : Type₀} {x : X} {y : Y} → Section x y → Type₀
  Collapse {x = x} {y} (u , n) = Σ[ p ∈ u ≡ const∙ _ _ ]
    ((z : Susp _) → n z ∙ cong (D y) (λ i → fst (p i) z)
      ≡ (λ i → fst (p i) (D x z)))

  module Cone {X Y : Type₀} (x : X) (y : Y) where
    e : Unit → Y
    e _ = y
    k : X → Unit
    k _ = tt
    E = suspFun e
    K = suspFun k
    module R = Rectify x e k
    open Duo x e k

    c : (z : Susp Unit) → z ≡ north
    c z = sym (Iso.sec UnitIsoSuspUnit z)

    p : (E ∘ K , refl) ≡ const∙ (Susp∙ X) (Susp∙ Y)
    p = ΣPathP (funExt (λ z → cong E (c (K z))) , refl)

    abstract
      square : (z : Susp Unit) →
        N tt e z ∙ cong (D y) (cong E (c z)) ≡ cong E (cong (D tt) (c z))
      square z = sym (Square→compPath (λ i → N tt e (c z i)))
        ∙ sym (rUnit _)

      edge : (z : Susp X) → N₂ z ∙ cong (D y) (cong E (c (K z))) ≡ cong E (c (K (D x z)))
      edge z = sym (assoc _ _ _)
        ∙ cong (cong E (N x k z) ∙_) (square (K z))
        ∙ sym (cong-∙ E (N x k z) (cong (D tt) (c (K z))))
        ∙ cong (cong E) (isProp→isSet (isContr→isProp (north , Iso.sec UnitIsoSuspUnit)) _ _ (N x k z ∙ cong (D tt) (c (K z))) (c (K (D x z))))

      collapse : Collapse (lifted x (λ _ → y))
      collapse = subst Collapse R.path (p , edge)

module Null {X Y Z : Type₀} (x : X) (f : Y → Z) (g : X → Y)
  (p : _≡_ {A = (X , x) →∙ (Z , f (g x))} (f ∘ g , refl) (const∙ _ _)) where
  private
    module R = Rectify x f g
    U = suspFun f ∘ suspFun g
    y = f (g x)

    abstract
      compatible : Collapse R.start
      compatible = subst Collapse (sym (R.path ∙ vary x (f ∘ g) p)) (Cone.collapse x y)

  path : (U , refl) ≡ const∙ (Susp∙ X) (Susp∙ Z)
  path = fst compatible

  P : (z : Susp X) → U z ≡ north
  P z i = fst (path i) z

  abstract
    square : (z : Susp X) → Duo.N₂ x f g z ∙ cong (D y) (P z) ≡ P (D x z)
    square = snd compatible
