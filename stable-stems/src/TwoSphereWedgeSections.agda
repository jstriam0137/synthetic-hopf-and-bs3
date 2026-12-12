{-# OPTIONS --safe --cubical --guardedness #-}
module TwoSphereWedgeSections where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Wedge.Base using (_⋁_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedPathP)

private
  sphere-fill : (F : S₊ 2 → Type₀) → ((x : S₊ 2) → isConnected 3 (F x))
    → (a : F north) → T.∥ Σ[ f ∈ ((x : S₊ 2) → F x) ] (f north ≡ a) ∥₁
  sphere-fill F conn a = T.map assemble (Iso.inv propTruncTrunc1Iso (fst conn-square))
    where
    b = subst F (merid base) a
    meridians : S¹ → Type₀
    meridians x = PathP (λ i → F (merid x i)) a b
    c : meridians base
    c = subst-filler F (merid base) a
    square = PathP (λ i → meridians (loop i)) c c
    conn-square : isConnected 1 square
    conn-square = isConnectedPathP 1 (isConnectedPathP 2 (conn south) a b) c c
    assemble : square → Σ[ f ∈ ((x : S₊ 2) → F x) ] (f north ≡ a)
    assemble p = f , refl
      where
      path : (x : S¹) → meridians x
      path base = c
      path (loop i) = p i
      f : (x : S₊ 2) → F x
      f north = a
      f south = b
      f (merid x i) = path x i

wedge-sections : (F : S₊∙ 2 ⋁ S₊∙ 2 → Type₀)
  → ((w : _) → isConnected 3 (F w)) → T.∥ ((w : _) → F w) ∥₁
wedge-sections F conn = T.rec T.squash₁ start
  (Iso.inv propTruncTrunc1Iso (fst (isConnectedSubtr 1 2 (conn (P.inl north)))))
  where
  start : F (P.inl north) → T.∥ ((w : _) → F w) ∥₁
  start a = T.map2 glue
    (sphere-fill (λ x → F (P.inl x)) (λ x → conn (P.inl x)) a)
    (sphere-fill (λ x → F (P.inr x)) (λ x → conn (P.inr x)) b)
    where
    b = subst F (P.push tt) a
    glue : Σ[ f ∈ ((x : S₊ 2) → F (P.inl x)) ] (f north ≡ a) →
           Σ[ g ∈ ((x : S₊ 2) → F (P.inr x)) ] (g north ≡ b) →
           (w : _) → F w
    glue (f , _) (g , _) (P.inl x) = f x
    glue (f , _) (g , _) (P.inr x) = g x
    glue (f , p) (g , q) (P.push tt i) =
      toPathP {A = λ j → F (P.push tt j)} {x = f north} {y = g north} (cong (subst F (P.push tt)) p ∙ sym q) i
