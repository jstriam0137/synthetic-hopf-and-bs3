{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.BoundedPost10 where

-- The constructions use coefficient maps only through observation rank 9.
-- Projection clauses retain their literal coefficient and path actions.
-- Only the consumed rank-9 restriction certificate is exported here.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
import Hopf.Cochains.BoundedCochains as Core

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) where

  open Core.Construction Cell proper inclusive weaken rank

  post0 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain0 U X → Cochain0 U Y
  post0 U f s = tt*
  post1 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain1 U X → Cochain1 U Y
  lower1 (post1 U f s) = post0 U f (lower1 s)
  fst (layer1 (post1 U f s) p r u) = f (fst (layer1 s p r u))
  snd (layer1 (post1 U f s) p r u) i = post0 (Below p) f (snd (layer1 s p r u) i)

  post2 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain2 U X → Cochain2 U Y
  lower2 (post2 U f s) = post1 U f (lower2 s)
  fst (layer2 (post2 U f s) p r u) = f (fst (layer2 s p r u))
  snd (layer2 (post2 U f s) p r u) i = post1 (Below p) f (snd (layer2 s p r u) i)

  post3 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain3 U X → Cochain3 U Y
  lower3 (post3 U f s) = post2 U f (lower3 s)
  fst (layer3 (post3 U f s) p r u) = f (fst (layer3 s p r u))
  snd (layer3 (post3 U f s) p r u) i = post2 (Below p) f (snd (layer3 s p r u) i)

  post4 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain4 U X → Cochain4 U Y
  lower4 (post4 U f s) = post3 U f (lower4 s)
  fst (layer4 (post4 U f s) p r u) = f (fst (layer4 s p r u))
  snd (layer4 (post4 U f s) p r u) i = post3 (Below p) f (snd (layer4 s p r u) i)

  post5 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain5 U X → Cochain5 U Y
  lower5 (post5 U f s) = post4 U f (lower5 s)
  fst (layer5 (post5 U f s) p r u) = f (fst (layer5 s p r u))
  snd (layer5 (post5 U f s) p r u) i = post4 (Below p) f (snd (layer5 s p r u) i)

  post6 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain6 U X → Cochain6 U Y
  lower6 (post6 U f s) = post5 U f (lower6 s)
  fst (layer6 (post6 U f s) p r u) = f (fst (layer6 s p r u))
  snd (layer6 (post6 U f s) p r u) i = post5 (Below p) f (snd (layer6 s p r u) i)

  post7 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain7 U X → Cochain7 U Y
  lower7 (post7 U f s) = post6 U f (lower7 s)
  fst (layer7 (post7 U f s) p r u) = f (fst (layer7 s p r u))
  snd (layer7 (post7 U f s) p r u) i = post6 (Below p) f (snd (layer7 s p r u) i)

  post8 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain8 U X → Cochain8 U Y
  lower8 (post8 U f s) = post7 U f (lower8 s)
  fst (layer8 (post8 U f s) p r u) = f (fst (layer8 s p r u))
  snd (layer8 (post8 U f s) p r u) i = post7 (Below p) f (snd (layer8 s p r u) i)

  post9 : {X Y : Type ℓ} (U : Region) → (X → Y) → Cochain9 U X → Cochain9 U Y
  lower9 (post9 U f s) = post8 U f (lower9 s)
  fst (layer9 (post9 U f s) p r u) = f (fst (layer9 s p r u))
  snd (layer9 (post9 U f s) p r u) i = post8 (Below p) f (snd (layer9 s p r u) i)
  post-restrict9 : {X Y : Type ℓ} {U V : Region}
    (j : (q : Cell) → U q → V q) (f : X → Y) (s : Cochain9 V X) →
    res9 j (post9 V f s) ≡ post9 U f (res9 j s)
  post-restrict9 j f s = refl
