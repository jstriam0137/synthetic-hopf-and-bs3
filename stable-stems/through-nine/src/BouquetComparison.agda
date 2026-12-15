{-# OPTIONS --safe --cubical --guardedness #-}
module BouquetComparison where

-- Represent the comparison by a single map of bouquets, independent
-- of the coefficient group. The two index types are ΩS³ and ΩS⁵ × S².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Bouquet.Base
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Functions.Embedding
open import JamesRestriction using (U; V; module Extend)

-- The pointed eliminator is an equivalence even with a non-discrete
-- indexing type. Double composition keeps the basepoint path explicit.
pack : {X : Type₀} {Z : Pointed₀} → (X → typ (Ω Z)) → Bouquet∙ X →∙ Z
fst (pack {Z = Z} t) base = pt Z
fst (pack t) (loop x i) = t x i
snd (pack t) = refl

packing : {X : Type₀} {Z : Pointed₀} → isEquiv (pack {X} {Z})
packing {X} {Z} = isoToIsEquiv (iso pack unpack recover forget)
  where
  unpack : (Bouquet∙ X →∙ Z) → X → typ (Ω Z)
  unpack (g , p) x = sym p ∙∙ cong g (loop x) ∙∙ p
  recover : (f : Bouquet∙ X →∙ Z) → pack (unpack f) ≡ f
  fst (recover (g , p) i) base = p (~ i)
  fst (recover (g , p) i) (loop x j) = doubleCompPath-filler (sym p) (cong g (loop x)) p (~ i) j
  snd (recover (g , p) i) j = p (~ i ∨ j)
  forget : (t : X → typ (Ω Z)) → unpack (pack t) ≡ t
  forget t i x = doubleCompPath-filler refl (t x) refl (~ i)

I₂ = V × S₊ 2

letter : V → S₊ 3 → Bouquet I₂
letter v north = base
letter v south = base
letter v (merid x i) = loop (v , x) i

-- A loop on the bottom S² accounts for the unbased value of a section.
word : (U → V) → U → Path (Bouquet I₂) base base
word h w = cong (letter (h w)) w ∙ loop (h w , north)

map : (U → V) → Bouquet U → Bouquet I₂
map h = fst (pack {Z = Bouquet∙ I₂} (word h))

module On (A : AbGroup ℓ-zero) (n : ℕ) (h : U → V) where
  module E = Extend A n
  Z = EM∙ A (suc n)
  e = Iso-EM-ΩEM+1 {G = A} n
  input : (V → S₊ 2 → E.Y) → Bouquet∙ I₂ →∙ Z
  input t = pack (λ a → Iso.fun e (t (fst a) (snd a)))
  output : (U → E.Y) → Bouquet∙ U →∙ Z
  output t = pack (λ w → Iso.fun e (t w))
  pre : (Bouquet∙ I₂ →∙ Z) → Bouquet∙ U →∙ Z
  pre (g , p) = (λ x → g (map h x)) , p

  private
    read-path : (t : V → S₊ 2 → E.Y) (v : V) →
      (λ a → fst (input t) (letter v a)) ≡ E.read (t v)
    read-path t v = funExt λ { north → refl ; south → refl ; (merid x i) → refl }

    natural : (t : V → S₊ 2 → E.Y) (w : U) →
      cong (fst (input t)) (word h w) ≡ Iso.fun e (E.compare h t w)
    natural t w = cong-∙ (fst (input t)) (cong (letter (h w)) w) (loop (h w , north))
      ∙ cong (_∙ Iso.fun e (t (h w) north)) (cong (λ g → cong g w) (read-path t (h w)))
      ∙ sym (Iso.sec e _)

  square : (t : V → S₊ 2 → E.Y) → pre (input t) ≡ output (E.compare h t)
  fst (square t i) base = pt Z
  fst (square t i) (loop w j) = natural t w i j
  snd (square t i) = refl

  inputs : isEquiv input
  inputs = snd (compEquiv (isoToEquiv transform) (pack , packing))
    where
    transform : Iso (V → S₊ 2 → E.Y) (I₂ → typ (Ω Z))
    Iso.fun transform t x = Iso.fun e (t (fst x) (snd x))
    Iso.inv transform g v x = Iso.inv e (g (v , x))
    Iso.sec transform g = funExt λ x → Iso.sec e _
    Iso.ret transform t = funExt λ v → funExt λ x → Iso.ret e _

  outputs : isEquiv output
  outputs = snd (compEquiv (equivΠCod (λ (_ : U) → isoToEquiv e)) (pack , packing))

  descend : isEmbedding pre → isEmbedding (E.compare h)
  descend emb = lCancelEmbedding output (E.compare h)
    (subst isEmbedding (funExt square) (isEmbedding-∘ {f = pre} {h = input} emb
      (isEquiv→isEmbedding inputs))) (isEquiv→isEmbedding outputs)
