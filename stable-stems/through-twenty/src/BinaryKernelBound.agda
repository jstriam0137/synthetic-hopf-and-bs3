{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryKernelBound where

-- Isolate the kernel and image estimates used when moving
-- a lower bound along a suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_; _^_)
open import Cubical.Data.Fin.Base using (Fin; fzero)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via)
open import ThreeByThree using (send; Period)
open import FiniteKernelLift using (Family)
open import KernelLabels using (restricted)
open import BinaryAscent using (Lower)
open import Cubical.Relation.Nullary using (Dec; Discrete)
import FibreSelection

module At {G H : Group₀} (c : Comm G) (f : GroupHom G H) where
  module A (r : ℕ) = Torsion G c (2 ^ r)
  BoundAt : ℕ → Type₀
  BoundAt n = (r : ℕ) → Bound n (Ker (restricted c f r))

  abstract
    bound : {Z : Type₀} (n : ℕ) (g : Z → fst G) →
      ((r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x → T.∥ Σ[ i ∈ Z ] g i ≡ x ∥₁) →
      ImageBound n g → BoundAt n
    bound n g cover small r l a = T.map (λ { (v , t) → v , λ i j p →
      kerGroup≡ (restricted c f r) (kerGroup≡ (A.scale r) (t i j p)) })
      (image-via (λ z → fst (fst z)) g (λ { ((x , e) , k) → cover r x e k }) small l a)

    compare : {W : Group₀} (i : GroupHom G W) → ((r : ℕ) → isMono (restricted c i r)) →
      {Z : Type₀} (n : ℕ) (g : Z → fst W) →
      ((r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x → T.∥ Σ[ j ∈ Z ] g j ≡ fst i x ∥₁) →
      ImageBound n g → BoundAt n
    compare i mono-i n g cover small r l a = T.map (λ { (v , t) → v , λ x y p →
      kerGroup≡ (restricted c f r) (mono-i r (t x y p)) })
      (image-via (λ z → fst i (fst (fst z))) g (λ { ((x , e) , k) → cover r x e k }) small l a)

    mono : isInjective f → BoundAt 1
    mono inj r l a = T.∣ (λ _ → fzero) , (λ i j _ →
      kerGroup≡ (restricted c f r) (kerGroup≡ (A.scale r)
        (isInjective→isMono f inj (snd (a i) ∙ sym (snd (a j)))))) ∣₁

    values : (d : Comm H) (n m : ℕ) → BoundAt n →
      ((r : ℕ) (x y : fst (A.group r)) → Dec (fst f (fst x) ≡ fst f (fst y))) →
      Lower {G} (n · m) c → Lower {H} m d
    values d n m b eq = T.map λ { (r , u) →
      let w , inj = FibreSelection.At.choose (restricted c f r) n m (b r) u
                     (λ i j → eq r (fst u i) (fst u j))
      in r , (λ i → fst f (fst (fst u (w i))) ,
        send {n = 2 ^ r} f _ (snd (fst u (w i)))) , λ {i} {j} t → inj i j (cong fst t) }

    via : (d : Comm H) (n m : ℕ) → BoundAt n → Discrete (fst H) →
      Lower {G} (n · m) c → Lower {H} m d
    via d n m b dec = values d n m b (λ _ _ _ → dec _ _)

    via-mono : (d : Comm H) (m : ℕ) → isInjective f → Lower {G} m c → Lower {H} m d
    via-mono d m inj = T.map λ { (r , u) → r , (λ i → fst f (fst (fst u i)) ,
      send {n = 2 ^ r} f _ (snd (fst u i))) , λ {i} {j} p →
      snd u (kerGroup≡ (A.scale r) (isInjective→isMono f inj (cong fst p))) }
