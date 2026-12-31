{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryBounds where

-- Counting dyadic torsion through a sequence of homomorphisms.
-- There is no need to identify the odd-primary kernel of any map.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import ThreeByThree using (send; Period)
open import FiniteKernelLift using (Family)
open import KernelLabels using (Reach; restricted)
import KernelLabels

Upper : {G : Group₀} → ℕ → Comm G → Type₀
Upper {G} m c = (r : ℕ) → Bound m (fst (Torsion.group G c (2 ^ r)))

Image : {G H : Group₀} → ℕ → Comm G → GroupHom G H → Type₀
Image m c f = (r : ℕ) → ImageBound m (fst (restricted c f r))

module Along {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H) where
  private
    module A (r : ℕ) = Torsion G c (2 ^ r)
    module B (r : ℕ) = Torsion H d (2 ^ r)
    at : (r : ℕ) → fst (A.group r) → fst (B.group r)
    at r x = fst f (fst x) , send {n = 2 ^ r} f (fst x) (snd x)

  abstract
    via : (n : ℕ) → Upper {H} n d → Image n c f
    via n small r l x = T.map (λ { (v , t) → v , λ i j p → cong fst (t i j p) })
      (small r l (λ j → at r (x j)))

    through : {D : Group₀} (h : GroupHom H D)
      (zero : (x : fst G) → isInKer h (fst f x))
      (n : ℕ) → ((r : ℕ) → Bound n (Ker (restricted d h r))) → Image n c f
    through h zero n small r l x = T.map (λ { (v , t) → v , λ i j p → cong (λ z → fst (fst z)) (t i j p) })
      (small r l (λ j → at r (x j) , zero (fst (x j))))

    factor : {D : Group₀} (h : GroupHom H D)
      (zero : (x : fst G) → isInKer h (fst f x))
      (m n : ℕ) → Upper {H} (suc m · n) d →
      (a : Family (suc m) (fst D)) → ((i : Fin (suc m)) → Reach h (fst a i)) → Image n c f
    factor h zero m n small a hit = through h zero n (KernelLabels.binary d h m n small a hit)

    extend : {K : Type₀} (m n : ℕ) (g : K → fst G) → Image m c f →
      ((r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x → T.∥ Σ[ v ∈ K ] g v ≡ x ∥₁) →
      ImageBound n g → Upper {G} (m · n) c
    extend m n g bound cover small r l x = T.map (λ { (v , t) → v , λ i j p →
      kerGroup≡ (A.scale r) (t i j p) })
      (extension j q {m = m} {n = n} (bound r)
        (image-via (kernel-read j q) g (λ { ((u , s) , t) → cover r u s t }) small) l x)
      where
      j : GroupHom (A.group r) G
      j = fst , makeIsGroupHom (λ _ _ → refl)
      q : GroupHom (A.group r) H
      q = restricted c f r
