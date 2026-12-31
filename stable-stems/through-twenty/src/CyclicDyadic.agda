{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicDyadic where

-- A map out of a cyclic group of order 2^(r+1) is faithful if
-- it sees the central involution. No decidable equality in the
-- target, nor case split over all 2^(r+1) residues, is required.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; +-zero; ·-comm)
open import Cubical.Data.Int using (pos; pos+)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import DyadicPowers using (module Op; dyadic; size)
open IsGroupHom

module Powers (G : Group₀) where
  private module A = GroupStr (snd G)
  D = dyadic G
  scalar : ℕ → fst G → fst G
  scalar n x = pos n ℤ[ G ]· x

  abstract
    read : (n : ℕ) (x : fst G) → scalar (size n) x ≡ D n x
    read zero x = A.·IdR _
    read (suc n) x = cong (λ j → j ℤ[ G ]· x) (pos+ (size n) (size n))
      ∙ distrℤ· G x (pos (size n)) (pos (size n)) ∙ cong (Op.twice G) (read n x)

    commute : (m n : ℕ) (x : fst G) → scalar m (scalar n x) ≡ scalar n (scalar m x)
    commute m n x = sym (multiply G x m n) ∙ cong (λ i → scalar i x) (·-comm m n) ∙ multiply G x n m

    reduce : {H : Group₀} (f : GroupHom G H) → (n : ℕ) (x : fst G) →
      ((y : fst G) → isInKer f y → Op.twice G y ≡ A.1g → y ≡ A.1g) →
      isInKer f x → D n x ≡ A.1g → x ≡ A.1g
    reduce f zero x check h q = q
    reduce {H} f (suc n) x check h q = reduce f n x check h
      (check _ (ker n x h) q)
      where
      ker : (r : ℕ) (v : fst G) → isInKer f v → isInKer f (D r v)
      ker zero v e = e
      ker (suc r) v e = pres· (snd f) (D r v) (D r v)
        ∙ cong (Op.twice H) (ker r v e) ∙ GroupStr.·IdR (snd H) _

module At (r m : ℕ) (e : size (suc r) ≡ 2 + m) where
  C = ℤGroup/ (2 + m)
  private
    module A = GroupStr (snd C)
    module V = Chart (suc m) C idGroupEquiv
    open Powers C
    half = size r

  one : fst C
  one = 1 , tt
  middle = D r one

  private
    abstract
      generates : (x : fst C) → scalar (fst x) one ≡ x
      generates x = cong (scalar (fst x)) (sym (sym (A.·IdR V.generator) ∙ V.generates one))
        ∙ V.generates x
      size-two : 2 · half ≡ 2 + m
      size-two = cong (half +_) (+-zero half) ∙ e

  abstract
    period : (x : fst C) → D (suc r) x ≡ A.1g
    period x = sym (read (suc r) x) ∙ cong (λ i → scalar i x) e ∙ V.period x

    classify : (x : fst C) → Op.twice C x ≡ A.1g → (x ≡ A.1g) ⊎ (x ≡ middle)
    classify x h = subst Cases (sym (cong (scalar (fst y)) (read r one))
      ∙ commute (fst y) half one ∙ cong (scalar half) (generates y) ∙ snd t) (all (fst y))
      where
      Cases : fst C → Type
      Cases z = (z ≡ A.1g) ⊎ (z ≡ middle)
      t : Σ[ z ∈ fst C ] scalar half z ≡ x
      t = V.divide 1 half size-two x (cong (x A.·_) (A.·IdR x) ∙ h)
      y : fst C
      y = fst t
      all : (n : ℕ) → Cases (scalar n middle)
      all zero = inl refl
      all (suc n) with all n
      ... | inl a = inr (cong (middle A.·_) a ∙ A.·IdR _)
      ... | inr a = inl (cong (middle A.·_) a ∙ period one)

  module Into {G : Group₀} (x : fst G) (p : dyadic G (suc r) x ≡ Op.1g G) where
    private
      order : pos (2 + m) ℤ[ G ]· x ≡ Op.1g G
      order = cong (λ n → pos n ℤ[ G ]· x) (sym e) ∙ Powers.read G (suc r) x ∙ p
    f : GroupHom C G
    f = Generated.hom G x (suc m) order

    abstract
      first : fst f one ≡ x
      first = GroupStr.·IdR (snd G) x

      mark : fst f middle ≡ dyadic G r x
      mark = DyadicPowers.natural f r one ∙ cong (dyadic G r) first
