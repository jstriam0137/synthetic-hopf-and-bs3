{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StableHopfMultiple where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; _·_; ·rCancel; ·Assoc; pos·pos; -DistR·; injPos; negsucNotpos)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.Nat.Base as Nat
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker; ker∈im)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc; ℤ·≡·; homPresℤ·; rUnitℤ·; rUnitℤ·ℤ)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
import HopfKernel.Brunerie as B
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant-signed)

module W = B.Quaternionic

Signed : ℕ → ℤ → Type₀
Signed n k = (k ≡ pos n) ⊎ (k ≡ - pos n)

private
  negative-power : (D : Group ℓ-zero) (k : ℕ) (x : fst D) →
    ((- pos k) ℤ[ D ]· x) ≡ GroupStr.inv (snd D) (pos k ℤ[ D ]· x)
  negative-power D zero x = sym (GroupTheory.inv1g D)
  negative-power D (suc k) x = ℤ·-negsuc D k x

module Multiple (n : ℕ) where
  private
    twice = n Nat.· 2

  private
    -- Choose the sign once at the primitive Whitehead square, then scale it.
    orientation : (a b : ℤ) → Signed 1 a → Signed 2 b
      → Σ[ u ∈ ℤ ] (Signed 2 u × (u · a ≡ b))
    orientation _ _ (inl p) (inl q) = pos 2 , inl refl , cong (pos 2 ·_) p ∙ sym q
    orientation _ _ (inl p) (inr q) = negsuc 1 , inr refl , cong (negsuc 1 ·_) p ∙ sym q
    orientation _ _ (inr p) (inl q) = negsuc 1 , inr refl , cong (negsuc 1 ·_) p ∙ sym q
    orientation _ _ (inr p) (inr q) = pos 2 , inl refl , cong (pos 2 ·_) p ∙ sym q

    scale-sign : (u : ℤ) → Signed 2 u → Signed twice (pos n · u)
    scale-sign u (inl p) = inl (cong (pos n ·_) p ∙ sym (pos·pos n 2))
    scale-sign u (inr p) = inr (cong (pos n ·_) p ∙ sym (-DistR· (pos n) (pos 2))
      ∙ cong -_ (sym (pos·pos n 2)))

    orient : (a b : ℤ) → Signed 1 a → Signed 2 b
      → Σ[ z ∈ ℤ ] (Signed twice z × (z · a ≡ pos n · b))
    orient a b ha hb with orientation a b ha hb
    ... | u , sign , agrees = pos n · u , scale-sign u sign ,
      sym (·Assoc (pos n) u a) ∙ cong (pos n ·_) agrees

    cancel : (b k : ℤ) → Signed 2 b → k · b ≡ pos n · b → k ≡ pos n
    cancel b k (inl p) e = ·rCancel b k (pos n) e (λ q → snotz (injPos (sym p ∙ q)))
    cancel b k (inr p) e = ·rCancel b k (pos n) e (λ q → negsucNotpos 1 0 (sym p ∙ q))

    signed-zero : (D : Group ℓ-zero) (x : fst D) (z : ℤ) → Signed twice z
      → (pos twice ℤ[ D ]· x) ≡ GroupStr.1g (snd D)
      → (z ℤ[ D ]· x) ≡ GroupStr.1g (snd D)
    signed-zero D x z (inl e) p = cong (_ℤ[ D ]· x) e ∙ p
    signed-zero D x z (inr e) p = cong (_ℤ[ D ]· x) e ∙ negative-power D twice x
      ∙ cong (GroupStr.inv (snd D)) p ∙ GroupTheory.inv1g D

  SignedHopfMultiple : fst W.G → Type₀
  SignedHopfMultiple h = PT.∥ Σ[ z ∈ ℤ ] (Signed twice z ×
    ((z ℤ[ W.G ]· h) ≡ (pos n ℤ[ W.G ]· W.square))) ∥₁

  private
    module Calculation (Ih : GroupHom W.G ℤGroup) (sw : Signed 2 (fst Ih W.square)) where
      value : (k : ℤ) (x : fst W.G) → fst Ih (k ℤ[ W.G ]· x) ≡ k · fst Ih x
      value k x = homPresℤ· Ih x k ∙ sym (ℤ·≡· k (fst Ih x))

      from-kernel : (h : fst W.G) (z : ℤ) (sz : Signed twice z)
        → z · fst Ih h ≡ pos n · fst Ih W.square
        → isInKer W.E (z ℤ[ W.G ]· h) → SignedHopfMultiple h
      from-kernel h z sz match ker = PT.map finish (W.kernel→multiple (z ℤ[ W.G ]· h) ker)
        where
        finish : Σ[ k ∈ ℤ ] ((k ℤ[ W.G ]· W.square) ≡ (z ℤ[ W.G ]· h))
          → Σ[ u ∈ ℤ ] (Signed twice u × ((u ℤ[ W.G ]· h) ≡ (pos n ℤ[ W.G ]· W.square)))
        finish (k , p) = z , sz , sym p ∙ cong (_ℤ[ W.G ]· W.square)
          (cancel (fst Ih W.square) k sw
            (sym (value k W.square) ∙ cong (fst Ih) p ∙ value z h ∙ match))

      compute : (h : fst W.G) → Signed 1 (fst Ih h)
        → (pos twice ℤ[ W.GΣ ]· fst W.E h) ≡ GroupStr.1g (snd W.GΣ)
        → SignedHopfMultiple h
      compute h sh killed with orient (fst Ih h) (fst Ih W.square) sh sw
      ... | z , sz , match = from-kernel h z sz match
        (homPresℤ· W.E h z ∙ signed-zero W.GΣ (fst W.E h) z sz killed)

  -- The first suspension already has the full Whitehead-square kernel.
  -- A signed multiple of a unit-invariant class lifts n times the square
  -- precisely when twice n kills the suspended class.
  stable-annihilation→lift : (h : fst W.G) → Signed 1 (fst (GroupHom-HopfInvariant-π' 2) h)
    → (pos twice ℤ[ W.GΣ ]· fst W.E h) ≡ GroupStr.1g (snd W.GΣ)
    → SignedHopfMultiple h
  stable-annihilation→lift = Calculation.compute (GroupHom-HopfInvariant-π' 2) whitehead-invariant-signed

  private
    unit-nonzero : (a : ℤ) → Signed 1 a → ¬ a ≡ pos 0
    unit-nonzero a (inl p) q = snotz (injPos (sym p ∙ q))
    unit-nonzero a (inr p) q = negsucNotpos 0 0 (sym p ∙ q)

    unsigned-zero : (D : Group ℓ-zero) (x : fst D) (z : ℤ) → Signed twice z
      → (z ℤ[ D ]· x) ≡ GroupStr.1g (snd D)
      → (pos twice ℤ[ D ]· x) ≡ GroupStr.1g (snd D)
    unsigned-zero D x z (inl e) p = cong (_ℤ[ D ]· x) (sym e) ∙ p
    unsigned-zero D x z (inr e) p = sym (GroupTheory.invInv D (pos twice ℤ[ D ]· x))
      ∙ cong (GroupStr.inv (snd D)) (sym (negative-power D twice x)
        ∙ cong (_ℤ[ D ]· x) (sym e) ∙ p) ∙ GroupTheory.inv1g D

    module Converse (Ih : GroupHom W.G ℤGroup) (sw : Signed 2 (fst Ih W.square)) where
      open Calculation Ih sw using (value)

      suspend : (h : fst W.G) → Signed 1 (fst Ih h) → (k : ℤ)
        → (k ℤ[ W.G ]· h) ≡ (pos n ℤ[ W.G ]· W.square)
        → (pos twice ℤ[ W.GΣ ]· fst W.E h) ≡ GroupStr.1g (snd W.GΣ)
      suspend h sh k p with orient (fst Ih h) (fst Ih W.square) sh sw
      ... | z , sz , match = unsigned-zero W.GΣ (fst W.E h) z sz
        (cong (_ℤ[ W.GΣ ]· fst W.E h) (sym coeff)
          ∙ sym (homPresℤ· W.E h k) ∙ cong (fst W.E) p
          ∙ homPresℤ· W.E W.square (pos n)
          ∙ cong (pos n ℤ[ W.GΣ ]·_) W.square-suspends-to-zero ∙ rUnitℤ· W.GΣ (pos n))
        where
        coeff : k ≡ z
        coeff = ·rCancel (fst Ih h) k z
          (sym (value k h) ∙ cong (fst Ih) p ∙ value (pos n) W.square ∙ sym match)
          (unit-nonzero (fst Ih h) sh)

  -- An exact integer column identifies boundary annihilation with stable
  -- annihilation once its degree-one element has Hopf invariant ±1.
  module ExactColumn (D : Group ℓ-zero) (col : GroupHom ℤGroup W.G)
    (∂ : GroupHom W.G D) (exact : IsExact col ∂)
    (h : fst W.G) (degree-one : fst col (pos 1) ≡ h) where

    UnitInvariant = Signed 1 (fst (GroupHom-HopfInvariant-π' 2) h)
    StableZero = (pos twice ℤ[ W.GΣ ]· fst W.E h) ≡ GroupStr.1g (snd W.GΣ)
    BoundaryZero = (pos n ℤ[ D ]· fst ∂ W.square) ≡ GroupStr.1g (snd D)

    private
      column-value : (k : ℤ) → fst col k ≡ (k ℤ[ W.G ]· h)
      column-value k = cong (fst col) (sym (rUnitℤ·ℤ k))
        ∙ homPresℤ· col (pos 1) k ∙ cong (k ℤ[ W.G ]·_) degree-one

    stable→boundary : UnitInvariant → StableZero → BoundaryZero
    stable→boundary unit stable = sym (homPresℤ· ∂ W.square (pos n))
      ∙ im∈ker (exact _) (PT.map (λ { (z , _ , p) → z , column-value z ∙ p })
        (stable-annihilation→lift h unit stable))

    boundary→stable : UnitInvariant → BoundaryZero → StableZero
    boundary→stable unit null = PT.rec (GroupStr.is-set (snd W.GΣ) _ _) (λ { (k , p) →
      Converse.suspend (GroupHom-HopfInvariant-π' 2) whitehead-invariant-signed
        h unit k (sym (column-value k) ∙ p) })
      (ker∈im (exact _) (homPresℤ· ∂ W.square (pos n) ∙ null))

open Multiple 12 public
