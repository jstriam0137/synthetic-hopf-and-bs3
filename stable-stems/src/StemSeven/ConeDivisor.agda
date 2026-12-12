{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ConeDivisor where

-- An integral degree of absolute value one makes a sphere self-map
-- homotopic to its own inverse, with the homotopy merely inhabited.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; injSuc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ; ℤ·≡·)

private
  twice : (A : Group₀) (x : fst A) (d : ℤ) → abs d ≡ 1 →
    d ℤ[ A ]· (d ℤ[ A ]· x) ≡ x
  twice A x (pos n) p = cong (λ m → pos m ℤ[ A ]· (pos m ℤ[ A ]· x)) p
    ∙ GroupStr.·IdR (snd A) _ ∙ GroupStr.·IdR (snd A) x
  twice A x (negsuc n) p = cong (λ m → negsuc m ℤ[ A ]· (negsuc m ℤ[ A ]· x))
    (injSuc p) ∙ GroupTheory.invInv A x

module Sphere (n : ℕ) where
  X = S₊∙ (suc n)
  G = π'Gr n X
  u : fst G
  u = ST.∣ idfun∙ X ∣₂
  coord = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ n)

  abstract
    read : (d : ℤ) → fst coord (d ℤ[ G ]· u) ≡ d
    read d = homPresℤ· coord u d
      ∙ cong (d ℤ[ ℤGroup ]·_) (πₙ'Sⁿ≅ℤ-idfun∙ n) ∙ rUnitℤ·ℤ d

    product : (m k d : ℤ) (x : fst G) → m ℤ[ G ]· u ≡ k ℤ[ G ]· x →
      x ≡ d ℤ[ G ]· u → k · d ≡ m
    product m k d x q p = ℤ·≡· k d
      ∙ cong (k ℤ[ ℤGroup ]·_) (sym (cong (fst coord) p ∙ read d))
      ∙ sym (homPresℤ· coord x k) ∙ cong (fst coord) (sym q) ∙ read m

    involution : (f : X →∙ X) (d : ℤ) → ST.∣ f ∣₂ ≡ d ℤ[ G ]· u →
      abs d ≡ 1 → T.∥ f ∘∙ f ≡ idfun∙ X ∥₁
    involution f d p e = let h = π'∘∙Hom n f in
      Iso.fun ST.PathIdTrunc₀Iso (cong (fst h) p
        ∙ homPresℤ· h u d
        ∙ cong (d ℤ[ G ]·_) (cong ST.∣_∣₂ (∘∙-idˡ f) ∙ p)
        ∙ twice G u d e)
