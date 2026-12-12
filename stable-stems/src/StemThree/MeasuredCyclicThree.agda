{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.MeasuredCyclicThree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎; _·_; -_; ·Comm; ·Assoc; ·IdR)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup; negEquivℤ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
module Groups (G U V : Group₀) (axis : GroupHom G U) (erase : GroupHom G V)
  (coordinate : GroupEquiv U ℤGroup) (s : fst U) (one : fst (fst coordinate) s ≡ pos 1) where

  Correction : fst G → Type₀
  Correction v = PT.∥ Σ[ k ∈ fst G ] (fst erase k ≡ GroupStr.1g (snd V)) ×
    (fst axis k ≡ pos 3 ℤ[ U ]· fst axis v) ∥₁

  private
    coord = GroupEquiv→GroupHom coordinate
    number = fst coord
    scale : (z : ℤ) (x : fst U) → number (z ℤ[ U ]· x) ≡ z · number x
    scale z x = homPresℤ· coord x z ∙ sym (ℤ·≡· z (number x))
    reflect : (x y : fst U) → number x ≡ number y → x ≡ y
    reflect x y p = sym (retEq (fst coordinate) x) ∙ cong (invEq (fst coordinate)) p ∙ retEq (fst coordinate) y

  module Measured (k : fst G) (null : fst erase k ≡ GroupStr.1g (snd V)) where
    private
      c = fst axis k
      d = number c
      evaluate : (h : GroupHom U ℤGroup) → fst h c ≡ pos 3 → Σ[ m ∈ ℤ ] (m · d ≡ pos 3)
      evaluate h p = fst h s , ·Comm (fst h s) d ∙ ℤ·≡· d (fst h s) ∙ sym (homPresℤ· h s d)
        ∙ cong (fst h) (reflect (d ℤ[ U ]· s) c (scale d s ∙ cong (d ·_) one ∙ ·IdR d)) ∙ p

      multiple : (h : GroupHom U ℤGroup) → abs (fst h c) ≡ 3 → Σ[ m ∈ ℤ ] (m · d ≡ pos 3)
      multiple h p with abs→⊎ (fst h c) 3 p
      ... | inl t = evaluate h t
      ... | inr t = evaluate (compGroupHom h (GroupEquiv→GroupHom negEquivℤ)) (cong -_ t)

    correct : (h : GroupHom U ℤGroup) → abs (fst h c) ≡ 3 → (v : fst G) → Correction v
    correct h p v = PT.∣ weight ℤ[ G ]· k ,
      (homPresℤ· erase k weight ∙ cong (weight ℤ[ V ]·_) null
        ∙ rUnitℤ· (V) weight) ,
      (homPresℤ· axis k weight ∙ reflect (weight ℤ[ U ]· c) (pos 3 ℤ[ U ]· fst axis v) (scale weight c ∙ sym (·Assoc b m d)
        ∙ cong (b ·_) (snd md) ∙ ·Comm b (pos 3) ∙ sym (scale (pos 3) (fst axis v)))) ∣₁
      where
      md = multiple h p
      m = fst md
      b = number (fst axis v)
      weight = b · m

    -- A single universal correction, independent of the class to correct.
    three-coordinate : (h : GroupHom U ℤGroup) → abs (fst h c) ≡ 3
      → PT.∥ Σ[ k0 ∈ fst G ] (fst erase k0 ≡ GroupStr.1g (snd V)) × (number (fst axis k0) ≡ pos 3) ∥₁
    three-coordinate h p = PT.∣ m ℤ[ G ]· k ,
      (homPresℤ· erase k m ∙ cong (m ℤ[ V ]·_) null ∙ rUnitℤ· V m) ,
      (cong number (homPresℤ· axis k m) ∙ scale m c ∙ snd md) ∣₁
      where
      md = multiple h p
      m = fst md
