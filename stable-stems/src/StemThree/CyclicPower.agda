{-# OPTIONS --safe --cubical --guardedness #-}
module StemThree.CyclicPower where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Properties using (·-comm)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Int using (ℤ; pos; pos+; pos·pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; homPresℤ·; ℤ·≡·; rUnitℤ·)

-- This construction works for any group because the powers all use one element.
module Generated (G : Group₀) (x : fst G) (n : ℕ)
  (period : pos (suc n) ℤ[ G ]· x ≡ GroupStr.1g (snd G)) where
  private
    module G = GroupStr (snd G)
    integer : ℤ → fst G
    integer a = a ℤ[ G ]· x
    powers : GroupHom ℤGroup G
    powers = integer , makeIsGroupHom (distrℤ· G x)
    power : ℕ → fst G
    power a = integer (pos a)

    add : (a b : ℕ) → power (a + b) ≡ G._·_ (power a) (power b)
    add a b = cong integer (pos+ a b) ∙ distrℤ· G x (pos a) (pos b)

    multiply : (a b : ℕ) → power (a · b) ≡ pos a ℤ[ G ]· power b
    multiply a b = cong integer (pos·pos a b ∙ ℤ·≡· (pos a) (pos b))
      ∙ homPresℤ· powers (pos b) (pos a)

    multiples-vanish : (b : ℕ) → power (suc n · b) ≡ G.1g
    multiples-vanish b = cong power (·-comm (suc n) b) ∙ multiply b (suc n)
      ∙ cong (pos b ℤ[ G ]·_) period ∙ rUnitℤ· G (pos b)

    reduce : (a : ℕ) → power a ≡ power (a mod suc n)
    reduce a = cong power (sym (≡remainder+quotient (suc n) a))
      ∙ add (a mod suc n) (suc n · quotient a / suc n)
      ∙ cong (G._·_ (power (a mod suc n))) (multiples-vanish (quotient a / suc n))
      ∙ G.·IdR (power (a mod suc n))

  map : Fin (suc n) → fst G
  map i = power (fst i)

  hom : GroupHom (ℤGroup/ suc n) G
  fst hom = map
  snd hom = makeIsGroupHom λ i j → sym (reduce (fst i + fst j)) ∙ add (fst i) (fst j)
