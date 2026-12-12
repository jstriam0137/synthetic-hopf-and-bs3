{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Combine where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.Residues using (reduce)
import StemThree.CyclicPower as Power
import StemSeven.Cyclic240 as C

private
  module Component (G : Group₀) (x : fst G) (n : ℕ)
    (period : pos (suc n) ℤ[ G ]· x ≡ GroupStr.1g (snd G))
    (i : Fin (suc n)) where
    module P = Power.Generated G x n period
    at : (k : ℕ) (j : Fin (suc n))
      → (k · fst i) mod (suc n) ≡ fst j
      → pos k ℤ[ G ]· P.map i ≡ P.map j
    at k j p = sym (homPresℤ· P.hom i (pos k))
      ∙ cong P.map (toℕ-injective {k = suc n} {fj = pos k ℤ[ ℤGroup/ suc n ]· i} {fk = j} (reduce n i k ∙ p))

-- The 2-primary class can come from the projection and the two odd
-- classes from the normalized fibre section. They need not agree.
module On (G : Group₀)
  (comm : (x y : fst G) → GroupStr._·_ (snd G) x y ≡ GroupStr._·_ (snd G) y x)
  (x y z : fst G)
  (px : pos 240 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (py : pos 120 ℤ[ G ]· y ≡ GroupStr.1g (snd G))
  (pz : pos 120 ℤ[ G ]· z ≡ GroupStr.1g (snd G))
  (nx : pos 120 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → Empty.⊥)
  (ny : pos 40 ℤ[ G ]· y ≡ GroupStr.1g (snd G) → Empty.⊥)
  (nz : pos 24 ℤ[ G ]· z ≡ GroupStr.1g (snd G) → Empty.⊥)
  (bd : Bound 240 (fst G)) where
  private
    module G = GroupStr (snd G)
    module X = Component G x 239 px (15 , tt)
    module Y = Component G y 119 py (80 , tt)
    module Z = Component G z 119 pz (48 , tt)
    a = pos 15 ℤ[ G ]· x
    b = pos 80 ℤ[ G ]· y
    c = pos 48 ℤ[ G ]· z

  generator : fst G
  generator = a G.· b G.· c

  private
    read : (k : ℕ) (i : Fin 240) (j l : Fin 120)
      → (k · 15) mod 240 ≡ fst i → (k · 80) mod 120 ≡ fst j → (k · 48) mod 120 ≡ fst l
      → pos k ℤ[ G ]· generator ≡ X.P.map i G.· Y.P.map j G.· Z.P.map l
    read k i j l p q r =
      ℤ·isHom (pos k) (Group→AbGroup G comm) a (b G.· c)
      ∙ cong₂ G._·_ (X.at k i p)
        (ℤ·isHom (pos k) (Group→AbGroup G comm) b c
          ∙ cong₂ G._·_ (Y.at k j q) (Z.at k l r))

  abstract
    period : pos 240 ℤ[ G ]· generator ≡ G.1g
    period = read 240 (0 , tt) (0 , tt) (0 , tt) refl refl refl
      ∙ G.·IdL _ ∙ G.·IdL _

    at-two : pos 120 ℤ[ G ]· generator ≡ pos 120 ℤ[ G ]· x
    at-two = read 120 (120 , tt) (0 , tt) (0 , tt) refl refl refl
      ∙ cong ((pos 120 ℤ[ G ]· x) G.·_) (G.·IdL _) ∙ G.·IdR _

    at-three : pos 80 ℤ[ G ]· generator ≡ pos 40 ℤ[ G ]· y
    at-three = read 80 (0 , tt) (40 , tt) (0 , tt) refl refl refl
      ∙ G.·IdL _ ∙ G.·IdR _

    at-five : pos 48 ℤ[ G ]· generator ≡ pos 24 ℤ[ G ]· z
    at-five = read 48 (0 , tt) (0 , tt) (24 , tt) refl refl refl
      ∙ G.·IdL _ ∙ G.·IdL _

  private
    module Result = C.Generated G generator period
      (λ p → nx (sym at-two ∙ p)) (λ p → ny (sym at-three ∙ p)) (λ p → nz (sym at-five ∙ p))

  equivalence : GroupEquiv (ℤGroup/ 240) G
  equivalence = Result.equivalence bd

  at-one : fst (fst equivalence) (1 , tt) ≡ generator
  at-one = Result.at-one bd
