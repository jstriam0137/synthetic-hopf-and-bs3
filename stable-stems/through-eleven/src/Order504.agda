{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Order504 where

-- An order test for a proposed image-of-J class. Check two
-- smaller cyclic restrictions to avoid searching 504 residues.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (idGroupEquiv; compGroupHom; isMono→isInjective; isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open IsGroupHom

private
  C = ℤGroup/ 504
  module A = GroupStr (snd C)
  module X = Chart 503 C idGroupEquiv
  module Even = Test 7 (4 , tt) (4 , tt)
  module Odd = Test 62 (21 , tt) (9 , tt)
  abstract
    even : Even.Covers
    even = tt
    odd : Odd.Covers
    odd = tt

  module Slice (u d : ℕ) (eq : suc (suc u) · d ≡ 504) where
    k = suc u
    v = pos d ℤ[ C ]· X.generator
    abstract
      period : pos (suc k) ℤ[ C ]· v ≡ A.1g
      period = sym (multiply C X.generator (suc k) d)
        ∙ cong (λ n → pos n ℤ[ C ]· X.generator) eq ∙ X.period _
    module L = Generated C v k period

    module _ {G : Group₀} (f : GroupHom C G) where
      part = compGroupHom L.hom f

      abstract
        restrict : isMono part → (i : fst C) → isInKer f i → pos d ℤ[ C ]· i ≡ A.1g
        restrict mono i z = sym q ∙ cong L.map (isMono→isInjective part mono j
            (cong (fst f) q ∙ homPresℤ· f i (pos d)
              ∙ cong (pos d ℤ[ G ]·_) z ∙ rUnitℤ· G _))
          ∙ pres1 (snd L.hom)
          where
          j : fst (ℤGroup/ suc k)
          j = pos (fst i) ℤ[ ℤGroup/ suc k ]· (1 , tt)
          q : L.map j ≡ pos d ℤ[ C ]· i
          q = homPresℤ· L.hom ((1 , tt)) (pos (fst i))
            ∙ cong (pos (fst i) ℤ[ C ]·_) (A.·IdR v)
            ∙ sym (multiply C X.generator (fst i) d)
            ∙ cong (λ n → pos n ℤ[ C ]· X.generator) (Cubical.Data.Nat.·-comm (fst i) d)
            ∙ multiply C X.generator d (fst i) ∙ cong (pos d ℤ[ C ]·_) (X.generates i)

  module U = Slice 6 63 refl
  module V = Slice 61 8 refl

module Check (G : Group₀) (x : fst G) where
  private module B = GroupStr (snd G)
  record Tests : Type₀ where
    field
      period : pos 504 ℤ[ G ]· x ≡ B.1g
      two : ¬ (pos 252 ℤ[ G ]· x ≡ B.1g)
      three : ¬ (pos 168 ℤ[ G ]· x ≡ B.1g)
      seven : ¬ (pos 72 ℤ[ G ]· x ≡ B.1g)

  module Given (t : Tests) where
    open Tests t
    module F = Generated G x 503 period
    private
      abstract
        read : (m n : ℕ) → fst F.hom (pos m ℤ[ C ]· (pos n ℤ[ C ]· X.generator))
          ≡ pos (m · n) ℤ[ G ]· x
        read m n = cong (fst F.hom) (sym (multiply C _ m n))
          ∙ homPresℤ· F.hom _ (pos (m · n))
          ∙ cong (pos (m · n) ℤ[ G ]·_) (B.·IdR x)

        high : ¬ (fst (U.part F.hom) (4 , tt) ≡ B.1g)
        high e = two (sym (read 4 63) ∙ e)
        middle : ¬ (fst (V.part F.hom) (21 , tt) ≡ B.1g)
        middle e = three (sym (read 21 8) ∙ e)
        low : ¬ (fst (V.part F.hom) (9 , tt) ≡ B.1g)
        low e = seven (sym (read 9 8) ∙ e)

        inject : isInjective F.hom
        inject i z = sym (snd (inverse 8 63 7 55 refl) C i
          (V.restrict F.hom (Odd.For.mono odd (V.part F.hom) middle low) i z))
          ∙ cong (pos 7 ℤ[ C ]·_) (U.restrict F.hom (Even.For.mono even (U.part F.hom) high high) i z)
          ∙ rUnitℤ· C _

    mono : isMono F.hom
    mono = isInjective→isMono F.hom inject

    chart : Bound 504 (fst G) → GroupEquiv C G
    chart b = (F.map , finite-equivalence B.is-set b F.map mono) , snd F.hom
