{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddTorsionBounds where

open import Cubical.Data.Int.Base using (pos)

private
  module OrdersThreeFive where
    -- Separate witnesses in π₁₀ S³ suffice for the order-fifteen input.
    -- No enumeration of the group or global torsion assumption is used.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat.Base using (ℕ)
    open import Cubical.Relation.Nullary.Base using (¬_)
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.FromThree using (S)
    open import StemSeven.TripleBottom using (OddThree)
    open import StemSeven.CoprimeThreeFive using (coprime)

    private
      module H = GroupStr (snd S)

    abstract
      combine : (a b : fst S) → pos 3 ℤ[ S ]· a ≡ H.1g → ¬ a ≡ H.1g →
        pos 5 ℤ[ S ]· b ≡ H.1g → ¬ b ≡ H.1g → OddThree
      combine a b three nz₃ five nz₅ = a H.· b , period , keep₃ , keep₅
        where
        split : (n : ℕ) → pos n ℤ[ S ]· (a H.· b) ≡ (pos n ℤ[ S ]· a) H.· (pos n ℤ[ S ]· b)
        split = λ n → ℤ·isHom (pos n) (Group→AbGroup S (π'-comm 8)) a b
        period : pos 15 ℤ[ S ]· (a H.· b) ≡ H.1g
        period = split 15 ∙ cong₂ H._·_
          (multiply S a 5 3 ∙ cong (pos 5 ℤ[ S ]·_) three ∙ rUnitℤ· S (pos 5))
          (multiply S b 3 5 ∙ cong (pos 3 ℤ[ S ]·_) five ∙ rUnitℤ· S (pos 3)) ∙ H.·IdL _
        keep₃ : ¬ pos 5 ℤ[ S ]· (a H.· b) ≡ H.1g
        keep₃ p = nz₃ (coprime S a three
          (sym (split 5 ∙ cong ((pos 5 ℤ[ S ]· a) H.·_) five ∙ H.·IdR _) ∙ p))
        keep₅ : ¬ pos 3 ℤ[ S ]· (a H.· b) ≡ H.1g
        keep₅ p = nz₅ (coprime S b
          (sym (split 3 ∙ cong (H._· (pos 3 ℤ[ S ]· b)) three ∙ H.·IdL _) ∙ p) five)

private
  module Lower80 where
    -- A 16-divisibility detector and a nonzero class killed by five
    -- give 80 distinct classes, with no period assumed on the detected
    -- class. Apply the 240-class construction in B × ℤ/3 and keep exactly
    -- the columns divisible by three, where the second coordinate is zero.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; _·_)
    open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_)
    open import Cubical.Data.Nat.Properties using (snotz)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
    open import Cubical.Data.Sigma using (_×_; ≡-×)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary.Base using (¬_)
    open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.DirProd using (DirProd)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.CoprimeThreeFive using (coprime)
    open import StemSeven.Residues using (reduce)
    import StemSeven.Lower240 as Large

    private
      M = ℤGroup/ 3
      module M = GroupStr (snd M)

      one : fst M
      one = 1 , tt

      Pair = Fin 16 × Fin 5
      code : Iso Pair (Fin 80)
      code = Iso-Fin×Fin-Fin· {n = 16} {m = 5}

      col : Fin 5 → Fin 15
      col (0 , _) = 0 , tt
      col (1 , _) = 3 , tt
      col (2 , _) = 6 , tt
      col (3 , _) = 9 , tt
      col (4 , _) = 12 , tt

      read : (j : Fin 5) → quotient fst (col j) / 3 ≡ fst j
      read (0 , _) = refl
      read (1 , _) = refl
      read (2 , _) = refl
      read (3 , _) = refl
      read (4 , _) = refl

      mod3 : (j : Fin 5) → (fst (col j) · 1) mod 3 ≡ 0
      mod3 (0 , _) = refl
      mod3 (1 , _) = refl
      mod3 (2 , _) = refl
      mod3 (3 , _) = refl
      mod3 (4 , _) = refl

      select : Pair → Fin 16 × Fin 15
      select (i , j) = i , col j

      recover : {u v : Pair} → select u ≡ select v → u ≡ v
      recover {i , j} {k , l} p = ≡-× (cong fst p) (toℕ-injective {k = 5}
        (sym (read j) ∙ cong (λ z → quotient fst (snd z) / 3) p ∙ read l))

    module On (B : Group₀) (x : fst B)
      (detect : (n : ℕ) → pos n ℤ[ B ]· x ≡ GroupStr.1g (snd B) → n mod 16 ≡ 0)
      (z : fst B) (five : pos 5 ℤ[ B ]· z ≡ GroupStr.1g (snd B))
      (nz : ¬ z ≡ GroupStr.1g (snd B)) where
      private
        module B = GroupStr (snd B)
        D = DirProd B M
        module D = GroupStr (snd D)

        first : GroupHom D B
        first = fst , record { pres· = λ _ _ → refl ; pres1 = refl ; presinv = λ _ → refl }
        second : GroupHom D M
        second = snd , record { pres· = λ _ _ → refl ; pres1 = refl ; presinv = λ _ → refl }

        u v : fst D
        u = x , M.1g
        v = z , one

        abstract
          detect' : (n : ℕ) → pos n ℤ[ D ]· u ≡ D.1g → n mod 16 ≡ 0
          detect' n p = detect n (sym (homPresℤ· first u (pos n)) ∙ cong fst p)

          period : pos 15 ℤ[ D ]· v ≡ D.1g
          period = ≡-× (homPresℤ· first v (pos 15) ∙ multiply B z 3 5
            ∙ cong (pos 3 ℤ[ B ]·_) five ∙ rUnitℤ· B (pos 3))
            (homPresℤ· second v (pos 15) ∙ toℕ-injective {k = 3} (reduce 2 one 15))

          three' : ¬ pos 5 ℤ[ D ]· v ≡ D.1g
          three' p = snotz (sym (reduce 2 one 5)
            ∙ cong fst (sym (homPresℤ· second v (pos 5)) ∙ cong snd p))

          five' : ¬ pos 3 ℤ[ D ]· v ≡ D.1g
          five' p = nz (coprime B z (sym (homPresℤ· first v (pos 3)) ∙ cong fst p) five)

        module T = Large.On D u detect' v period three' five'

        lifted : Pair → fst D
        lifted a = T.grid (select a)

        abstract
          zero : (a : Pair) → snd (lifted a) ≡ M.1g
          zero (i , j) = cong₂ M._·_
            (homPresℤ· second u (pos (15 · fst i)) ∙ rUnitℤ· M (pos (15 · fst i)))
            (homPresℤ· second v (pos (fst (col j)))
              ∙ toℕ-injective {k = 3} (reduce 2 one (fst (col j)) ∙ mod3 j)) ∙ M.·IdL _

      grid : Pair → fst B
      grid a = fst (lifted a)

      abstract
        injective : {a b : Pair} → grid a ≡ grid b → a ≡ b
        injective {a} {b} p = recover {a} {b}
          (T.injective {select a} {select b} (≡-× p (zero a ∙ sym (zero b))))

      enumerate : Fin 80 → fst B
      enumerate i = grid (Iso.inv code i)

      abstract
        distinct : {i j : Fin 80} → enumerate i ≡ enumerate j → i ≡ j
        distinct {i} {j} p = sym (Iso.sec code i)
          ∙ cong (Iso.fun code) (injective {Iso.inv code i} {Iso.inv code j} p) ∙ Iso.sec code j

        embedding : Fin 80 ↪ fst B
        embedding = enumerate , injEmbedding B.is-set distinct

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Functions.Embedding using (_↪_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.SixfoldSuspension public
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.PostnikovTest public using (upstairs) renaming
  (Test to PostnikovTest; nonzero to postnikov-boundary; from-cube to cube-postnikov)
open import StemSeven.LastColumn public using () renaming (Test to ColumnTest)
import StemSeven.LastColumn as Column
import StemSeven.FifthWitness as Witness

import StemSeven.OddTorsion as OddParts

module Five = Witness.On eta-onto
private
  module H = GroupStr (snd S)

abstract
  complete-odd : (a : fst S) → pos 3 ℤ[ S ]· a ≡ H.1g → ¬ a ≡ H.1g → OddThree
  complete-odd a p nz = OrdersThreeFive.combine a Five.element p nz Five.period Five.nonzero

module Progress (h : Projection) (s : SphereFibre h) where
  open Calculation h s public
  private
    low : fst (Low.group 5)
    low = Five.element , Five.period

    stable : fst (Stable.group 5)
    stable = fst (fst five) low

  z : fst K
  z = fst stable

  abstract
    five-kills : pos 5 ℤ[ K ]· z ≡ SS.1g
    five-kills = snd stable

    five-nonzero : ¬ z ≡ SS.1g
    five-nonzero p = Five.nonzero (cong fst (sym (retEq (fst five) low)
      ∙ cong (invEq (fst five)) (kerGroup≡ (Stable.scale 5) p ∙ sym (IsGroupHom.pres1 (snd five)))
      ∙ retEq (fst five) _))

    eighty : Fin 80 ↪ fst K
    eighty = Lower80.On.embedding K σ divides-sixteen z five-kills five-nonzero

    lower-240 : (a : fst S) → pos 3 ℤ[ S ]· a ≡ H.1g → ¬ a ≡ H.1g → Fin 240 ↪ fst K
    lower-240 a p nz = from-three-lower (complete-odd a p nz)

    from-three-class : ImageSmall → (a : fst S) → pos 3 ℤ[ S ]· a ≡ H.1g →
      ¬ a ≡ H.1g → Nonzero → StableStem
    from-three-class b a p nz = from-image b (complete-odd a p nz)

    from-postnikov : Fifteen → PostnikovTest → StableStem
    from-postnikov i test = from-three i (postnikov-boundary test)

    six-injective : ColumnTest → isInjective E
    six-injective = Column.On.six-injective q chart fourth-stem eta-onto h s

  module WithFifteen (i : Fifteen) where
    private
      module Parts = OddParts.On i
    abstract
      chart-five : GroupEquiv (ℤGroup/ 5) (Stable.group 5)
      chart-five = Parts.five five
      bound-nine : Bound 9 (fst (Stable.group 9))
      bound-nine = Parts.stable-bound at-three
      chart-three : Nonzero → GroupEquiv (ℤGroup/ 3) (Stable.group 3)
      chart-three n = Parts.three (odd-torsion n 1)
      chart-nine : Nonzero → GroupEquiv (ℤGroup/ 3) (Stable.group 9)
      chart-nine n = Parts.nine (odd-torsion n 4)
